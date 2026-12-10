import OMAStatements.S_arxiv_1810_05317
import Mathlib

/-!
# Proof of arXiv:1810.05317: Independence equivalence classes of even paths can be arbitrarily large

Using the Fibonacci-polynomial recurrence for path independence polynomials
  I(P_n) = F_{n+2}, where F_0 = 0, F_1 = 1, F_{k+2} = F_{k+1} + X * F_k,
and the cycle recurrence for k ≥ 3
  I(C_k) = F_{k+1} + X * F_{k-1},
the elementary addition identity F_{a+b+1} = F_{a+1} * F_{b+1} + X * F_a * F_b gives
  I(P_{2k-2}) = I(P_{k-2}) * I(C_k)
for every k ≥ 3.

Iterating this identity on n = 3 * 2^(m+1) - 2 (which is even for every m : ℕ) produces m
graphs G_0, …, G_{m-1} on n vertices:
  G_i = P_{3 * 2^(m+1-i) - 2} ⊔ C_{3 * 2^(m+1-i)} ⊔ … ⊔ C_{3 * 2^m},
each having independence polynomial equal to I(P_n) and having exactly i + 1 connected
components, hence pairwise non-isomorphic.
-/

open Polynomial

namespace OMA_Proof_arxiv_1810_05317

open OMA.S_arxiv_1810_05317

/-- Fibonacci independence polynomials in ℕ[X]: F 0 = 0, F 1 = 1, F (k+2) = F (k+1) + X * F k. -/
private noncomputable def fibPoly : ℕ → ℕ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => fibPoly (k + 1) + X * fibPoly k

private lemma fibPoly_add (a b : ℕ) :
    fibPoly (a + b + 1) = fibPoly (a + 1) * fibPoly (b + 1) + X * fibPoly a * fibPoly b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    match b with
    | 0 => simp [fibPoly]
    | 1 => simp [fibPoly]
    | b + 2 =>
      have h1 : a + (b + 2) + 1 = (a + b + 1) + 2 := by omega
      have h2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [h1, fibPoly, ← h2]
      rw [ih (b + 1) (by omega), ih b (by omega)]
      simp only [fibPoly]
      ring

private lemma fibPoly_two_mul (k : ℕ) (hk : 1 ≤ k) :
    fibPoly (2 * k) = fibPoly k * (fibPoly (k + 1) + X * fibPoly (k - 1)) := by
  have h := fibPoly_add k (k - 1)
  have h1 : k + (k - 1) + 1 = 2 * k := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at h
  rw [h]
  ring

/-- Graph isomorphism preserves independence polynomials. -/
private lemma indepPoly_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    indepPoly G = indepPoly H := by
  classical
  unfold indepPoly
  refine Finset.sum_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    have hrel : H.Adj (e.toEquiv.toEmbedding u') (e.toEquiv.toEmbedding v') ↔ G.Adj u' v' :=
      e.map_rel_iff
    rw [hrel]
    exact hS u' hu' v' hv'
  · intro S₁ _ S₂ _ h
    ext x
    have := Finset.ext_iff.mp h (e x)
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at this
    constructor
    · intro hx1
      obtain ⟨y, hy2, hy⟩ := this.mp ⟨x, hx1, rfl⟩
      rwa [e.injective hy] at hy2
    · intro hx2
      obtain ⟨y, hy1, hy⟩ := this.mpr ⟨x, hx2, rfl⟩
      rwa [e.injective hy] at hy1
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      have hrel : G.Adj (e.symm.toEquiv.toEmbedding u') (e.symm.toEquiv.toEmbedding v') ↔
          H.Adj u' v' := e.symm.map_rel_iff
      rw [hrel]
      exact hT u' hu' v' hv'
    · ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        simpa using hy'
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
  · intro S _
    rw [Finset.card_map]

/-- Disjoint union of two simple graphs on V₁ ⊕ V₂. -/
private def disjUnion {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => G₁.Adj a b
    | Sum.inr a, Sum.inr b => G₂.Adj a b
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [G₁.adj_comm, G₂.adj_comm]⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl a => exact G₁.loopless.irrefl a h
    | inr b => exact G₂.loopless.irrefl b h⟩

/-- Independence polynomial of a disjoint union is the product. -/
private lemma indepPoly_disjUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    indepPoly (disjUnion G₁ G₂) = indepPoly G₁ * indepPoly G₂ := by
  classical
  unfold indepPoly
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  let f : Finset V₁ × Finset V₂ → Finset (V₁ ⊕ V₂) := fun p =>
    p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩
  refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro u hu v hv
    simp only [f, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
    rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hv with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hp.1 a ha b hb
    · simp [disjUnion]
    · simp [disjUnion]
    · exact hp.2 a ha b hb
  · intro p₁ _ p₂ _ h
    apply Prod.ext
    · ext a
      have := Finset.ext_iff.mp h (Sum.inl a)
      simpa [f] using this
    · ext b
      have := Finset.ext_iff.mp h (Sum.inr b)
      simpa [f] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let S₁ : Finset V₁ := Finset.univ.filter (fun a => Sum.inl a ∈ S)
    let S₂ : Finset V₂ := Finset.univ.filter (fun b => Sum.inr b ∈ S)
    refine ⟨(S₁, S₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
      · exact hS (Sum.inl a) ha (Sum.inl b) hb
      · exact hS (Sum.inr a) ha (Sum.inr b) hb
    · ext u
      cases u with
      | inl a => simp [f, S₁]
      | inr b => simp [f, S₂]
  · intro p _
    have hdisj : Disjoint (p.1.map ⟨Sum.inl, Sum.inl_injective⟩)
        (p.2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro u hu hv
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
      rcases hu with ⟨a, _, rfl⟩
      rcases hv with ⟨b, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [← pow_add]
    dsimp [f]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Independence polynomial of pathGraph n is fibPoly (n + 2). -/
private lemma indepPoly_pathGraph (n : ℕ) :
    indepPoly (SimpleGraph.pathGraph n) = fibPoly (n + 2) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have hfilt : (Finset.univ : Finset (Finset (Fin 0))).filter
          (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (SimpleGraph.pathGraph 0).Adj u v) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext x; exact Fin.elim0 x
        · rintro rfl u hu; simp at hu
      have hcalc : indepPoly (SimpleGraph.pathGraph 0) =
          ∑ S ∈ ({∅} : Finset (Finset (Fin 0))), (X : ℕ[X]) ^ S.card := by
        unfold indepPoly
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S
        rw [← hfilt]
        simp
      rw [hcalc]
      simp [fibPoly]
    | 1 =>
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : (0 : Fin 1) ∈ S
        · right; ext x; rw [Subsingleton.elim x 0]; simp [h0]
        · left; ext x; rw [Subsingleton.elim x 0]; simp [h0]
      have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter
          (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (SimpleGraph.pathGraph 1).Adj u v) = {∅, {0}} := by
        rw [huniv]
        ext S
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · intro u hu; simp at hu
        · intro u hu v hv
          simp only [Finset.mem_singleton] at hu hv
          subst hu; subst hv
          exact (SimpleGraph.pathGraph 1).loopless.irrefl 0
      have hcalc : indepPoly (SimpleGraph.pathGraph 1) =
          ∑ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), (X : ℕ[X]) ^ S.card := by
        unfold indepPoly
        congr 1
        ext S
        rw [← hfilt]
        simp
      rw [hcalc, Finset.sum_pair (by decide)]
      simp [fibPoly]
    | n + 2 =>
      let P := (Finset.univ : Finset (Finset (Fin (n + 2)))).filter
        (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (SimpleGraph.pathGraph (n + 2)).Adj u v)
      let P_out := P.filter (fun S => Fin.last (n + 1) ∉ S)
      let P_in := P.filter (fun S => Fin.last (n + 1) ∈ S)
      have hP_indep : indepPoly (SimpleGraph.pathGraph (n + 2)) = ∑ S ∈ P, (X : ℕ[X]) ^ S.card := by
        unfold indepPoly; congr 1; ext S; simp [P]
      have hsplit : ∑ S ∈ P, (X : ℕ[X]) ^ S.card =
          ∑ S ∈ P_out, (X : ℕ[X]) ^ S.card + ∑ S ∈ P_in, (X : ℕ[X]) ^ S.card := by
        rw [add_comm (∑ S ∈ P_out, (X : ℕ[X]) ^ S.card)]
        exact (Finset.sum_filter_add_sum_filter_not P (fun S => Fin.last (n + 1) ∈ S) _).symm
      have hP_out : ∑ S ∈ P_out, (X : ℕ[X]) ^ S.card = indepPoly (SimpleGraph.pathGraph (n + 1)) := by
        unfold indepPoly
        symm
        refine Finset.sum_bij (fun S _ => S.map (Fin.castSuccEmb)) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_out, P] at hS ⊢
          refine ⟨?_, ?_⟩
          · intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            have hadj : (SimpleGraph.pathGraph (n + 2)).Adj u'.castSucc v'.castSucc ↔
                (SimpleGraph.pathGraph (n + 1)).Adj u' v' := by
              simp [SimpleGraph.pathGraph_adj]
            rw [Fin.castSuccEmb_apply, Fin.castSuccEmb_apply, hadj]
            exact hS u' hu' v' hv'
          · simp [Fin.castSucc_ne_last]
        · intro S₁ _ S₂ _ h
          ext i
          have := Finset.ext_iff.mp h i.castSucc
          simpa [Finset.mem_map] using this
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_out, P] at hT
          let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => i.castSucc ∈ T)
          refine ⟨S, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            intro u hu v hv
            have hadj : (SimpleGraph.pathGraph (n + 1)).Adj u v ↔
                (SimpleGraph.pathGraph (n + 2)).Adj u.castSucc v.castSucc := by
              simp [SimpleGraph.pathGraph_adj]
            rw [hadj]
            exact hT.1 u.castSucc hu v.castSucc hv
          · ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [hT.2, Fin.castSucc_ne_last]
            · simp [S]
        · intro S _; rw [Finset.card_map]
      have hP_in : ∑ S ∈ P_in, (X : ℕ[X]) ^ S.card = X * indepPoly (SimpleGraph.pathGraph n) := by
        unfold indepPoly
        rw [Finset.mul_sum]
        symm
        let emb : Fin n ↪ Fin (n + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb
        refine Finset.sum_bij (fun S _ => insert (Fin.last (n + 1)) (S.map emb)) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_in, P] at hS ⊢
          refine ⟨?_, Finset.mem_insert_self _ _⟩
          intro u hu v hv
          simp only [Finset.mem_insert, Finset.mem_map] at hu hv
          rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
          · exact (SimpleGraph.pathGraph (n + 2)).loopless.irrefl _
          · simp only [SimpleGraph.pathGraph_adj, emb, Function.Embedding.trans_apply,
              Fin.castSuccEmb_apply, Fin.val_last, Fin.val_castSucc]
            have := v'.isLt; omega
          · simp only [SimpleGraph.pathGraph_adj, emb, Function.Embedding.trans_apply,
              Fin.castSuccEmb_apply, Fin.val_last, Fin.val_castSucc]
            have := u'.isLt; omega
          · have hadj : (SimpleGraph.pathGraph (n + 2)).Adj (emb u') (emb v') ↔
                (SimpleGraph.pathGraph n).Adj u' v' := by
              simp [SimpleGraph.pathGraph_adj, emb]
            rw [hadj]
            exact hS u' hu' v' hv'
        · intro S₁ _ S₂ _ h
          ext i
          have := Finset.ext_iff.mp h (emb i)
          have hne : emb i ≠ Fin.last (n + 1) := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [emb, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
              Fin.val_castSucc, Fin.val_last] at hval
            have := i.isLt; omega
          simpa [Finset.mem_insert, hne, Finset.mem_map] using this
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_in, P] at hT
          have hpenult : (Fin.last n).castSucc ∉ T := by
            intro hmem
            have hadj : (SimpleGraph.pathGraph (n + 2)).Adj (Fin.last n).castSucc (Fin.last (n + 1)) := by
              simp [SimpleGraph.pathGraph_adj]
            exact hT.1 _ hmem _ hT.2 hadj
          let S : Finset (Fin n) := Finset.univ.filter (fun i => emb i ∈ T)
          refine ⟨S, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            intro u hu v hv
            have hadj : (SimpleGraph.pathGraph n).Adj u v ↔
                (SimpleGraph.pathGraph (n + 2)).Adj (emb u) (emb v) := by
              simp [SimpleGraph.pathGraph_adj, emb]
            rw [hadj]
            exact hT.1 (emb u) hu (emb v) hv
          · ext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp [hT.2]
            · refine Fin.lastCases ?_ (fun i => ?_) j'
              · have hne1 : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
                have hne2 : ∀ i : Fin n, emb i ≠ (Fin.last n).castSucc := by
                  intro i heq
                  have hval := congrArg Fin.val heq
                  simp only [emb, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
                    Fin.val_castSucc, Fin.val_last] at hval
                  have := i.isLt; omega
                simp [hpenult, hne1, hne2]
              · have hne : emb i ≠ Fin.last (n + 1) := by
                  intro heq
                  have hval := congrArg Fin.val heq
                  simp only [emb, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
                    Fin.val_castSucc, Fin.val_last] at hval
                  have := i.isLt; omega
                change (emb i ∈ insert (Fin.last (n + 1)) (S.map emb)) ↔ emb i ∈ T
                simp [hne, S]
        · intro S _
          have hnot : Fin.last (n + 1) ∉ S.map emb := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ heq
            have hval := congrArg Fin.val heq
            simp only [emb, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
              Fin.val_castSucc, Fin.val_last] at hval
            have := i.isLt; omega
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ']
      rw [hP_indep, hsplit, hP_out, hP_in, ih (n + 1) (by omega), ih n (by omega)]
      rfl

/-- The k-cycle graph on Fin k (intended for k ≥ 3). -/
private def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v :=
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
    (u.val = 0 ∧ v.val + 1 = k ∧ 2 ≤ k) ∨ (v.val = 0 ∧ u.val + 1 = k ∧ 2 ≤ k)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by
    rcases h with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega⟩

/-- For k ≥ 3, I(C_k) = fibPoly (k + 1) + X * fibPoly (k - 1). -/
private lemma indepPoly_cycleGraph (k : ℕ) (hk : 3 ≤ k) :
    indepPoly (cycleGraph k) = fibPoly (k + 1) + X * fibPoly (k - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let P := (Finset.univ : Finset (Finset (Fin (m + 3)))).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (cycleGraph (m + 3)).Adj u v)
  let P_out := P.filter (fun S => Fin.last (m + 2) ∉ S)
  let P_in := P.filter (fun S => Fin.last (m + 2) ∈ S)
  have hP_indep : indepPoly (cycleGraph (m + 3)) = ∑ S ∈ P, (X : ℕ[X]) ^ S.card := by
    unfold indepPoly; congr 1; ext S; simp [P]
  have hsplit : ∑ S ∈ P, (X : ℕ[X]) ^ S.card =
      ∑ S ∈ P_out, (X : ℕ[X]) ^ S.card + ∑ S ∈ P_in, (X : ℕ[X]) ^ S.card := by
    rw [add_comm (∑ S ∈ P_out, (X : ℕ[X]) ^ S.card)]
    exact (Finset.sum_filter_add_sum_filter_not P (fun S => Fin.last (m + 2) ∈ S) _).symm
  have hP_out : ∑ S ∈ P_out, (X : ℕ[X]) ^ S.card = indepPoly (SimpleGraph.pathGraph (m + 2)) := by
    unfold indepPoly
    symm
    refine Finset.sum_bij (fun S _ => S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_out, P] at hS ⊢
      refine ⟨?_, by simp [Fin.castSucc_ne_last]⟩
      intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      have hadj : (cycleGraph (m + 3)).Adj u'.castSucc v'.castSucc ↔
          (SimpleGraph.pathGraph (m + 2)).Adj u' v' := by
        simp only [cycleGraph, SimpleGraph.pathGraph_adj, Fin.val_castSucc]
        have := u'.isLt; have := v'.isLt
        omega
      rw [Fin.castSuccEmb_apply, Fin.castSuccEmb_apply, hadj]
      exact hS u' hu' v' hv'
    · intro S₁ _ S₂ _ h
      ext i
      have := Finset.ext_iff.mp h i.castSucc
      simpa [Finset.mem_map] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_out, P] at hT
      let S : Finset (Fin (m + 2)) := Finset.univ.filter (fun i => i.castSucc ∈ T)
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        intro u hu v hv
        have hadj : (SimpleGraph.pathGraph (m + 2)).Adj u v ↔
            (cycleGraph (m + 3)).Adj u.castSucc v.castSucc := by
          simp only [cycleGraph, SimpleGraph.pathGraph_adj, Fin.val_castSucc]
          have := u.isLt; have := v.isLt
          omega
        rw [hadj]
        exact hT.1 u.castSucc hu v.castSucc hv
      · ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [hT.2, Fin.castSucc_ne_last]
        · simp [S]
    · intro S _; rw [Finset.card_map]
  have hP_in : ∑ S ∈ P_in, (X : ℕ[X]) ^ S.card = X * indepPoly (SimpleGraph.pathGraph m) := by
    unfold indepPoly
    rw [Finset.mul_sum]
    symm
    -- Embed Fin m into Fin (m + 3) via i ↦ i + 1 (avoiding 0, m+1, and m+2)
    let emb : Fin m ↪ Fin (m + 3) :=
      ⟨fun i => ⟨i.val + 1, by omega⟩, fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hemb_val : ∀ i : Fin m, (emb i).val = i.val + 1 := fun _ => rfl
    refine Finset.sum_bij (fun S _ => insert (Fin.last (m + 2)) (S.map emb)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_in, P] at hS ⊢
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_map] at hu hv
      rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
      · exact (cycleGraph (m + 3)).loopless.irrefl _
      · simp only [cycleGraph, hemb_val, Fin.val_last]
        have := v'.isLt; omega
      · simp only [cycleGraph, hemb_val, Fin.val_last]
        have := u'.isLt; omega
      · have hadj : (cycleGraph (m + 3)).Adj (emb u') (emb v') ↔
            (SimpleGraph.pathGraph m).Adj u' v' := by
          simp only [cycleGraph, SimpleGraph.pathGraph_adj, hemb_val]
          have := u'.isLt; have := v'.isLt
          omega
        rw [hadj]
        exact hS u' hu' v' hv'
    · intro S₁ _ S₂ _ h
      ext i
      have := Finset.ext_iff.mp h (emb i)
      have hne : emb i ≠ Fin.last (m + 2) := by
        intro heq; have hval := congrArg Fin.val heq
        rw [hemb_val, Fin.val_last] at hval
        have := i.isLt; omega
      simpa [Finset.mem_insert, hne, Finset.mem_map] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_in, P] at hT
      have h0not : (0 : Fin (m + 3)) ∉ T := by
        intro hmem
        have hadj : (cycleGraph (m + 3)).Adj 0 (Fin.last (m + 2)) :=
          Or.inr (Or.inr (Or.inl ⟨rfl, by simp, by omega⟩))
        exact hT.1 _ hmem _ hT.2 hadj
      have hpenult : (⟨m + 1, by omega⟩ : Fin (m + 3)) ∉ T := by
        intro hmem
        have hadj : (cycleGraph (m + 3)).Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2)) :=
          Or.inl (by simp)
        exact hT.1 _ hmem _ hT.2 hadj
      let S : Finset (Fin m) := Finset.univ.filter (fun i => emb i ∈ T)
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        intro u hu v hv
        have hadj : (SimpleGraph.pathGraph m).Adj u v ↔
            (cycleGraph (m + 3)).Adj (emb u) (emb v) := by
          simp only [cycleGraph, SimpleGraph.pathGraph_adj, hemb_val]
          have := u.isLt; have := v.isLt
          omega
        rw [hadj]
        exact hT.1 (emb u) hu (emb v) hv
      · ext j
        by_cases hj_last : j = Fin.last (m + 2)
        · subst hj_last; simp [hT.2]
        · by_cases hj0 : j = 0
          · subst hj0
            have hne1 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
              intro h; have := congrArg Fin.val h; simp at this
            have hne2 : ∀ i : Fin m, emb i ≠ 0 := by
              intro i h; have hval := congrArg Fin.val h; rw [hemb_val] at hval; simp at hval
            simp [h0not, hne1, hne2]
          · by_cases hjpen : j = ⟨m + 1, by omega⟩
            · subst hjpen
              have hne1 : (⟨m + 1, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) := by
                intro h; have := congrArg Fin.val h; simp at this
              have hne2 : ∀ i : Fin m, emb i ≠ ⟨m + 1, by omega⟩ := by
                intro i h; have hval := congrArg Fin.val h; rw [hemb_val] at hval
                have := i.isLt; simp at hval; omega
              simp [hpenult, hne1, hne2]
            · have hj_val_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
              have hj_val_lt : j.val < m + 1 := by
                have := j.isLt
                have hne_l : j.val ≠ m + 2 := fun h => hj_last (Fin.ext h)
                have hne_p : j.val ≠ m + 1 := fun h => hjpen (Fin.ext h)
                omega
              let i : Fin m := ⟨j.val - 1, by omega⟩
              have hj_eq : j = emb i := Fin.ext (by rw [hemb_val]; dsimp [i]; omega)
              rw [hj_eq]
              have hne : emb i ≠ Fin.last (m + 2) := by
                intro h; have hval := congrArg Fin.val h; rw [hemb_val, Fin.val_last] at hval
                have := i.isLt; omega
              simp [hne, S]
    · intro S _
      have hnot : Fin.last (m + 2) ∉ S.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro i _ heq
        have hval := congrArg Fin.val heq; rw [hemb_val, Fin.val_last] at hval
        have := i.isLt; omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ']
  rw [hP_indep, hsplit, hP_out, hP_in, indepPoly_pathGraph (m + 2), indepPoly_pathGraph m]
  have h1 : m + 3 + 1 = m + 2 + 2 := by omega
  have h2 : m + 3 - 1 = m + 2 := by omega
  rw [h1, h2]

/-- Connectedness of pathGraph n for n ≥ 1. -/
private lemma pathGraph_connected (n : ℕ) (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices ∀ k : ℕ, ∀ hk : k < n, (SimpleGraph.pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ by
    exact (this u.val u.isLt).symm.trans (this v.val v.isLt)
  intro k
  induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro hk
    have hadj : (SimpleGraph.pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    exact (ih (by omega)).trans hadj.reachable

/-- Connectedness of cycleGraph k for k ≥ 3. -/
private lemma cycleGraph_connected (k : ℕ) (hk : 3 ≤ k) :
    (cycleGraph k).Connected := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices ∀ j : ℕ, ∀ hj : j < k, (cycleGraph k).Reachable ⟨0, by omega⟩ ⟨j, hj⟩ by
    exact (this u.val u.isLt).symm.trans (this v.val v.isLt)
  intro j
  induction j with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ j ih =>
    intro hj
    have hadj : (cycleGraph k).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := Or.inl rfl
    exact (ih (by omega)).trans hadj.reachable

/-- Connected components of a disjoint union biject with the sum of connected components. -/
private noncomputable def disjUnion_connectedComponentEquiv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (disjUnion G₁ G₂).ConnectedComponent ≃ G₁.ConnectedComponent ⊕ G₂.ConnectedComponent := by
  have hreach_inl : ∀ a b : V₁, (disjUnion G₁ G₂).Reachable (Sum.inl a) (Sum.inl b) ↔
      G₁.Reachable a b := by
    intro a b
    constructor
    · rintro ⟨w⟩
      suffices ∀ (u v : V₁ ⊕ V₂), (disjUnion G₁ G₂).Walk u v →
          ∀ a' b', u = Sum.inl a' → v = Sum.inl b' → G₁.Reachable a' b' from
        this _ _ w a b rfl rfl
      intro u v w
      induction w with
      | nil =>
        intro a' b' ha hb
        have : a' = b' := Sum.inl.inj (ha.symm.trans hb)
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons u' v' w' hadj rest ih =>
        intro a' b' ha hb
        subst ha
        cases v' with
        | inl c =>
          have hadj1 : G₁.Adj a' c := hadj
          exact hadj1.reachable.trans (ih c b' rfl hb)
        | inr c => exact False.elim hadj
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a' b' c' hadj rest ih =>
        have h1 : (disjUnion G₁ G₂).Adj (Sum.inl a') (Sum.inl b') := hadj
        exact h1.reachable.trans ih
  have hreach_inr : ∀ a b : V₂, (disjUnion G₁ G₂).Reachable (Sum.inr a) (Sum.inr b) ↔
      G₂.Reachable a b := by
    intro a b
    constructor
    · rintro ⟨w⟩
      suffices ∀ (u v : V₁ ⊕ V₂), (disjUnion G₁ G₂).Walk u v →
          ∀ a' b', u = Sum.inr a' → v = Sum.inr b' → G₂.Reachable a' b' from
        this _ _ w a b rfl rfl
      intro u v w
      induction w with
      | nil =>
        intro a' b' ha hb
        have : a' = b' := Sum.inr.inj (ha.symm.trans hb)
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons u' v' w' hadj rest ih =>
        intro a' b' ha hb
        subst ha
        cases v' with
        | inl c => exact False.elim hadj
        | inr c =>
          have hadj2 : G₂.Adj a' c := hadj
          exact hadj2.reachable.trans (ih c b' rfl hb)
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a' b' c' hadj rest ih =>
        have h1 : (disjUnion G₁ G₂).Adj (Sum.inr a') (Sum.inr b') := hadj
        exact h1.reachable.trans ih
  have hno_cross : ∀ (a : V₁) (b : V₂), ¬ (disjUnion G₁ G₂).Reachable (Sum.inl a) (Sum.inr b) := by
    rintro a b ⟨w⟩
    suffices ∀ (u v : V₁ ⊕ V₂), (disjUnion G₁ G₂).Walk u v →
        ∀ a' b', u = Sum.inl a' → v = Sum.inr b' → False from
      this _ _ w a b rfl rfl
    intro u v w
    induction w with
    | nil => intro a' b' ha hb; exact Sum.inl_ne_inr (ha.symm.trans hb)
    | @cons u' v' w' hadj rest ih =>
      intro a' b' ha hb
      subst ha
      cases v' with
      | inl c => exact ih c b' rfl hb
      | inr c => exact hadj
  refine
    { toFun := Quot.lift
        (fun u => match u with
          | Sum.inl a => Sum.inl (G₁.connectedComponentMk a)
          | Sum.inr b => Sum.inr (G₂.connectedComponentMk b))
        (by
          intro u v hr
          cases u with
          | inl a =>
            cases v with
            | inl b => exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr ((hreach_inl a b).mp hr))
            | inr b => exact (hno_cross a b hr).elim
          | inr a =>
            cases v with
            | inl b => exact (hno_cross b a hr.symm).elim
            | inr b => exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.eq.mpr ((hreach_inr a b).mp hr)))
      invFun := fun s => match s with
        | Sum.inl c => Quot.lift (fun a => (disjUnion G₁ G₂).connectedComponentMk (Sum.inl a))
            (fun a b hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_inl a b).mpr hr)) c
        | Sum.inr c => Quot.lift (fun b => (disjUnion G₁ G₂).connectedComponentMk (Sum.inr b))
            (fun a b hr => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_inr a b).mpr hr)) c
      left_inv := fun c => by
        induction c using Quot.ind with
        | _ u => cases u <;> rfl
      right_inv := fun s => by
        cases s with
        | inl c =>
          induction c using Quot.ind with
          | _ a => rfl
        | inr c =>
          induction c using Quot.ind with
          | _ b => rfl }

private lemma card_connectedComponent_of_connected {V : Type*} {G : SimpleGraph V}
    (h : G.Connected) : Nat.card G.ConnectedComponent = 1 := by
  obtain ⟨v₀⟩ := h.nonempty
  haveI : Unique G.ConnectedComponent :=
    { default := G.connectedComponentMk v₀
      uniq := fun c => by
        induction c using Quot.ind with
        | _ v => exact SimpleGraph.ConnectedComponent.eq.mpr (h v v₀) }
  exact Nat.card_unique

/-- Transport a graph along an equivalence of vertex types. -/
private def transportGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private def transportGraphIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g transportGraph G e where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [transportGraph]

/-- Inductive construction of graphs on Fin (3 * 2^r - 2) with i+1 connected components
and the same independence polynomial as pathGraph (3 * 2^r - 2). -/
private def familyGraph : (r : ℕ) → (i : ℕ) → i ≤ r → SimpleGraph (Fin (3 * 2 ^ r - 2))
  | r, 0, _ => SimpleGraph.pathGraph (3 * 2 ^ r - 2)
  | 0, i + 1, hi => (Nat.not_succ_le_zero i hi).elim
  | r + 1, i + 1, hi =>
    let G_prev := familyGraph r i (Nat.le_of_succ_le_succ hi)
    let C := cycleGraph (3 * 2 ^ r)
    let hsum : (3 * 2 ^ r - 2) + 3 * 2 ^ r = 3 * 2 ^ (r + 1) - 2 := by
      have hpos : 2 ≤ 3 * 2 ^ r := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    transportGraph (disjUnion G_prev C) (finSumFinEquiv.trans (finCongr hsum))

private lemma familyGraph_indepPoly (r i : ℕ) (hi : i ≤ r) :
    indepPoly (familyGraph r i hi) = indepPoly (SimpleGraph.pathGraph (3 * 2 ^ r - 2)) := by
  induction r generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; rfl
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i =>
      dsimp only [familyGraph]
      have hpos : 2 ≤ 3 * 2 ^ r := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      have h3 : 3 ≤ 3 * 2 ^ r := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      rw [← indepPoly_congr (transportGraphIso _ _), indepPoly_disjUnion,
        ih i (Nat.le_of_succ_le_succ hi), indepPoly_pathGraph, indepPoly_cycleGraph _ h3,
        indepPoly_pathGraph]
      have h1 : 3 * 2 ^ r - 2 + 2 = 3 * 2 ^ r := by omega
      have h2 : 3 * 2 ^ (r + 1) - 2 + 2 = 2 * (3 * 2 ^ r) := by
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      rw [h1, h2]
      exact (fibPoly_two_mul (3 * 2 ^ r) (by omega)).symm

private lemma familyGraph_components (r i : ℕ) (hi : i ≤ r) :
    Nat.card (familyGraph r i hi).ConnectedComponent = i + 1 := by
  induction r generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    dsimp [familyGraph]
    exact card_connectedComponent_of_connected (pathGraph_connected (3 * 2 ^ 0 - 2) (by norm_num))
  | succ r ih =>
    cases i with
    | zero =>
      dsimp [familyGraph]
      have hpos : 1 ≤ 3 * 2 ^ (r + 1) - 2 := by
        have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
      exact card_connectedComponent_of_connected (pathGraph_connected (3 * 2 ^ (r + 1) - 2) hpos)
    | succ i =>
      dsimp only [familyGraph]
      haveI : Finite (familyGraph r i (Nat.le_of_succ_le_succ hi)).ConnectedComponent :=
        Finite.of_surjective _ Quot.mk_surjective
      haveI : Finite (cycleGraph (3 * 2 ^ r)).ConnectedComponent :=
        Finite.of_surjective _ Quot.mk_surjective
      have hsum : (3 * 2 ^ r - 2) + 3 * 2 ^ r = 3 * 2 ^ (r + 1) - 2 := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      have eIso := transportGraphIso
        (disjUnion (familyGraph r i (Nat.le_of_succ_le_succ hi)) (cycleGraph (3 * 2 ^ r)))
        (finSumFinEquiv.trans (finCongr hsum))
      have eComp1 := eIso.connectedComponentEquiv
      have eComp2 := disjUnion_connectedComponentEquiv
        (familyGraph r i (Nat.le_of_succ_le_succ hi)) (cycleGraph (3 * 2 ^ r))
      have hcard_eq : Nat.card (transportGraph _ _).ConnectedComponent =
          Nat.card ((familyGraph r i (Nat.le_of_succ_le_succ hi)).ConnectedComponent ⊕
            (cycleGraph (3 * 2 ^ r)).ConnectedComponent) :=
        Nat.card_congr (eComp1.symm.trans eComp2)
      rw [hcard_eq, Nat.card_sum, ih i (Nat.le_of_succ_le_succ hi)]
      have h3 : 3 ≤ 3 * 2 ^ r := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      rw [card_connectedComponent_of_connected (cycleGraph_connected _ h3)]

private theorem main_proof :
    ∀ m : ℕ, ∃ n : ℕ, Even n ∧ ∃ G : Fin m → SimpleGraph (Fin n),
      (∀ i, indepPoly (G i) = indepPoly (SimpleGraph.pathGraph n)) ∧
      ∀ i j, i ≠ j → IsEmpty (G i ≃g G j) := by
  intro m
  let r := m + 1
  let n := 3 * 2 ^ r - 2
  have heven : Even n := by
    refine ⟨3 * 2 ^ m - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    dsimp [n, r]
    omega
  let G : Fin m → SimpleGraph (Fin n) := fun i =>
    familyGraph r i.val (by have := i.isLt; dsimp [r]; omega)
  refine ⟨n, heven, G, fun i => familyGraph_indepPoly r i.val _, fun i j hij => ⟨fun e => ?_⟩⟩
  have hcard : Nat.card (G i).ConnectedComponent = Nat.card (G j).ConnectedComponent :=
    Nat.card_congr e.connectedComponentEquiv
  rw [familyGraph_components r i.val _, familyGraph_components r j.val _] at hcard
  exact hij (Fin.ext (by omega))

end OMA_Proof_arxiv_1810_05317

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05317.main :=
  OMA_Proof_arxiv_1810_05317.main_proof
