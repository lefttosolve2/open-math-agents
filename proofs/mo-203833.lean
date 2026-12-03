import OMAStatements.S_mo_203833
import Mathlib

namespace OMA.P_mo_203833

noncomputable section

open OMA.S_mo_203833
open scoped Classical

private abbrev EdgeType (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def toGraph {n : ℕ} (f : EdgeType n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, f ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩ = true
  symm := ⟨by
    rintro u v ⟨h, hf⟩
    refine ⟨h.symm, ?_⟩
    convert hf using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩

private lemma mem_edgeSet_toGraph {n : ℕ} (f : EdgeType n → Bool) (e : EdgeType n) :
    e.1 ∈ (toGraph f).edgeSet ↔ f e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    simp only [toGraph, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨_, hf⟩ => hf, fun hf => ⟨huv, hf⟩⟩

private def graphEquiv (n : ℕ) : (EdgeType n → Bool) ≃ SimpleGraph (Fin n) where
  toFun := toGraph
  invFun G := fun e => decide (e.1 ∈ G.edgeSet)
  left_inv f := by
    ext e
    simp [mem_edgeSet_toGraph]
  right_inv G := by
    ext u v
    simp only [toGraph, decide_eq_true_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩

private lemma card_edgeType (n : ℕ) : Fintype.card (EdgeType n) = n.choose 2 := by
  have h1 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at h1
  rw [← h1, ← Fintype.card_coe]
  refine Fintype.card_congr (α := EdgeType n) (β := (⊤ : SimpleGraph (Fin n)).edgeFinset) ?_
  refine
    { toFun := fun e => ⟨e.1, by simp [e.2]⟩
      invFun := fun e => ⟨e.1, by
        have hm := e.2
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] using hm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_edgeFinset_toGraph {n : ℕ} (f : EdgeType n → Bool) :
    (toGraph f).edgeFinset.card = (Finset.univ.filter fun e : EdgeType n => f e = true).card := by
  refine Finset.card_bij (fun e he => ⟨e, by
      have hm : e ∈ (toGraph f).edgeSet := by simpa [SimpleGraph.mem_edgeFinset] using he
      exact (toGraph f).not_isDiag_of_mem_edgeSet hm⟩)
    (fun e he => ?_) (fun _ _ _ _ h => by simpa using congrArg Subtype.val h) (fun e he => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mem_edgeSet_toGraph]
    simpa [SimpleGraph.mem_edgeFinset] using he
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨e.1, ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_toGraph]
    exact he

private lemma erProb_toGraph {n : ℕ} (p : ℝ) (f : EdgeType n → Bool) :
    erProb n p (toGraph f) = ∏ e : EdgeType n, (if f e then p else 1 - p) := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (EdgeType n))
    (fun e => f e = true) (fun e => if f e then p else 1 - p)).symm
  rw [hsplit]
  have h1 : ∏ e ∈ Finset.univ.filter (fun e : EdgeType n => f e = true),
      (if f e then p else 1 - p) =
      p ^ (Finset.univ.filter (fun e : EdgeType n => f e = true)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [he]
  have h2 : ∏ e ∈ Finset.univ.filter (fun e : EdgeType n => ¬ f e = true),
      (if f e then p else 1 - p) =
      (1 - p) ^ (Finset.univ.filter (fun e : EdgeType n => ¬ f e = true)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [he]
  rw [h1, h2, erProb, card_edgeFinset_toGraph]
  congr 2
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (EdgeType n))) (p := fun e => f e = true)
  rw [Finset.card_univ, card_edgeType] at hsum
  omega

private def incidentEquiv {n : ℕ} (v : Fin n) :
    {w : Fin n // w ≠ v} ≃ {e : EdgeType n // v ∈ e.1} where
  toFun w := ⟨⟨s(v, w.1), by simpa [Sym2.mk_isDiag_iff] using w.2.symm⟩, by simp⟩
  invFun e := ⟨Sym2.Mem.other e.2, by
    intro h
    have heq : s(v, Sym2.Mem.other e.2) = e.1.1 := Sym2.other_spec e.2
    rw [h] at heq
    exact e.1.2 (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    have hspec := Sym2.other_spec (a := v) (z := s(v, w.1)) (by simp)
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd h1.symm w.2
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact Sym2.other_spec e.2

private lemma degree_toGraph_eq {n : ℕ} (f : EdgeType n → Bool) (v : Fin n) :
    (toGraph f).degree v =
      (Finset.univ.filter fun e : {e : EdgeType n // v ∈ e.1} => f e.1 = true).card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij
    (fun w hw => incidentEquiv v ⟨w, by
      have hadj : (toGraph f).Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
      exact ((toGraph f).ne_of_adj hadj).symm⟩)
    (fun w hw => ?_)
    (fun w₁ hw₁ w₂ hw₂ h => by
      have h' := (incidentEquiv v).injective h
      exact congrArg Subtype.val h')
    (fun e he => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, incidentEquiv, Equiv.coe_fn_mk]
    have hadj : (toGraph f).Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
    rcases hadj with ⟨_, hf⟩
    exact hf
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    set w := (incidentEquiv v).symm e
    refine ⟨w.1, ?_, by simp [w]⟩
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨w.2.symm, ?_⟩
    have hval : (⟨s(v, w.1), by simpa [Sym2.mk_isDiag_iff] using w.2.symm⟩ : EdgeType n) = e.1 := by
      have := (incidentEquiv v).apply_symm_apply e
      exact congrArg Subtype.val this
    simpa [hval] using he

private lemma card_incident {n : ℕ} (v : Fin n) :
    Fintype.card {e : EdgeType n // v ∈ e.1} = n - 1 := by
  rw [← Fintype.card_congr (incidentEquiv v)]
  simp [Fintype.card_subtype_compl]

private lemma sum_degree_one_vertex {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (v : Fin n) :
    ∑ G : SimpleGraph (Fin n), (if G.degree v = 1 then erProb n p G else 0) =
      ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2) := by
  rw [← Equiv.sum_comp (graphEquiv n)]
  have hstep : ∀ f : EdgeType n → Bool,
      (if (graphEquiv n f).degree v = 1 then erProb n p (graphEquiv n f) else 0) =
        if (Finset.univ.filter fun e : {e : EdgeType n // v ∈ e.1} => f e.1 = true).card = 1
          then ∏ e : EdgeType n, (if f e then p else 1 - p)
          else 0 := by
    intro f
    change (if (toGraph f).degree v = 1 then erProb n p (toGraph f) else 0) = _
    rw [degree_toGraph_eq, erProb_toGraph]
  simp_rw [hstep]
  let I := {e : EdgeType n // v ∈ e.1}
  let N := {e : EdgeType n // ¬ v ∈ e.1}
  let eqv : (EdgeType n → Bool) ≃ (I → Bool) × (N → Bool) :=
    (Equiv.arrowCongr (Equiv.sumCompl (fun e : EdgeType n => v ∈ e.1)).symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow I N Bool)
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hprod : ∀ (f₁ : I → Bool) (f₂ : N → Bool),
      ∏ e : EdgeType n, (if eqv.symm (f₁, f₂) e then p else 1 - p) =
        (∏ e : I, if f₁ e then p else 1 - p) * (∏ e : N, if f₂ e then p else 1 - p) := by
    intro f₁ f₂
    rw [← Equiv.prod_comp (Equiv.sumCompl (fun e : EdgeType n => v ∈ e.1)), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_
      simp [eqv]
    · refine Finset.prod_congr rfl fun e _ => ?_
      simp [eqv]
  have hfilt : ∀ (f₁ : I → Bool) (f₂ : N → Bool),
      (Finset.univ.filter fun e : I => eqv.symm (f₁, f₂) e.1 = true) =
        Finset.univ.filter fun e : I => f₁ e = true := by
    intro f₁ f₂
    ext e
    simp [eqv]
  have hbody : ∀ (f₁ : I → Bool) (f₂ : N → Bool),
      (if (Finset.univ.filter fun e : {e : EdgeType n // v ∈ e.1} =>
            eqv.symm (f₁, f₂) e.1 = true).card = 1
        then ∏ e : EdgeType n, (if eqv.symm (f₁, f₂) e then p else 1 - p)
        else 0) =
      if (Finset.univ.filter fun e : I => f₁ e = true).card = 1
        then (∏ e : I, if f₁ e then p else 1 - p) * (∏ e : N, if f₂ e then p else 1 - p)
        else 0 := fun f₁ f₂ => by
    rw [hprod f₁ f₂, hfilt f₁ f₂]
  simp_rw [hbody]
  have hfactor : ∀ f₁ : I → Bool,
      ∑ f₂ : N → Bool,
        (if (Finset.univ.filter fun e : I => f₁ e = true).card = 1
          then (∏ e : I, if f₁ e then p else 1 - p) * (∏ e : N, if f₂ e then p else 1 - p)
          else 0) =
        if (Finset.univ.filter fun e : I => f₁ e = true).card = 1
          then ∏ e : I, if f₁ e then p else 1 - p
          else 0 := by
    intro f₁
    split_ifs
    · rw [← Finset.mul_sum]
      have h1 : (∑ f₂ : N → Bool, ∏ e : N, if f₂ e then p else 1 - p) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : N) (b : Bool) => if b then p else 1 - p)]
        simp
      rw [h1, mul_one]
    · simp
  simp_rw [hfactor, ← Finset.sum_filter]
  have hbij : ∑ f₁ ∈ Finset.univ.filter (fun f₁ : I → Bool =>
        (Finset.univ.filter fun e : I => f₁ e = true).card = 1),
      ∏ e : I, (if f₁ e then p else 1 - p) =
      ∑ e₀ : I, p * (1 - p) ^ (n - 2) := by
    symm
    refine Finset.sum_bij (fun e₀ _ => fun e : I => decide (e = e₀)) ?_ ?_ ?_ ?_
    · intro e₀ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [Finset.filter_eq' Finset.univ e₀]
      simp
    · intro e₁ _ e₂ _ h
      have := congrFun h e₁
      simpa using this
    · intro f₁ hf₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hf₁
      refine ⟨e₀, Finset.mem_univ e₀, ?_⟩
      ext e
      have hmem : e ∈ Finset.univ.filter (fun x : I => f₁ x = true) ↔ e = e₀ := by
        rw [he₀, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hfe : f₁ e <;> simp_all
    · intro e₀ _
      rw [← Finset.mul_prod_erase Finset.univ (fun e : I => if decide (e = e₀) then p else 1 - p)
        (Finset.mem_univ e₀)]
      simp only [decide_true, ↓reduceIte]
      congr 1
      have herase : ∏ e ∈ Finset.univ.erase e₀, (if decide (e = e₀) then p else 1 - p) =
          (1 - p) ^ (Finset.univ.erase e₀).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun e he => ?_
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
        simp [hne]
      rw [herase, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, card_incident]
      congr 1
  rw [hbij, Finset.sum_const, Finset.card_univ, card_incident, nsmul_eq_mul]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

end

end OMA.P_mo_203833

theorem OMA.solution : type_of% @OMA.S_mo_203833.main := by
  open scoped Classical in
  open OMA.S_mo_203833 OMA.P_mo_203833 in
  intro n p hn _ _
  have hlin : ∑ G : SimpleGraph (Fin n), erProb n p G * (leafCount G : ℝ) =
      ∑ v : Fin n, ∑ G : SimpleGraph (Fin n), if G.degree v = 1 then erProb n p G else 0 := by
    have hinner : ∀ G : SimpleGraph (Fin n),
        erProb n p G * (leafCount G : ℝ) =
          ∑ v : Fin n, if G.degree v = 1 then erProb n p G else 0 := by
      intro G
      simp only [leafCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hlin]
  simp_rw [sum_degree_one_vertex hn p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
