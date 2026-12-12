import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

/-!
# From asymptotic fractional cuts to exact odd-cycle transversals

Reduction opg-odd-cycle-transversal-in-triangle-free-graphs.R2.H2.R1
Credit: @vovakirdan

It suffices to work on edge-maximal triangle-free graphs of sufficiently
large order divisible by five. The two regimes are separated according
to whether the saturated graph admits a three-colouring. The input is
allowed arbitrary positive error in the normalised objective and spins
anywhere in the real interval from -1 to 1.

Blow up every vertex to a common number of independent twins, saturate,
then average the spins of the twins. The quadratic objective is affine
in each coordinate separately, so rounding never needs to increase it.
A sign cut counts each monochromatic edge with weight four, and
integrality removes the remaining error. For background on the blow-up
principle in this problem see arXiv:2606.28041.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → 5 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → G.Colorable 3 →
    ∃ f : V → ℝ, (∀ v, |f v| ≤ 1) ∧
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then 1 + f u * f v else 0) ≤
        (4 + ε) * (Fintype.card V : ℝ) ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → 5 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    ∃ f : V → ℝ, (∀ v, |f v| ≤ 1) ∧
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then 1 + f u * f v else 0) ≤
        (4 + ε) * (Fintype.card V : ℝ) ^ 2

variable {V : Type} [Fintype V]

lemma round_one (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) (w : V) :
    ∃ y : ℝ, |y| = 1 ∧
      (∑ u : V, ∑ v : V, if G.Adj u v then
        1 + Function.update f w y u * Function.update f w y v else 0) ≤
      (∑ u : V, ∑ v : V, if G.Adj u v then 1 + f u * f v else 0) := by
  let E (y : ℝ) := ∑ u : V, ∑ v : V, if G.Adj u v then
    1 + Function.update f w y u * Function.update f w y v else 0
  let X := ∑ u : V, ∑ v : V, if G.Adj u v then 1 + f u * f v else 0
  have he : (1 + f w) * E 1 + (1 - f w) * E (-1) = 2 * X := by
    unfold E X
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp only [if_pos h]
      by_cases hu : u = w
      · subst u
        simp only [Function.update_self, Function.update_of_ne h.ne.symm]
        ring
      · by_cases hv : v = w
        · subst v
          simp only [Function.update_self, Function.update_of_ne hu]
          ring
        · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
          ring
    · simp [h]
  obtain ⟨hl,hu⟩ := abs_le.mp (hf w)
  by_cases h : E 1 ≤ E (-1)
  · refine ⟨1,by norm_num,?_⟩
    change E 1 ≤ X
    linarith only [he, mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - f w by linarith)]
  · refine ⟨-1,by norm_num,?_⟩
    change E (-1) ≤ X
    linarith only [he, mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ 1 + f w by linarith)]

lemma round_set (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) (s : Finset V) :
    ∃ g : V → ℝ, (∀ v, |g v| ≤ 1) ∧ (∀ v ∈ s, |g v| = 1) ∧
      (∑ u : V, ∑ v : V, if G.Adj u v then 1 + g u * g v else 0) ≤
      (∑ u : V, ∑ v : V, if G.Adj u v then 1 + f u * f v else 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp,le_rfl⟩
  | @insert w s _ ih =>
    obtain ⟨g,hg,hgs,hgf⟩ := ih
    obtain ⟨y,hy,he⟩ := round_one G g hg w
    refine ⟨Function.update g w y, ?_, ?_, he.trans hgf⟩
    · intro v
      by_cases h : v = w
      · subst v; simp [hy]
      · simpa only [Function.update_of_ne h] using hg v
    · intro v hv
      by_cases h : v = w
      · subst v; simp [hy]
      · rw [Function.update_of_ne h]
        exact hgs v ((mem_insert.mp hv).resolve_left h)

lemma lift_free {U : Type} (G : SimpleGraph U) (hg : G.CliqueFree 3) (t : ℕ) :
    (G.comap (Prod.fst : U × Fin t → U)).CliqueFree 3 := by
  intro s hs
  apply hg (s.image Prod.fst)
  constructor
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hs.isClique hu hv (fun h => hxy (congrArg Prod.fst h))
  · rw [Finset.card_image_of_injOn, hs.card_eq]
    intro u hu v hv he
    by_contra hn
    have ha : G.Adj u.1 v.1 := hs.isClique hu hv hn
    exact ha.ne he

lemma compress (G : SimpleGraph V) (t : ℕ) (ht : 0 < (t : ℝ)) (f : V × Fin t → ℝ) :
    let g := fun u : V => (∑ i : Fin t, f (u,i)) / (t : ℝ)
    (∑ p : V × Fin t, ∑ q : V × Fin t, if G.Adj p.1 q.1 then 1 + f p * f q else 0) =
    (t : ℝ)^2 * (∑ u : V, ∑ v : V, if G.Adj u v then 1 + g u * g v else 0) := by
  intro g
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · simp only [if_pos huv, Finset.sum_add_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold g
    field_simp
  · simp [huv]

lemma approx (h₁ : H1) (h₂ : H2) (G : SimpleGraph V) (hg : G.CliqueFree 3)
    (hn : 5 ≤ Fintype.card V) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : V → ℝ, (∀ v, |g v| ≤ 1) ∧
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then 1 + g u * g v else 0) ≤
        (4 + ε) * (Fintype.card V : ℝ)^2 := by
  obtain ⟨m,hm⟩ := h₁ ε hε
  obtain ⟨n,hn'⟩ := h₂ ε hε
  let t := 5 * (m + n + 1)
  have ht : 0 < (t : ℝ) := by unfold t; positivity
  let H := G.comap (Prod.fst : V × Fin t → V)
  obtain ⟨J,hHJ,hJ⟩ := Finite.exists_le_maximal
    (p := fun J : SimpleGraph (V × Fin t) => J.CliqueFree 3)
    (show H.CliqueFree 3 from lift_free G hg t)
  have hc : Fintype.card (V × Fin t) = Fintype.card V * t := by simp
  have hc' : t ≤ Fintype.card (V × Fin t) := by
    rw [hc]
    exact Nat.le_mul_of_pos_left t (by omega)
  have hdiv : 5 ∣ Fintype.card (V × Fin t) := by
    rw [hc]
    exact dvd_mul_of_dvd_right (dvd_mul_right 5 _) _
  obtain ⟨f,hf,he⟩ : ∃ f : V × Fin t → ℝ, (∀ v, |f v| ≤ 1) ∧
      25 * (∑ u, ∑ v, if J.Adj u v then 1 + f u * f v else 0) ≤
        (4 + ε) * (Fintype.card (V × Fin t) : ℝ)^2 := by
    by_cases h : J.Colorable 3
    · exact hm _ J (le_trans (show m ≤ t by unfold t; omega) hc') hdiv hJ h
    · exact hn' _ J (le_trans (show n ≤ t by unfold t; omega) hc') hdiv hJ h
  let g := fun u : V => (∑ i : Fin t, f (u,i)) / (t : ℝ)
  refine ⟨g,?_,?_⟩
  · intro u
    unfold g
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hf (u,i))).trans (by simp))
  · have hmono :
        (∑ p : V × Fin t, ∑ q : V × Fin t, if G.Adj p.1 q.1 then 1 + f p * f q else 0) ≤
        (∑ p, ∑ q, if J.Adj p q then 1 + f p * f q else 0) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      by_cases h : G.Adj p.1 q.1
      · have hj : J.Adj p q := hHJ (show H.Adj p q from h)
        simp only [if_pos h, if_pos hj, le_refl]
      · rw [if_neg h]
        split
        · have hb : |f p * f q| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ (hf p) (abs_nonneg _) (hf q)
          linarith [(abs_le.mp hb).1]
        · exact le_rfl
    rw [compress G t ht f] at hmono
    rw [hc, Nat.cast_mul, mul_pow] at he
    apply le_of_mul_le_mul_right _ (pow_pos ht 2)
    unfold g
    linarith only [he,hmono]

lemma sign_cut (G : SimpleGraph V) (g : V → ℝ) (hg : ∀ v, |g v| = 1) :
    ∃ S : Finset (Sym2 V),
      4 * (S.card : ℝ) = (∑ u : V, ∑ v : V, if G.Adj u v then 1 + g u * g v else 0) ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  let H : SimpleGraph V := SimpleGraph.fromRel (fun u v => G.Adj u v ∧ g u = g v)
  have hadj (u v : V) : H.Adj u v ↔ G.Adj u v ∧ g u = g v := by
    unfold H; rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => h.2.elim id (fun e => ⟨e.1.symm,e.2.symm⟩),
      fun h => ⟨h.1.ne,Or.inl h⟩⟩
  have signs (u : V) : g u = 1 ∨ g u = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hg u)
  refine ⟨H.edgeFinset, ?_, ?_⟩
  · have row (u : V) :
        (∑ v : V, if G.Adj u v then 1 + g u * g v else 0) = 2 * (H.degree u : ℝ) := by
      calc
        _ = ∑ v : V, if H.Adj u v then (2 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [hadj]
          rcases signs u with hu | hu <;> rcases signs v with hv | hv <;>
            by_cases h : G.Adj u v <;> norm_num [hu,hv,h]
        _ = _ := by
          rw [← Finset.sum_filter]
          have he : (univ.filter fun v => H.Adj u v) = H.neighborFinset u := by ext; simp
          rw [he, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, mul_comm]
    simp_rw [row]
    rw [← Finset.mul_sum, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges]
    push_cast
    ring
  · let color : (G.deleteEdges (H.edgeFinset : Set (Sym2 V))).Coloring Bool :=
      Coloring.mk (fun v => decide (g v = 1)) (by
        intro u v huv
        obtain ⟨ha,hn⟩ := deleteEdges_adj.mp huv
        have hne : g u ≠ g v := by
          intro he
          apply hn
          exact H.mem_edgeFinset.mpr ((hadj u v).mpr ⟨ha,he⟩)
        rcases signs u with hu|hu <;> rcases signs v with hv|hv <;>
          simp [hu,hv] at hne ⊢ <;> norm_num)
    intro v c _
    exact (color.even_length_iff_congr c).mpr Iff.rfl

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H2 := by
  intro h₁ h₂ V inst G hG hn
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  obtain ⟨f,hf,he⟩ := approx h₁ h₂ G hG hn ((Fintype.card V : ℝ)^2)⁻¹ (by positivity)
  obtain ⟨g,_,hg,hgf⟩ := round_set G f hf univ
  obtain ⟨S,hS,hcycle⟩ := sign_cut G g (fun v => hg v (mem_univ _))
  rw [add_mul, inv_mul_cancel₀ (by positivity)] at he
  have hbound : 100 * S.card ≤ 4 * Fintype.card V ^ 2 + 1 := by
    have hh : 100 * (S.card : ℝ) ≤ 4 * (Fintype.card V : ℝ)^2 + 1 := by
      linarith only [he,hgf,hS]
    exact_mod_cast hh
  refine ⟨S, ?_, hcycle⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 25)]
  exact_mod_cast (show S.card * 25 ≤ Fintype.card V ^ 2 by omega)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
