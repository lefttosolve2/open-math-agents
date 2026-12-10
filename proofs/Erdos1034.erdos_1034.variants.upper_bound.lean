import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Filter Finset SimpleGraph

namespace N0

abbrev V (a c : ℕ) := Fin a ⊕ Fin 7 × Fin c

def G (a c : ℕ) : SimpleGraph (V a c) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inr u, .inr v => u.1 = v.1 ∧ u.2 ≠ v.2
    | _, _ => True
  symm := ⟨by rintro (u | u) (v | v) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (u | u) <;> simp⟩

instance (a c : ℕ) : DecidableRel (G a c).Adj := by
  rintro (u | u) (v | v) <;> dsimp [G] <;> infer_instance

lemma L1 (a c : ℕ) (x : Fin a) : (G a c).degree (Sum.inl x) = 7 * c := by
  have : (G a c).neighborFinset (Sum.inl x) = univ.map .inr := by
    ext (y | y) <;> rw [mem_neighborFinset] <;> simp [G]
  simp [degree, this]

lemma L2 (a c : ℕ) (p : Fin 7 × Fin c) : (G a c).degree (Sum.inr p) = a + (c - 1) := by
  have : (G a c).neighborFinset (Sum.inr p) =
      univ.disjSum ((univ.erase p.2).map (Function.Embedding.sectR p.1 (Fin c))) := by
    ext (y | ⟨j, y⟩) <;> rw [mem_neighborFinset] <;> simp [G] <;> aesop
  simp [degree, this]

lemma L4 (n b : ℕ) (h1 : 72 * b ≤ n) (h2 : n < 72 * b + 72) (hb : 1000 ≤ b) :
    (n : ℝ) ^ 2 / 4 < #(G (n - 49 * b) (7 * b)).edgeFinset := by
  have h : _ = 2 * #(G (n - 49 * b) (7 * b)).edgeFinset := sum_degrees_eq_twice_card_edges _
  simp only [V, Fintype.sum_sum_type, L1, L2, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_prod, smul_eq_mul] at h
  have hr := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast [Nat.cast_sub (by omega : 49 * b ≤ n), Nat.cast_sub (by omega : 1 ≤ 7 * b)] at hr
  have h1R : (72 : ℝ) * b ≤ n := by exact_mod_cast h1
  have h2R : (n : ℝ) < 72 * b + 72 := by exact_mod_cast h2
  have hbR : (1000 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1R) (by linarith : (0 : ℝ) ≤ 124 * b - n),
    mul_nonneg (by linarith : (0 : ℝ) ≤ b) (sub_nonneg.2 hbR)]

lemma L5 {a c : ℕ} {T Y : Finset (V a c)} (hT : (G a c).IsNClique 3 T)
    (hY : Erdos1034.JoinedToTwo (G a c) T Y) : Y.card ≤ a + c := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by rw [hT.card_eq]; decide)
  have h4 := hT.isClique hu hv huv
  obtain ⟨p, hp⟩ : ∃ p, Sum.inr p ∈ T := by
    rcases u with u | u <;> rcases v with v | v <;>
      first | exact ⟨u, hu⟩ | exact ⟨v, hv⟩ | exact False.elim h4
  have hb (q) (hq : Sum.inr q ∈ T) : q.1 = p.1 := by
    rcases eq_or_ne q p with rfl | e
    · rfl
    · exact (hT.isClique hq hp (Sum.inr_injective.ne e)).1
  have hS : Y ⊆ univ.disjSum (univ.map (Function.Embedding.sectR p.1 (Fin c))) := by
    rintro (y | ⟨j, y⟩) hy
    · simp
    · suffices j = p.1 by simp [this]
      obtain ⟨x, hx, z, hz, hxz, h1, h2⟩ := hY _ hy
      rcases x with x | x
      · rcases z with z | z
        · exact False.elim (hT.isClique hx hz hxz)
        · exact h2.1.trans (hb z hz)
      · exact h1.1.trans (hb x hx)
  exact (card_le_card hS).trans (by simp)

end N0

open N0 in
theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.upper_bound := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 72000] with n hn
  obtain ⟨b, h1, h2⟩ : ∃ b, 72 * b ≤ n ∧ n < 72 * b + 72 := ⟨n / 72, by omega, by omega⟩
  have hc : Fintype.card (V (n - 49 * b) (7 * b)) = n := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨(G _ _).comap e.symm, ?_, fun T hT Y hY => ?_⟩
  · rw [Set.ncard_eq_toFinset_card']
    exact (L4 n b h1 h2 (by omega)).trans_eq
      (congrArg Nat.cast (Iso.comap e.symm (G (n - 49 * b) (7 * b))).card_edgeFinset_eq.symm)
  · have ht : (G _ _).IsNClique 3 (T.map e.symm.toEmbedding) := by
      refine ⟨?_, (card_map _).trans hT.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      exact hT.isClique hu hv (fun huv => hxy (congrArg e.symm huv))
    have hy : Erdos1034.JoinedToTwo (G _ _) (T.map e.symm.toEmbedding)
        (Y.map e.symm.toEmbedding) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY v hv
      exact ⟨e.symm u, mem_map.2 ⟨u, hu, rfl⟩, e.symm w, mem_map.2 ⟨w, hw, rfl⟩,
        fun h => huw (e.symm.injective h), hvu, hvw⟩
    have h3 := (card_map _).symm.trans_le (L5 ht hy)
    have h4 : (Y.card : ℝ) + 42 * b ≤ n := by exact_mod_cast (by omega : Y.card + 42 * b ≤ n)
    have h5 : Real.sqrt (5 / 2) ≤ 1.582 := by rw [Real.sqrt_le_iff]; norm_num
    have h6 : (n : ℝ) < 72 * b + 72 := by exact_mod_cast h2
    have h7 : (72000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt (5 / 2) + ε - 0.418)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
