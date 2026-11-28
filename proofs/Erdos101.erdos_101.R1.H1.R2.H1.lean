import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace OMA.Helpers

lemma e101r_disj (U W : Finset ℝ²) (c : ℝ² → Fin 4) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (U.filter (fun x => c x = i)) (W.filter (fun x => c x = j)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter] at hx hy
  exact hij (hx.2.symm.trans hy.2)

lemma e101r_line_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun x => x ∈ L)).card = 4 := by
  classical
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

def e101r_good (S T : Finset ℝ²) (c : ℝ² → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ((T.filter (fun p => c p = 0)).filter (fun p => p ∈ L)).card = 1 ∧
    ((S.filter (fun p => c p = 1)).filter (fun p => p ∈ L)).card = 1 ∧
    ((S.filter (fun p => c p = 2)).filter (fun p => p ∈ L)).card = 1 ∧
    ((S.filter (fun p => c p = 3)).filter (fun p => p ∈ L)).card = 1

lemma e101r_exists_g {S T : Finset ℝ²} (hTS : T ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (hL : (S.filter (fun x => x ∈ L)).card = 4) (hp : ∃ p ∈ T, p ∈ L) :
    ∃ g : ℝ² → Fin 4, ∀ c : ℝ² → Fin 4, (∀ x ∈ S, x ∈ L → c x = g x) →
      e101r_good S T c L := by
  classical
  obtain ⟨p, hpT, hpL⟩ := hp
  set F := S.filter (fun x => x ∈ L) with hF
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hTS hpT, hpL⟩
  let e0 : F ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hL)
  let e : F ≃ Fin 4 := e0.trans (Equiv.swap (e0 ⟨p, hpF⟩) 0)
  have he0 : e ⟨p, hpF⟩ = 0 := by
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_left]
  refine ⟨fun x => if h : x ∈ F then e ⟨x, h⟩ else 0, ?_⟩
  intro c hc
  have key : ∀ (i : Fin 4) (x : ℝ²), (x ∈ S ∧ c x = i ∧ x ∈ L) ↔ x = (e.symm i).1 := by
    intro i x
    constructor
    · rintro ⟨hxS, hcx, hxL⟩
      have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hxS, hxL⟩
      have h1 : c x = e ⟨x, hxF⟩ := by rw [hc x hxS hxL]; simp [hxF]
      have h2 : e ⟨x, hxF⟩ = i := h1 ▸ hcx
      rw [← h2, Equiv.symm_apply_apply]
    · rintro rfl
      have hm := (e.symm i).2
      have hm' := Finset.mem_filter.mp hm
      refine ⟨hm'.1, ?_, hm'.2⟩
      rw [hc _ hm'.1 hm'.2]
      simp [hm]
  have hp0 : (e.symm 0).1 = p := by rw [← he0, Equiv.symm_apply_apply]
  have card1 : ∀ i : Fin 4,
      ((S.filter (fun x => c x = i)).filter (fun x => x ∈ L)).card = 1 := by
    intro i
    rw [Finset.card_eq_one]
    refine ⟨(e.symm i).1, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    rw [← key i x]
    tauto
  refine ⟨?_, card1 1, card1 2, card1 3⟩
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hxT, hc0⟩, hxL⟩
    rw [← hp0]
    exact (key 0 x).mp ⟨hTS hxT, hc0, hxL⟩
  · intro hx
    rw [hx]
    have h3 := (key 0 p).mpr hp0.symm
    exact ⟨⟨hpT, h3.2.1⟩, hpL⟩

lemma e101r_count (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (g : ℝ² → Fin 4)
    (hL : (S.filter (fun x => x ∈ L)).card = 4) :
    (Finset.univ.filter (fun c : S → Fin 4 => ∀ x : S, x.1 ∈ L → c x = g x.1)).card * 256
      = 4 ^ S.card := by
  classical
  rw [Finset.card_filter]
  have hterm : ∀ c : S → Fin 4, (if (∀ x : S, x.1 ∈ L → c x = g x.1) then 1 else 0) =
      ∏ x : S, (if x.1 ∈ L then (if c x = g x.1 then 1 else 0) else 1) := by
    intro c
    by_cases h : ∀ x : S, x.1 ∈ L → c x = g x.1
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro x _
      by_cases hx : x.1 ∈ L
      · simp [hx, h x hx]
      · simp [hx]
    · rw [if_neg h]
      push Not at h
      obtain ⟨x, hxL, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hxL, hne])
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  rw [← Fintype.prod_sum (fun (x : S) (j : Fin 4) =>
    (if x.1 ∈ L then (if j = g x.1 then 1 else 0) else 1 : ℕ))]
  have hinner : ∀ x : S, (∑ j : Fin 4, (if x.1 ∈ L then (if j = g x.1 then 1 else 0) else 1 : ℕ))
      = if x.1 ∈ L then 1 else 4 := by
    intro x
    by_cases hx : x.1 ∈ L
    · simp [hx]
    · simp [hx]
  rw [Finset.prod_congr rfl (fun x _ => hinner x)]
  rw [Finset.prod_coe_sort S (fun x => if x ∈ L then 1 else 4)]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ L)
  rw [hL] at hsplit
  rw [← hsplit, pow_add]
  norm_num
  ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H1 := by
  intro δ hδ
  refine ⟨δ / 256, by positivity, 0, ?_⟩
  intro S T _ hTS _ A hA hAL
  classical
  have hg0 : ∀ L : AffineSubspace ℝ ℝ², ∃ g : ℝ² → Fin 4, L ∉ A ∨
      ∀ c : ℝ² → Fin 4, (∀ x ∈ S, x ∈ L → c x = g x) → e101r_good S T c L := by
    intro L
    by_cases hL : L ∈ A
    · obtain ⟨g, hg⟩ := e101r_exists_g hTS (e101r_line_card (hAL L hL).1) (hAL L hL).2
      exact ⟨g, Or.inr hg⟩
    · exact ⟨fun _ => 0, Or.inl hL⟩
  choose g hg1 using hg0
  have hg : ∀ L ∈ A, ∀ c : ℝ² → Fin 4, (∀ x ∈ S, x ∈ L → c x = g L x) →
      e101r_good S T c L := fun L hL => (hg1 L).resolve_left (not_not.mpr hL)
  let ext : (S → Fin 4) → ℝ² → Fin 4 := fun c x => if h : x ∈ S then c ⟨x, h⟩ else 0
  let Bc : (S → Fin 4) → Finset (AffineSubspace ℝ ℝ²) :=
    fun c => A.filter (fun L => e101r_good S T (ext c) L)
  have hsum : ∑ _c : S → Fin 4, A.card ≤ ∑ c : S → Fin 4, 256 * (Bc c).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    have hswap : ∑ c : S → Fin 4, (Bc c).card = ∑ L ∈ A,
        (Finset.univ.filter (fun c : S → Fin 4 => e101r_good S T (ext c) L)).card := by
      simp only [Bc, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc 4 ^ S.card * A.card = ∑ _L ∈ A, 4 ^ S.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ A, 256 *
          (Finset.univ.filter (fun c : S → Fin 4 => e101r_good S T (ext c) L)).card := by
          apply Finset.sum_le_sum
          intro L hL
          rw [← e101r_count S L (g L) (e101r_line_card (hAL L hL).1), mul_comm]
          apply Nat.mul_le_mul_left
          apply Finset.card_le_card
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          apply hg L hL (ext c)
          intro x hx hxL
          simp only [ext, dif_pos hx]
          exact hc ⟨x, hx⟩ hxL
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨T.filter (fun x => ext c x = 0), S.filter (fun x => ext c x = 1),
    S.filter (fun x => ext c x = 2), S.filter (fun x => ext c x = 3),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, e101r_disj _ _ _ _ _ (by decide), e101r_disj _ _ _ _ _ (by decide),
    e101r_disj _ _ _ _ _ (by decide), e101r_disj _ _ _ _ _ (by decide),
    e101r_disj _ _ _ _ _ (by decide), e101r_disj _ _ _ _ _ (by decide),
    Bc c, Finset.filter_subset _ _, ?_, ?_⟩
  · have hc' : (A.card : ℝ) ≤ 256 * ((Bc c).card : ℝ) := by exact_mod_cast hc
    have h1 : δ / 256 * (S.card : ℝ) ^ 2 = (δ * (S.card : ℝ) ^ 2) / 256 := by ring
    rw [h1]
    linarith
  · intro L hL
    exact (Finset.mem_filter.mp hL).2
-- Re-run after the statement or reduction merged upstream.
