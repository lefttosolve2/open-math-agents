import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R2.H1.R2
-- Credit: @joffewilliam
-- Keep each triple with probability 1/q, by averaging over all q-colourings. The size concentrates,
-- and only pairs of configurations sharing a triple contribute to the second moment of the counts.

open Finset
open scoped Classical

namespace OMA.ScoutSampling

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]

/-- The colourings that give colour 0 to everything in S number a 1 / q ^ |S| share. -/
lemma share (S : Finset X) :
    ∑ col : X → Fin q, (if ∀ x ∈ S, col x = 0 then (1 : ℝ) else 0)
      = (Fintype.card (X → Fin q) : ℝ) / (q : ℝ) ^ S.card := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne q
  have key : ((Finset.univ : Finset (X → Fin q)).filter (fun col => ∀ x ∈ S, col x = 0)).card
      * q ^ S.card = Fintype.card (X → Fin q) := by
    have hset : (Finset.univ : Finset (X → Fin q)).filter (fun col => ∀ x ∈ S, col x = 0)
        = Fintype.piFinset (fun x => if x ∈ S then ({0} : Finset (Fin q)) else Finset.univ) := by
      ext col
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, h⟩ x
        by_cases hx : x ∈ S
        · rw [if_pos hx]
          exact Finset.mem_singleton.2 (h x hx)
        · rw [if_neg hx]
          exact Finset.mem_univ _
      · intro h
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        have t := h x
        rw [if_pos hx] at t
        exact Finset.mem_singleton.1 t
    have hprod : ∀ x : X,
        (if x ∈ S then ({0} : Finset (Fin q)) else Finset.univ).card
          * (if x ∈ S then q else 1) = q := by
      intro x
      by_cases hx : x ∈ S
      · rw [if_pos hx, if_pos hx, Finset.card_singleton, Nat.one_mul]
      · rw [if_neg hx, if_neg hx, Finset.card_univ, Fintype.card_fin, Nat.mul_one]
    have hS : ∏ x : X, (if x ∈ S then q else 1) = q ^ S.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hset, Fintype.card_piFinset, ← hS, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun x _ => hprod x), Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [eq_div_iff (pow_ne_zero _ hq), Finset.sum_boole]
  exact_mod_cast key

/-- One term of the second moment. -/
lemma term (S T : Finset X) :
    ∑ col : X → Fin q, ((q : ℝ) ^ S.card * (if ∀ x ∈ S, col x = 0 then (1 : ℝ) else 0) - 1)
        * ((q : ℝ) ^ T.card * (if ∀ x ∈ T, col x = 0 then (1 : ℝ) else 0) - 1)
      = (Fintype.card (X → Fin q) : ℝ)
        * ((q : ℝ) ^ S.card * (q : ℝ) ^ T.card / (q : ℝ) ^ (S ∪ T).card - 1) := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne q
  have e : ∀ col : X → Fin q,
      ((q : ℝ) ^ S.card * (if ∀ x ∈ S, col x = 0 then (1 : ℝ) else 0) - 1)
        * ((q : ℝ) ^ T.card * (if ∀ x ∈ T, col x = 0 then (1 : ℝ) else 0) - 1)
      = (q : ℝ) ^ S.card * (q : ℝ) ^ T.card
          * (if ∀ x ∈ S ∪ T, col x = 0 then (1 : ℝ) else 0)
        - (q : ℝ) ^ S.card * (if ∀ x ∈ S, col x = 0 then (1 : ℝ) else 0)
        - (q : ℝ) ^ T.card * (if ∀ x ∈ T, col x = 0 then (1 : ℝ) else 0) + 1 := by
    intro col
    have u : (if ∀ x ∈ S ∪ T, col x = 0 then (1 : ℝ) else 0)
        = (if ∀ x ∈ S, col x = 0 then (1 : ℝ) else 0)
          * (if ∀ x ∈ T, col x = 0 then (1 : ℝ) else 0) := by
      have iff : (∀ x ∈ S ∪ T, col x = 0) ↔ (∀ x ∈ S, col x = 0) ∧ (∀ x ∈ T, col x = 0) := by
        simp only [Finset.mem_union, or_imp, forall_and]
      by_cases a : ∀ x ∈ S, col x = 0
      · by_cases b : ∀ x ∈ T, col x = 0
        · rw [if_pos (iff.2 ⟨a, b⟩), if_pos a, if_pos b, mul_one]
        · rw [if_neg (fun h => b (iff.1 h).2), if_neg b, mul_zero]
      · rw [if_neg (fun h => a (iff.1 h).1), if_neg a, zero_mul]
    rw [u]
    ring
  rw [Finset.sum_congr rfl (fun col _ => e col), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, share, share,
    share, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hS := pow_ne_zero S.card hq
  have hT := pow_ne_zero T.card hq
  have hU := pow_ne_zero (S ∪ T).card hq
  field_simp
  ring

/-- Second moment of a family of indicator events: only overlapping pairs contribute. -/
lemma moment {I : Type} (P : Finset I) (F : I → Finset X) :
    ∑ col : X → Fin q,
        (∑ p ∈ P, ((q : ℝ) ^ (F p).card * (if ∀ x ∈ F p, col x = 0 then (1 : ℝ) else 0) - 1)) ^ 2
      ≤ ∑ p ∈ P, ∑ r ∈ P, (if (F p ∩ F r).Nonempty then
          (Fintype.card (X → Fin q) : ℝ) * ((q : ℝ) ^ (F p).card * (q : ℝ) ^ (F r).card)
        else 0) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne q
  have sq : ∀ col : X → Fin q,
      (∑ p ∈ P, ((q : ℝ) ^ (F p).card * (if ∀ x ∈ F p, col x = 0 then (1 : ℝ) else 0) - 1)) ^ 2
      = ∑ p ∈ P, ∑ r ∈ P,
        ((q : ℝ) ^ (F p).card * (if ∀ x ∈ F p, col x = 0 then (1 : ℝ) else 0) - 1)
          * ((q : ℝ) ^ (F r).card * (if ∀ x ∈ F r, col x = 0 then (1 : ℝ) else 0) - 1) := by
    intro col
    rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun col _ => sq col), Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [term]
  split
  · rename_i h
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (F p ∪ F r).card := one_le_pow₀ hq1
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (F p).card * (q : ℝ) ^ (F r).card :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    have h3 := div_le_self h2 h1
    linarith
  · rename_i h
    have d : Disjoint (F p) (F r) :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h)
    rw [Finset.card_union_of_disjoint d, pow_add,
      div_self (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq)), sub_self, mul_zero]

end OMA.ScoutSampling

open OMA.ScoutSampling SimpleGraph.TripartiteFromTriangles in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2.H2 := by
  intro ρ hρ q hq
  haveI : NeZero q := ⟨by omega⟩
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (36 * (q : ℝ) ^ 6 / ρ)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * (q : ℝ) ^ 2 / ρ + 1)
  refine ⟨K, N, ?_⟩
  intro A _ _ hNA W hW hρW g hg seen hseen cnt hcnt
  have hn : 16 * (q : ℝ) ^ 2 / ρ + 1 < (Fintype.card A : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hNA)
  have hn1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by
    have : 0 ≤ 16 * (q : ℝ) ^ 2 / ρ :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hρ.le
    linarith
  have hWbig : 16 * (q : ℝ) ^ 2 < (W.card : ℝ) := by
    have h1 : 16 * (q : ℝ) ^ 2 / ρ < (Fintype.card A : ℝ) := by linarith
    have h2 : 16 * (q : ℝ) ^ 2 < (Fintype.card A : ℝ) * ρ := (div_lt_iff₀ hρ).1 h1
    have h3 : (Fintype.card A : ℝ) * ρ ≤ ρ * (Fintype.card A : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hρ.le (le_trans zero_le_one hn1))
      nlinarith [h]
    linarith
  have hW0 : (0 : ℝ) < (W.card : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (sq_nonneg _)) hWbig
  -- The triples of W sharing two coordinates with p.
  obtain ⟨Wp, hWp⟩ : ∃ Wp : A × A × A → Finset (A × A × A), Wp = fun p => W.filter (fun w =>
      (w.1 = p.1 ∧ w.2.1 = p.2.1) ∨ (w.1 = p.1 ∧ w.2.2 = p.2.2)
        ∨ (w.2.1 = p.2.1 ∧ w.2.2 = p.2.2)) := ⟨_, rfl⟩
  have witness : ∀ p, seen W p → ∃ z y x, (p.1, p.2.1, z) ∈ W ∧ (p.1, y, p.2.2) ∈ W
      ∧ (x, p.2.1, p.2.2) ∈ W ∧ Wp p = {(p.1, p.2.1, z), (p.1, y, p.2.2), (x, p.2.1, p.2.2)} := by
    intro p hp
    obtain ⟨⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩ := (hseen W p).1 hp
    refine ⟨z, y, x, hz, hy, hx, ?_⟩
    rw [hWp]
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, h | h | h⟩
      · obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨e1, e2⟩ := h
        simp only at e1 e2
        subst e1 e2
        have e : w3 = z := hW.inj₂ hw hz
        exact Or.inl (by rw [e])
      · obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨e1, e2⟩ := h
        simp only at e1 e2
        subst e1 e2
        have e : w2 = y := hW.inj₁ hw hy
        exact Or.inr (Or.inl (by rw [e]))
      · obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨e1, e2⟩ := h
        simp only at e1 e2
        subst e1 e2
        have e : w1 = x := hW.inj₀ hw hx
        exact Or.inr (Or.inr (by rw [e]))
    · rintro (h | h | h)
      · subst h
        exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      · subst h
        exact ⟨hy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · subst h
        exact ⟨hx, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have three : ∀ p, seen W p → g p ≠ 1 → (Wp p).card = 3 := by
    intro p hp hgp
    obtain ⟨z, y, x, hz, hy, hx, e⟩ := witness p hp
    have notW : p ∉ W := fun h => hgp (hg p h)
    rw [e]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have h3 : z = p.2.2 := congrArg (fun t => t.2.2) h
      apply notW
      rw [h3] at hz
      exact hz
    · intro h
      have h3 : p.1 = x := congrArg (fun t => t.1) h
      apply notW
      rw [← h3] at hx
      exact hx
    · intro h
      have h3 : p.1 = x := congrArg (fun t => t.1) h
      apply notW
      rw [← h3] at hx
      exact hx
  have sub : ∀ U ⊆ W, ∀ p, seen U p ↔ seen W p ∧ Wp p ⊆ U := by
    intro U hU p
    constructor
    · intro h
      obtain ⟨⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩ := (hseen U p).1 h
      have hW' : seen W p := (hseen W p).2 ⟨⟨z, hU hz⟩, ⟨y, hU hy⟩, ⟨x, hU hx⟩⟩
      refine ⟨hW', ?_⟩
      obtain ⟨z', y', x', hz', hy', hx', e⟩ := witness p hW'
      have ez : z' = z := hW.inj₂ hz' (hU hz)
      have ey : y' = y := hW.inj₁ hy' (hU hy)
      have ex : x' = x := hW.inj₀ hx' (hU hx)
      rw [e, ez, ey, ex]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]
        exact hz
      · rw [h]
        exact hy
      · rw [h]
        exact hx
    · rintro ⟨h, hs⟩
      obtain ⟨z, y, x, _, _, _, e⟩ := witness p h
      rw [e] at hs
      exact (hseen U p).2 ⟨⟨z, hs (by simp)⟩, ⟨y, hs (by simp)⟩, ⟨x, hs (by simp)⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : Finset ℝˣ, D = (Finset.univ.image g).erase 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝˣ → Finset (A × A × A),
      P = fun v => Finset.univ.filter (fun p => seen W p ∧ g p = v) := ⟨_, rfl⟩
  have memP : ∀ v p, p ∈ P v ↔ seen W p ∧ g p = v := by
    intro v p
    rw [hP]
    simp
  have hcW : ∀ v, cnt W v = (P v).card := by
    intro v
    rw [hcnt, hP]
  obtain ⟨Uc, hUc⟩ : ∃ Uc : (A × A × A → Fin q) → Finset (A × A × A),
      Uc = fun col => W.filter (fun w => col w = 0) := ⟨_, rfl⟩
  have hUsub : ∀ col, Uc col ⊆ W := by
    intro col
    rw [hUc]
    exact Finset.filter_subset _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card (A × A × A → Fin q) : ℝ) := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    have : 0 < Fintype.card (A × A × A → Fin q) := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
    exact_mod_cast this
  -- The difference of counts as a sum over the configurations.
  have diff : ∀ col, ∀ v ∈ D, (q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)
      = ∑ p ∈ P v, ((q : ℝ) ^ (Wp p).card
          * (if ∀ x ∈ Wp p, col x = 0 then (1 : ℝ) else 0) - 1) := by
    intro col v hv
    have hv1 : v ≠ 1 := by
      rw [hD] at hv
      exact (Finset.mem_erase.1 hv).1
    have hc : cnt (Uc col) v = ((P v).filter (fun p => ∀ x ∈ Wp p, col x = 0)).card := by
      rw [hcnt]
      refine congrArg Finset.card ?_
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memP]
      rw [sub (Uc col) (hUsub col) p]
      have iff : seen W p → (Wp p ⊆ Uc col ↔ ∀ x ∈ Wp p, col x = 0) := by
        intro _
        constructor
        · intro h x hx
          have t := h hx
          rw [hUc] at t
          exact (Finset.mem_filter.1 t).2
        · intro h x hx
          rw [hUc]
          have hxW : x ∈ W := by
            rw [hWp] at hx
            exact (Finset.mem_filter.1 hx).1
          exact Finset.mem_filter.2 ⟨hxW, h x hx⟩
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨⟨a, c⟩, (iff a).1 b⟩
      · rintro ⟨⟨a, c⟩, b⟩
        exact ⟨⟨a, (iff a).2 b⟩, c⟩
    have h3 : ∀ p ∈ P v, ((q : ℝ) ^ (Wp p).card
          * (if ∀ x ∈ Wp p, col x = 0 then (1 : ℝ) else 0) - 1)
        = (q : ℝ) ^ 3 * (if ∀ x ∈ Wp p, col x = 0 then (1 : ℝ) else 0) - 1 := by
      intro p hp
      obtain ⟨a, b⟩ := (memP v p).1 hp
      rw [three p a (by rw [b]; exact hv1)]
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      hc, hcW, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Total second moment of the counts.
  have deg : ∀ w : A × A × A, ((Finset.univ : Finset (A × A × A)).filter
      (fun p => w ∈ Wp p)).card ≤ 3 * Fintype.card A := by
    intro w
    have hs : (Finset.univ : Finset (A × A × A)).filter (fun p => w ∈ Wp p)
        ⊆ (Finset.univ.image (fun z : A => (w.1, w.2.1, z)))
          ∪ (Finset.univ.image (fun y : A => (w.1, y, w.2.2)))
          ∪ (Finset.univ.image (fun x : A => (x, w.2.1, w.2.2))) := by
      intro p hp
      have h := (Finset.mem_filter.1 hp).2
      rw [hWp] at h
      obtain ⟨_, h⟩ := Finset.mem_filter.1 h
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (Or.inl ⟨p.2.2, by rw [a, b]⟩)
      · exact Or.inl (Or.inr ⟨p.2.1, by rw [a, b]⟩)
      · exact Or.inr ⟨p.1, by rw [a, b]⟩
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le (Finset.univ.image (fun z : A => (w.1, w.2.1, z)))
      (Finset.univ.image (fun y : A => (w.1, y, w.2.2)))
    have i1 := Finset.card_image_le (s := (Finset.univ : Finset A))
      (f := fun z : A => (w.1, w.2.1, z))
    have i2 := Finset.card_image_le (s := (Finset.univ : Finset A))
      (f := fun y : A => (w.1, y, w.2.2))
    have i3 := Finset.card_image_le (s := (Finset.univ : Finset A))
      (f := fun x : A => (x, w.2.1, w.2.2))
    rw [Finset.card_univ] at i1 i2 i3
    omega
  have total : ∑ col : A × A × A → Fin q, ∑ v ∈ D,
        ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2
      ≤ M * (q : ℝ) ^ 6 * (9 * (Fintype.card A : ℝ) ^ 2 * (W.card : ℝ)) := by
    have per : ∀ v ∈ D, ∑ col : A × A × A → Fin q,
          ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2
        ≤ M * (q : ℝ) ^ 6 * ∑ p ∈ P v, ∑ r ∈ P v,
          (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0) := by
      intro v hv
      have rew := Finset.sum_congr (s₁ := (Finset.univ : Finset (A × A × A → Fin q))) rfl
        (fun col _ => congrArg (fun z : ℝ => z ^ 2) (diff col v hv))
      rw [rew]
      refine (moment (q := q) (P v) Wp).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hv1 : v ≠ 1 := by
        rw [hD] at hv
        exact (Finset.mem_erase.1 hv).1
      have t : ∀ s ∈ P v, (Wp s).card = 3 := by
        intro s hs
        obtain ⟨a, b⟩ := (memP v s).1 hs
        exact three s a (by rw [b]; exact hv1)
      rw [t p hp, t r hr, ← hM]
      split
      · ring
      · ring
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum per).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMpos.le (pow_nonneg hq0.le 6))
    -- Overlapping pairs, grouped by a common triple.
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset (A × A × A),
        Z = Finset.univ.filter (fun p => seen W p ∧ g p ∈ D) := ⟨_, rfl⟩
    have step1 : ∑ v ∈ D, ∑ p ∈ P v, ∑ r ∈ P v,
          (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0)
        ≤ ∑ p ∈ Z, ∑ r : A × A × A, (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0) := by
      have fib : ∀ v ∈ D, Z.filter (fun p => g p = v) = P v := by
        intro v hv
        ext p
        rw [memP, hZ]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, _⟩, c⟩
          exact ⟨a, c⟩
        · rintro ⟨a, c⟩
          exact ⟨⟨a, by rw [c]; exact hv⟩, c⟩
      have maps : ∀ p ∈ Z, g p ∈ D := by
        intro p hp
        rw [hZ] at hp
        exact (Finset.mem_filter.1 hp).2.2
      rw [← Finset.sum_fiberwise_of_maps_to maps
        (fun p => ∑ r : A × A × A, (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0))]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [fib v hv]
      refine Finset.sum_le_sum fun p _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => ?_
      split <;> norm_num
    have step2 : ∑ p ∈ Z, ∑ r : A × A × A, (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0)
        ≤ ∑ w ∈ W, ∑ p : A × A × A, ∑ r : A × A × A,
          (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0) := by
      have nn : ∀ w p r : A × A × A,
          (0 : ℝ) ≤ (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0) := by
        intro w p r
        refine mul_nonneg ?_ ?_ <;> split <;> norm_num
      have pt : ∀ p r : A × A × A, (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0)
          ≤ ∑ w ∈ W, (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0) := by
        intro p r
        split
        · rename_i h
          obtain ⟨w, hw⟩ := h
          obtain ⟨a, b⟩ := Finset.mem_inter.1 hw
          have hwW : w ∈ W := by
            rw [hWp] at a
            exact (Finset.mem_filter.1 a).1
          have s := Finset.single_le_sum (f := fun w => (if w ∈ Wp p then (1 : ℝ) else 0)
            * (if w ∈ Wp r then (1 : ℝ) else 0)) (fun w _ => nn w p r) hwW
          rw [if_pos a, if_pos b, mul_one] at s
          exact s
        · exact Finset.sum_nonneg fun w _ => nn w p r
      calc ∑ p ∈ Z, ∑ r : A × A × A, (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0)
          ≤ ∑ p : A × A × A, ∑ r : A × A × A,
              (if (Wp p ∩ Wp r).Nonempty then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
              Finset.sum_nonneg fun r _ => by split <;> norm_num
        _ ≤ ∑ p : A × A × A, ∑ r : A × A × A, ∑ w ∈ W,
              (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => pt p r
        _ = ∑ w ∈ W, ∑ p : A × A × A, ∑ r : A × A × A,
              (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0) := by
            rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
            exact Finset.sum_comm
    have step3 : ∀ w ∈ W, ∑ p : A × A × A, ∑ r : A × A × A,
          (if w ∈ Wp p then (1 : ℝ) else 0) * (if w ∈ Wp r then (1 : ℝ) else 0)
        ≤ 9 * (Fintype.card A : ℝ) ^ 2 := by
      intro w _
      rw [← Finset.sum_mul_sum, Finset.sum_boole]
      have h : (((Finset.univ : Finset (A × A × A)).filter (fun p => w ∈ Wp p)).card : ℝ)
          ≤ 3 * (Fintype.card A : ℝ) := by exact_mod_cast deg w
      have h' := mul_le_mul h h (Nat.cast_nonneg _) (by linarith)
      nlinarith [h']
    refine step1.trans (step2.trans ((Finset.sum_le_sum step3).trans_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  -- Concentration of the size.
  have size : ∑ col : A × A × A → Fin q, ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2
      ≤ M * (q : ℝ) ^ 2 * (W.card : ℝ) := by
    have e : ∀ col, (q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)
        = ∑ w ∈ W, ((q : ℝ) ^ ({w} : Finset (A × A × A)).card
          * (if ∀ x ∈ ({w} : Finset (A × A × A)), col x = 0 then (1 : ℝ) else 0) - 1) := by
      intro col
      have h : ∀ w ∈ W, ((q : ℝ) ^ ({w} : Finset (A × A × A)).card
            * (if ∀ x ∈ ({w} : Finset (A × A × A)), col x = 0 then (1 : ℝ) else 0) - 1)
          = (q : ℝ) * (if col w = 0 then (1 : ℝ) else 0) - 1 := by
        intro w _
        simp
      rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, nsmul_eq_mul, mul_one, hUc]
    have rew := Finset.sum_congr (s₁ := (Finset.univ : Finset (A × A × A → Fin q))) rfl
      (fun col _ => congrArg (fun z : ℝ => z ^ 2) (e col))
    rw [rew]
    refine (moment (q := q) W (fun w => {w})).trans ?_
    have h : ∀ p ∈ W, ∑ r ∈ W, (if (({p} : Finset (A × A × A)) ∩ {r}).Nonempty then
          (Fintype.card (A × A × A → Fin q) : ℝ)
            * ((q : ℝ) ^ ({p} : Finset (A × A × A)).card
              * (q : ℝ) ^ ({r} : Finset (A × A × A)).card) else 0)
        = M * (q : ℝ) ^ 2 := by
      intro p hp
      rw [Finset.sum_eq_single p]
      · rw [if_pos (by simp), ← hM]
        simp [pow_two]
      · intro r _ hr
        rw [if_neg]
        rw [Finset.not_nonempty_iff_eq_empty]
        exact Finset.singleton_inter_of_notMem (by
          rw [Finset.mem_singleton]
          exact Ne.symm hr)
      · intro h
        exact absurd hp h
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  -- A colouring good on both counts exists.
  have exists_good : ∃ col : A × A × A → Fin q,
      4 * ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2 < (W.card : ℝ) ^ 2
        ∧ ∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2
          ≤ (K : ℝ) * (W.card : ℝ) ^ 2 := by
    by_contra hcon
    have hK0 : (0 : ℝ) < (K : ℝ) :=
      lt_trans (div_pos (mul_pos (by norm_num) (pow_pos hq0 6)) hρ) hK
    have hW2 : (0 : ℝ) < (W.card : ℝ) ^ 2 := pow_pos hW0 2
    have each : ∀ col : A × A × A → Fin q, (1 : ℝ)
        ≤ 4 * ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2 / (W.card : ℝ) ^ 2
          + (∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2)
            / ((K : ℝ) * (W.card : ℝ) ^ 2) := by
      intro col
      have a : (0 : ℝ) ≤ 4 * ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2
          / (W.card : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hW2.le
      have b : (0 : ℝ) ≤ (∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2)
          / ((K : ℝ) * (W.card : ℝ) ^ 2) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hK0 hW2).le
      by_cases h : 4 * ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2 < (W.card : ℝ) ^ 2
      · have h2 : ¬ ∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2
            ≤ (K : ℝ) * (W.card : ℝ) ^ 2 := fun h2 => hcon ⟨col, h, h2⟩
        have c := (one_le_div (mul_pos hK0 hW2)).2 (not_le.1 h2).le
        linarith
      · have c := (one_le_div hW2).2 (not_lt.1 h)
        linarith
    have s := Finset.sum_le_sum (s := (Finset.univ : Finset (A × A × A → Fin q)))
      (fun col _ => each col)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hM,
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at s
    have first : 4 * (∑ col : A × A × A → Fin q,
          ((q : ℝ) * ((Uc col).card : ℝ) - (W.card : ℝ)) ^ 2) / (W.card : ℝ) ^ 2
        ≤ M / 4 * 1 := by
      rw [div_le_iff₀ hW2]
      have h1 := mul_le_mul_of_nonneg_left size (by norm_num : (0 : ℝ) ≤ 4)
      have h2 : 16 * (q : ℝ) ^ 2 * (M * (W.card : ℝ)) ≤ (W.card : ℝ) * (M * (W.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hWbig.le (mul_nonneg hMpos.le hW0.le)
      nlinarith [h1, h2]
    have second : (∑ col : A × A × A → Fin q, ∑ v ∈ D,
          ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2)
          / ((K : ℝ) * (W.card : ℝ) ^ 2) ≤ M / 4 := by
      rw [div_le_iff₀ (mul_pos hK0 hW2)]
      have hKρ : 36 * (q : ℝ) ^ 6 ≤ (K : ℝ) * ρ := ((div_lt_iff₀ hρ).1 hK).le
      have a : 36 * (q : ℝ) ^ 6 * (Fintype.card A : ℝ) ^ 2 ≤ (K : ℝ) * (W.card : ℝ) := by
        have b : (36 * (q : ℝ) ^ 6 * (Fintype.card A : ℝ) ^ 2) * ρ
            ≤ ((K : ℝ) * (W.card : ℝ)) * ρ := by
          calc (36 * (q : ℝ) ^ 6 * (Fintype.card A : ℝ) ^ 2) * ρ
              = 36 * (q : ℝ) ^ 6 * (ρ * (Fintype.card A : ℝ) ^ 2) := by ring
            _ ≤ 36 * (q : ℝ) ^ 6 * (W.card : ℝ) :=
                mul_le_mul_of_nonneg_left hρW (mul_nonneg (by norm_num) (pow_nonneg hq0.le 6))
            _ ≤ ((K : ℝ) * ρ) * (W.card : ℝ) := mul_le_mul_of_nonneg_right hKρ hW0.le
            _ = ((K : ℝ) * (W.card : ℝ)) * ρ := by ring
        exact le_of_mul_le_mul_right b hρ
      have c := mul_le_mul_of_nonneg_left a (mul_nonneg hMpos.le hW0.le)
      nlinarith [total, c]
    rw [mul_one] at first
    linarith
  obtain ⟨col, h1, h2⟩ := exists_good
  refine ⟨Uc col, hUsub col, ?_, ?_⟩
  · have h : (W.card : ℝ) ≤ (2 * (q : ℝ)) * ((Uc col).card : ℝ) := by
      by_contra hc
      have hc' := not_le.1 hc
      have a : (W.card : ℝ) / 2 ≤ (W.card : ℝ) - (q : ℝ) * ((Uc col).card : ℝ) := by linarith
      have b := mul_le_mul a a (by linarith) (le_trans (by linarith) a)
      nlinarith [h1, b]
    exact_mod_cast h
  · rw [← hD]
    have h : ∀ v ∈ D, (((q ^ 3 * cnt (Uc col) v - cnt W v) ^ 2 : ℕ) : ℝ)
        ≤ ((q : ℝ) ^ 3 * (cnt (Uc col) v : ℝ) - (cnt W v : ℝ)) ^ 2 := by
      intro v _
      rcases le_total (cnt W v) (q ^ 3 * cnt (Uc col) v) with c | c
      · rw [Nat.cast_pow, Nat.cast_sub c]
        push_cast
        exact le_refl _
      · rw [Nat.sub_eq_zero_of_le c]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero]
        exact sq_nonneg _
    have s := (Finset.sum_le_sum h).trans h2
    rw [← Nat.cast_sum] at s
    exact_mod_cast s
