import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R8.H2.R3.H3.R2.H1`

Four-partite extraction for 4-regular unit dot-product configurations `(P, U)` in `ℝ²`:
averaging over all `4 ^ |P|` colorings `f : P → Fin 4`, each `u ∈ U` has a 4-point fiber
`S(u) ⊆ P` and therefore at least `24 * 4 ^ (|P| - 4)` rainbow colorings (one point of each color).
Double-counting rainbow incidences yields a coloring `f` with at least
`(24 / 256) * |U| = (3 / 32) * |U|` rainbow elements `u ∈ U`, giving four pairwise disjoint
subsets `P0, P1, P2, P3 ⊆ P` and `U' ⊆ U` meeting every `Pi` in a single point.
-/

open EuclideanGeometry
open scoped BigOperators

private def good4 : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

private lemma card_good4 : good4.card = 24 := by decide

private lemma good4_mem_cases (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (ht : t ∈ good4) (i : Fin 4) :
    i = t.1 ∨ i = t.2.1 ∨ i = t.2.2.1 ∨ i = t.2.2.2 := by
  rcases t with ⟨a, b, c, d⟩
  simp only [good4, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at ht ⊢
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  have := i.isLt
  omega

private lemma fin4_ne01 : (0 : Fin 4) ≠ 1 := by decide
private lemma fin4_ne02 : (0 : Fin 4) ≠ 2 := by decide
private lemma fin4_ne03 : (0 : Fin 4) ≠ 3 := by decide
private lemma fin4_ne12 : (1 : Fin 4) ≠ 2 := by decide
private lemma fin4_ne13 : (1 : Fin 4) ≠ 3 := by decide
private lemma fin4_ne23 : (2 : Fin 4) ≠ 3 := by decide

open scoped Classical

private lemma rainbow_colorings_lower {α : Type*} [DecidableEq α]
    (P S : Finset α) (hSP : S ⊆ P) (hS4 : S.card = 4) :
    24 * 4 ^ (P.card - 4) ≤
      (Finset.univ.filter fun f : P → Fin 4 =>
        ∀ i : Fin 4, (S.filter fun p => ∃ hp : p ∈ P, f ⟨p, hp⟩ = i).card = 1).card := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hSeq⟩ := Finset.card_eq_four.mp hS4
  have haS : a ∈ S := by rw [hSeq]; simp
  have hbS : b ∈ S := by rw [hSeq]; simp
  have hcS : c ∈ S := by rw [hSeq]; simp
  have hdS : d ∈ S := by rw [hSeq]; simp
  have haP : a ∈ P := hSP haS
  have hbP : b ∈ P := hSP hbS
  have hcP : c ∈ P := hSP hcS
  have hdP : d ∈ P := hSP hdS
  let R : Finset α := P \ S
  have hRcard : R.card = P.card - 4 := by
    rw [Finset.card_sdiff_of_subset hSP, hS4]
  let φ : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (R → Fin 4) → (P → Fin 4) := fun ⟨t, g⟩ x =>
    if hxa : x.1 = a then t.1
    else if hxb : x.1 = b then t.2.1
    else if hxc : x.1 = c then t.2.2.1
    else if hxd : x.1 = d then t.2.2.2
    else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by rw [hSeq]; simp [hxa, hxb, hxc, hxd]⟩⟩
  have hφa : ∀ t g, φ (t, g) ⟨a, haP⟩ = t.1 := fun t g => by simp [φ]
  have hφb : ∀ t g, φ (t, g) ⟨b, hbP⟩ = t.2.1 := fun t g => by simp [φ, hab.symm]
  have hφc : ∀ t g, φ (t, g) ⟨c, hcP⟩ = t.2.2.1 := fun t g => by simp [φ, hac.symm, hbc.symm]
  have hφd : ∀ t g, φ (t, g) ⟨d, hdP⟩ = t.2.2.2 := fun t g => by
    simp [φ, had.symm, hbd.symm, hcd.symm]
  have hφr : ∀ t g (r : R), φ (t, g) ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩ = g r := by
    intro t g r
    have hnot : r.1 ∉ S := (Finset.mem_sdiff.mp r.2).2
    rw [hSeq] at hnot
    have hra : r.1 ≠ a := fun h => hnot (by simp [h])
    have hrb : r.1 ≠ b := fun h => hnot (by simp [h])
    have hrc : r.1 ≠ c := fun h => hnot (by simp [h])
    have hrd : r.1 ≠ d := fun h => hnot (by simp [h])
    simp only [φ, dif_neg hra, dif_neg hrb, dif_neg hrc, dif_neg hrd]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨t1, t2, t3, t4⟩, g1⟩ ⟨⟨s1, s2, s3, s4⟩, g2⟩ h
    have h1 : t1 = s1 := by
      have := congrFun h ⟨a, haP⟩
      simpa [hφa] using this
    have h2 : t2 = s2 := by
      have := congrFun h ⟨b, hbP⟩
      simpa [hφb] using this
    have h3 : t3 = s3 := by
      have := congrFun h ⟨c, hcP⟩
      simpa [hφc] using this
    have h4 : t4 = s4 := by
      have := congrFun h ⟨d, hdP⟩
      simpa [hφd] using this
    have hg : g1 = g2 := by
      funext r
      have := congrFun h ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩
      simpa [hφr] using this
    subst h1; subst h2; subst h3; subst h4; subst hg
    rfl
  have hsub : (good4 ×ˢ (Finset.univ : Finset (R → Fin 4))).image φ ⊆
      Finset.univ.filter fun f : P → Fin 4 =>
        ∀ i : Fin 4, (S.filter fun p => ∃ hp : p ∈ P, f ⟨p, hp⟩ = i).card = 1 := by
    intro f hf
    obtain ⟨⟨t, g⟩, htg, rfl⟩ := Finset.mem_image.mp hf
    have ht : t ∈ good4 := (Finset.mem_product.mp htg).1
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have hmem_iff : ∀ p ∈ S,
        (∃ hp : p ∈ P, φ (t, g) ⟨p, hp⟩ = i) ↔
          (p = a ∧ t.1 = i) ∨ (p = b ∧ t.2.1 = i) ∨
          (p = c ∧ t.2.2.1 = i) ∨ (p = d ∧ t.2.2.2 = i) := by
      intro p hp
      rw [hSeq] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [haP, hφa, hab, hac, had]
      · simp [hbP, hφb, hab.symm, hbc, hbd]
      · simp [hcP, hφc, hac.symm, hbc.symm, hcd]
      · simp [hdP, hφd, had.symm, hbd.symm, hcd.symm]
    rcases good4_mem_cases t ht i with rfl | rfl | rfl | rfl
    · have heq : S.filter (fun p => ∃ hp : p ∈ P, φ (t, g) ⟨p, hp⟩ = t.1) = {a} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hp⟩
          rcases (hmem_iff p hpS).mp hp with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · rfl
          · exact (h12 h.symm).elim
          · exact (h13 h.symm).elim
          · exact (h14 h.symm).elim
        · rintro rfl
          exact ⟨haS, haP, hφa t g⟩
      rw [heq, Finset.card_singleton]
    · have heq : S.filter (fun p => ∃ hp : p ∈ P, φ (t, g) ⟨p, hp⟩ = t.2.1) = {b} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hp⟩
          rcases (hmem_iff p hpS).mp hp with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact (h12 h).elim
          · rfl
          · exact (h23 h.symm).elim
          · exact (h24 h.symm).elim
        · rintro rfl
          exact ⟨hbS, hbP, hφb t g⟩
      rw [heq, Finset.card_singleton]
    · have heq : S.filter (fun p => ∃ hp : p ∈ P, φ (t, g) ⟨p, hp⟩ = t.2.2.1) = {c} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hp⟩
          rcases (hmem_iff p hpS).mp hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
          · exact (h13 h).elim
          · exact (h23 h).elim
          · rfl
          · exact (h34 h.symm).elim
        · rintro rfl
          exact ⟨hcS, hcP, hφc t g⟩
      rw [heq, Finset.card_singleton]
    · have heq : S.filter (fun p => ∃ hp : p ∈ P, φ (t, g) ⟨p, hp⟩ = t.2.2.2) = {d} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hp⟩
          rcases (hmem_iff p hpS).mp hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
          · exact (h14 h).elim
          · exact (h24 h).elim
          · exact (h34 h).elim
          · rfl
        · rintro rfl
          exact ⟨hdS, hdP, hφd t g⟩
      rw [heq, Finset.card_singleton]
  calc
    24 * 4 ^ (P.card - 4)
        = good4.card * (Finset.univ : Finset (R → Fin 4)).card := by
          rw [card_good4, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hRcard]
    _ = (good4 ×ˢ (Finset.univ : Finset (R → Fin 4))).card := (Finset.card_product _ _).symm
    _ = ((good4 ×ˢ (Finset.univ : Finset (R → Fin 4))).image φ).card :=
          (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 := by
  intro P U hPU4
  by_cases hU : U = ∅
  · refine ⟨∅, ∅, ∅, ∅, ∅, ?_⟩
    simp [hU]
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    obtain ⟨u₀, hu₀⟩ := hUne
    have hP4 : 4 ≤ P.card := by
      have hsub : P.filter (fun p => p 0 * u₀ 0 + p 1 * u₀ 1 = 1) ⊆ P := Finset.filter_subset _ _
      have hle := Finset.card_le_card hsub
      rw [hPU4 u₀ hu₀] at hle
      exact hle
    let S : ℝ² → Finset ℝ² := fun u => P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)
    let isRain : (P → Fin 4) → ℝ² → Prop := fun f u =>
      ∀ i : Fin 4, ((S u).filter fun p => ∃ hp : p ∈ P, f ⟨p, hp⟩ = i).card = 1
    have hsum_lower : U.card * (24 * 4 ^ (P.card - 4)) ≤
        ∑ f : P → Fin 4, (U.filter fun u => isRain f u).card := by
      have h1 : U.card * (24 * 4 ^ (P.card - 4)) ≤
          ∑ u ∈ U, (Finset.univ.filter fun f : P → Fin 4 => isRain f u).card := by
        calc
          U.card * (24 * 4 ^ (P.card - 4))
              = ∑ _u ∈ U, (24 * 4 ^ (P.card - 4)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ U, (Finset.univ.filter fun f : P → Fin 4 => isRain f u).card :=
              Finset.sum_le_sum fun u hu =>
                rainbow_colorings_lower P (S u) (Finset.filter_subset _ _) (hPU4 u hu)
      have h2 : ∑ u ∈ U, (Finset.univ.filter fun f : P → Fin 4 => isRain f u).card =
          ∑ f : P → Fin 4, (U.filter fun u => isRain f u).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      exact h2 ▸ h1
    have hexists : ∃ f : P → Fin 4,
        3 * U.card ≤ 32 * (U.filter fun u => isRain f u).card := by
      by_contra hall
      push Not at hall
      have hne_col : (Finset.univ : Finset (P → Fin 4)).Nonempty :=
        ⟨fun _ => 0, Finset.mem_univ _⟩
      have hlt : ∑ f ∈ (Finset.univ : Finset (P → Fin 4)),
          32 * (U.filter fun u => isRain f u).card <
          ∑ _f ∈ (Finset.univ : Finset (P → Fin 4)), (3 * U.card) :=
        Finset.sum_lt_sum_of_nonempty hne_col fun f _ => hall f
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hlt
      have hmul_lb : 32 * (U.card * (24 * 4 ^ (P.card - 4))) ≤
          32 * ∑ f : P → Fin 4, (U.filter fun u => isRain f u).card :=
        Nat.mul_le_mul_left 32 hsum_lower
      have hpow : 4 ^ 4 * 4 ^ (P.card - 4) = 4 ^ P.card := by
        rw [← pow_add, Nat.add_sub_of_le hP4]
      have heq : 32 * (U.card * (24 * 4 ^ (P.card - 4))) = 4 ^ P.card * (3 * U.card) := by
        calc
          32 * (U.card * (24 * 4 ^ (P.card - 4)))
              = (4 ^ 4 * 4 ^ (P.card - 4)) * (3 * U.card) := by ring
          _ = 4 ^ P.card * (3 * U.card) := by rw [hpow]
      exact (not_lt_of_ge (heq ▸ hmul_lb)) hlt
    obtain ⟨f, hf⟩ := hexists
    let part : Fin 4 → Finset ℝ² := fun i =>
      P.filter fun p => ∃ hp : p ∈ P, f ⟨p, hp⟩ = i
    let U' : Finset ℝ² := U.filter fun u => isRain f u
    have hsub_part : ∀ i : Fin 4, part i ⊆ P := fun i => Finset.filter_subset _ _
    have hdisj_part : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro p hpi hpj
      obtain ⟨_, _, hfi⟩ := Finset.mem_filter.mp hpi
      obtain ⟨_, _, hfj⟩ := Finset.mem_filter.mp hpj
      exact hij (hfi.symm.trans hfj)
    have hfilter_eq : ∀ i : Fin 4, ∀ u : ℝ²,
        (part i).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) =
          (S u).filter (fun p => ∃ hp : p ∈ P, f ⟨p, hp⟩ = i) := by
      intro i u
      ext p
      simp only [part, S, Finset.mem_filter]
      tauto
    refine ⟨part 0, part 1, part 2, part 3, U',
      hsub_part 0, hsub_part 1, hsub_part 2, hsub_part 3, Finset.filter_subset _ _,
      hdisj_part 0 1 fin4_ne01, hdisj_part 0 2 fin4_ne02, hdisj_part 0 3 fin4_ne03,
      hdisj_part 1 2 fin4_ne12, hdisj_part 1 3 fin4_ne13, hdisj_part 2 3 fin4_ne23,
      ?_, ?_⟩
    · have hfR : (3 : ℝ) * (U.card : ℝ) ≤ 32 * (U'.card : ℝ) := by
        exact_mod_cast hf
      linarith
    · intro u hu
      have hrain : isRain f u := (Finset.mem_filter.mp hu).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfilter_eq 0 u]; exact hrain 0
      · rw [hfilter_eq 1 u]; exact hrain 1
      · rw [hfilter_eq 2 u]; exact hrain 2
      · rw [hfilter_eq 3 u]; exact hrain 3
