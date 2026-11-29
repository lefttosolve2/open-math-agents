import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMAProof82025H1
open EuclideanGeometry
open scoped Classical
lemma count_agree {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) (D : Finset X) (b : X → Fin k) :
    k ^ Fintype.card X ≤
      (Finset.univ.filter (fun c : X → Fin k => ∀ x ∈ D, c x = b x)).card * k ^ D.card := by
  have hinj : (Finset.univ : Finset ({x // x ∉ D} → Fin k)).card ≤
      (Finset.univ.filter (fun c : X → Fin k => ∀ x ∈ D, c x = b x)).card := by
    apply Finset.card_le_card_of_injOn (fun g x => if h : x ∈ D then b x else g ⟨x, h⟩)
    · intro g _
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      intro x hx
      simp [hx]
    · intro g _ g' _ h
      funext y
      have := congrFun h y.1
      simp only [y.2, dite_false] at this
      exact this
  have hc : Fintype.card {x // x ∉ D} = Fintype.card X - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Finset.card_univ, Fintype.card_fun, hc, Fintype.card_fin] at hinj
  have hle : D.card ≤ Fintype.card X := Finset.card_le_univ D
  calc k ^ Fintype.card X = k ^ (Fintype.card X - D.card) * k ^ D.card := (pow_sub_mul_pow k hle).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hinj

lemma average {X ι : Type} [Fintype X] [DecidableEq X] (k t : ℕ) (hk : 0 < k) (A : Finset ι)
    (D : ι → Finset X) (b : ι → X → Fin k) (hD : ∀ L ∈ A, (D L).card ≤ t)
    (good : (X → Fin k) → ι → Prop) [∀ c, DecidablePred (good c)]
    (hgood : ∀ L ∈ A, ∀ c : X → Fin k, (∀ x ∈ D L, c x = b L x) → good c L) :
    ∃ c : X → Fin k, A.card ≤ k ^ t * (A.filter (good c)).card := by
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ : Finset (X → Fin k)).Nonempty := ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
  have h1 : ∑ c : X → Fin k, k ^ t * (A.filter (good c)).card < ∑ _c : X → Fin k, A.card :=
    Finset.sum_lt_sum_of_nonempty hne (fun c _ => hcon c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : ∑ c : X → Fin k, (A.filter (good c)).card =
      ∑ L ∈ A, (Finset.univ.filter (fun c : X → Fin k => good c L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c L => good c L)
  have h3 : ∀ L ∈ A, k ^ Fintype.card X ≤
      k ^ t * (Finset.univ.filter (fun c : X → Fin k => good c L)).card := by
    intro L hL
    have a := count_agree k (D L) (b L)
    have b1 : (Finset.univ.filter (fun c : X → Fin k => ∀ x ∈ D L, c x = b L x)).card ≤
        (Finset.univ.filter (fun c : X → Fin k => good c L)).card :=
      Finset.card_le_card (fun c hc => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hgood L hL c (Finset.mem_filter.mp hc).2⟩)
    have b2 : k ^ (D L).card ≤ k ^ t := Nat.pow_le_pow_right hk (hD L hL)
    calc k ^ Fintype.card X ≤ _ := a
      _ ≤ (Finset.univ.filter (fun c : X → Fin k => good c L)).card * k ^ t := Nat.mul_le_mul b1 b2
      _ = _ := mul_comm _ _
  have h4 : A.card * k ^ Fintype.card X ≤ k ^ t * ∑ c : X → Fin k, (A.filter (good c)).card := by
    rw [h2, Finset.mul_sum]
    calc A.card * k ^ Fintype.card X = ∑ _L ∈ A, k ^ Fintype.card X := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum h3
  linarith

theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro W T hT
  set Wx : Finset ℝ := W.image Prod.fst with hWx
  have hdist : ∀ t : ℝ × ℝ, ∀ u ∈ W, ∀ v ∈ W, u.2 = t.1 * u.1 + t.2 → v.2 = t.1 * v.1 + t.2 →
      u ≠ v → u.1 ≠ v.1 := by
    intro t u _ v _ hu hv hne he
    apply hne
    exact Prod.ext he (by rw [hu, hv, he])
  have hex : ∀ t ∈ T, ∃ p1 p2 r1 r2 : ℝ × ℝ, p1 ∈ W ∧ p2 ∈ W ∧ r1 ∈ W ∧ r2 ∈ W ∧
      p1.2 = t.1 * p1.1 + t.2 ∧ p2.2 = t.1 * p2.1 + t.2 ∧
      r1.2 = t.1 * r1.1 + t.2 ∧ r2.2 = t.1 * r2.1 + t.2 ∧
      (W.filter (fun u => u.1 = p1.1)).card = 3 ∧ (W.filter (fun u => u.1 = p2.1)).card = 3 ∧
      p1.1 ≠ p2.1 ∧ p1.1 ≠ r1.1 ∧ p1.1 ≠ r2.1 ∧ p2.1 ≠ r1.1 ∧ p2.1 ≠ r2.1 ∧ r1.1 ≠ r2.1 := by
    intro t ht
    obtain ⟨h4, h2⟩ := hT t ht
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.mp (show 1 < _ from h2)
    have hp1' := Finset.mem_filter.mp hp1
    have hp2' := Finset.mem_filter.mp hp2
    set Lt := W.filter (fun z => z.2 = t.1 * z.1 + t.2) with hLt
    have hp1L : p1 ∈ Lt := Finset.mem_filter.mpr ⟨hp1'.1, hp1'.2.1⟩
    have hp2L : p2 ∈ Lt := Finset.mem_filter.mpr ⟨hp2'.1, hp2'.2.1⟩
    have hc2 : ((Lt.erase p1).erase p2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hp2L⟩),
        Finset.card_erase_of_mem hp1L, h4]
    obtain ⟨r1, r2, hr12, hre⟩ := Finset.card_eq_two.mp hc2
    have hr1 : r1 ∈ (Lt.erase p1).erase p2 := by rw [hre]; simp
    have hr2 : r2 ∈ (Lt.erase p1).erase p2 := by rw [hre]; simp
    simp only [Finset.mem_erase] at hr1 hr2
    have hr1L := Finset.mem_filter.mp hr1.2.2
    have hr2L := Finset.mem_filter.mp hr2.2.2
    refine ⟨p1, p2, r1, r2, hp1'.1, hp2'.1, hr1L.1, hr2L.1, hp1'.2.1, hp2'.2.1, hr1L.2, hr2L.2,
      hp1'.2.2, hp2'.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdist t p1 hp1'.1 p2 hp2'.1 hp1'.2.1 hp2'.2.1 h12
    · exact hdist t p1 hp1'.1 r1 hr1L.1 hp1'.2.1 hr1L.2 (fun h => hr1.2.1 h.symm)
    · exact hdist t p1 hp1'.1 r2 hr2L.1 hp1'.2.1 hr2L.2 (fun h => hr2.2.1 h.symm)
    · exact hdist t p2 hp2'.1 r1 hr1L.1 hp2'.2.1 hr1L.2 (fun h => hr1.1 h.symm)
    · exact hdist t p2 hp2'.1 r2 hr2L.1 hp2'.2.1 hr2L.2 (fun h => hr2.1 h.symm)
    · exact hdist t r1 hr1L.1 r2 hr2L.1 hr1L.2 hr2L.2 hr12
  choose! p1 p2 r1 r2 hs using hex
  obtain ⟨col, hcol⟩ : ∃ col : (Wx → Fin 2) → ℝ → Fin 2, ∀ c x,
      col c x = if h : x ∈ Wx then c ⟨x, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → Finset Wx, ∀ t, D t = (Finset.univ : Finset Wx).filter
      (fun x => x.1 = (p1 t).1 ∨ x.1 = (p2 t).1 ∨ x.1 = (r1 t).1 ∨ x.1 = (r2 t).1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ × ℝ → Wx → Fin 2, ∀ t x,
      b t x = if x.1 = (p1 t).1 ∨ x.1 = (r1 t).1 then 0 else 1 := ⟨_, fun _ _ => rfl⟩
  have hDcard : ∀ t ∈ T, (D t).card ≤ 4 := by
    intro t _
    have h1 : (D t).card ≤ ({(p1 t).1, (p2 t).1, (r1 t).1, (r2 t).1} : Finset ℝ).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro x hx
        rw [hD] at hx
        have := (Finset.mem_filter.mp hx).2
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact this
      · intro x _ y _ h; exact Subtype.ext h
    have h2 : ({(p1 t).1, (p2 t).1, (r1 t).1, (r2 t).1} : Finset ℝ).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    omega
  set Ac := fun c : Wx → Fin 2 => W.filter (fun z => col c z.1 = 0) with hAc
  set Bc := fun c : Wx → Fin 2 => W.filter (fun z => col c z.1 = 1) with hBc
  set good := fun (c : Wx → Fin 2) (t : ℝ × ℝ) => ∀ C ∈ [Ac c, Bc c],
    ∃ p ∈ C, ∃ q ∈ C, p.1 ≠ q.1 ∧ (C.filter (fun u => u.1 = p.1)).card = 3 ∧
      p.2 = t.1 * p.1 + t.2 ∧ q.2 = t.1 * q.1 + t.2 with hgood
  have hcolumn : ∀ c : Wx → Fin 2, ∀ i : Fin 2, ∀ p ∈ W, col c p.1 = i →
      ((W.filter (fun z => col c z.1 = i)).filter (fun u => u.1 = p.1)).card =
        (W.filter (fun u => u.1 = p.1)).card := by
    intro c i p _ hp
    congr 1
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, he⟩; exact ⟨hu, he⟩
    · rintro ⟨hu, he⟩; exact ⟨⟨hu, by rw [he, hp]⟩, he⟩
  obtain ⟨c, hc⟩ := average 2 4 (by norm_num) T D b hDcard good (by
    intro t ht c hagree
    obtain ⟨hp1W, hp2W, hr1W, hr2W, hp1t, hp2t, hr1t, hr2t, hp13, hp23, d12, d1a, d1b, d2a, d2b,
      dab⟩ := hs t ht
    have hval : ∀ z ∈ W, (z.1 = (p1 t).1 ∨ z.1 = (p2 t).1 ∨ z.1 = (r1 t).1 ∨ z.1 = (r2 t).1) →
        col c z.1 = if z.1 = (p1 t).1 ∨ z.1 = (r1 t).1 then 0 else 1 := by
      intro z hz hzD
      have hmem : z.1 ∈ Wx := Finset.mem_image_of_mem Prod.fst hz
      have hxD : (⟨z.1, hmem⟩ : Wx) ∈ D t := by
        rw [hD]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzD⟩
      rw [hcol, dif_pos hmem, hagree _ hxD, hb]
    have cp1 : col c (p1 t).1 = 0 := by
      rw [hval _ hp1W (Or.inl rfl), if_pos (Or.inl rfl)]
    have cr1 : col c (r1 t).1 = 0 := by
      rw [hval _ hr1W (Or.inr (Or.inr (Or.inl rfl))), if_pos (Or.inr rfl)]
    have cp2 : col c (p2 t).1 = 1 := by
      rw [hval _ hp2W (Or.inr (Or.inl rfl)), if_neg]
      rintro (h | h)
      · exact d12 h.symm
      · exact d2a h
    have cr2 : col c (r2 t).1 = 1 := by
      rw [hval _ hr2W (Or.inr (Or.inr (Or.inr rfl))), if_neg]
      rintro (h | h)
      · exact d1b h.symm
      · exact dab h.symm
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · refine ⟨p1 t, Finset.mem_filter.mpr ⟨hp1W, cp1⟩, r1 t, Finset.mem_filter.mpr ⟨hr1W, cr1⟩,
        d1a, ?_, hp1t, hr1t⟩
      rw [hAc]; dsimp only
      rw [hcolumn c 0 (p1 t) hp1W cp1, hp13]
    · refine ⟨p2 t, Finset.mem_filter.mpr ⟨hp2W, cp2⟩, r2 t, Finset.mem_filter.mpr ⟨hr2W, cr2⟩,
        d2b, ?_, hp2t, hr2t⟩
      rw [hBc]; dsimp only
      rw [hcolumn c 1 (p2 t) hp2W cp2, hp23])
  refine ⟨Ac c, Bc c, T.filter (good c), ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [hAc, hBc, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hz
      have : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases this (col c z.1) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hxB
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hw).2
    rw [hwe, h1] at h2
    exact absurd h2 (by decide)
  · norm_num at hc
    exact hc
  · intro t ht
    exact (Finset.mem_filter.mp ht).2

end OMAProof82025H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1.H1 := OMAProof82025H1.main
