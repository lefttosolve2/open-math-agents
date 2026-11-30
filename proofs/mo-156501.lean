import OMAStatements.S_mo_156501
import Mathlib

namespace P156501
open OMA.S_mo_156501

lemma hc_symm {m n r : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H r → HasCommonInducedGraph H G r := by
  rintro ⟨g, h, hgh⟩
  exact ⟨h, g, fun i j => (hgh i j).symm⟩

lemma hc_le {m n r : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (hr : HasCommonInducedGraph G H r) : r ≤ min m n := by
  obtain ⟨g, h, -⟩ := hr
  have h1 := Fintype.card_le_of_embedding g
  have h2 := Fintype.card_le_of_embedding h
  simp only [Fintype.card_fin] at h1 h2
  omega

lemma lco_le {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H ≤ min m n := by
  classical
  unfold largestCommonOrder
  apply Finset.sup_le
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Iic] at hr
  exact hr.1

lemma le_lco {m n r : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (hr : HasCommonInducedGraph G H r) : r ≤ largestCommonOrder G H := by
  classical
  unfold largestCommonOrder
  have : r ∈ (Finset.Iic (min m n)).filter (HasCommonInducedGraph G H) := by
    simp only [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨hc_le G H hr, hr⟩
  have := Finset.le_sup (f := id) this
  exact this

lemma hc_zero {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H 0 :=
  ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

lemma lco_mem {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H (largestCommonOrder G H) := by
  classical
  have hne : ((Finset.Iic (min m n)).filter (HasCommonInducedGraph G H)).Nonempty :=
    ⟨0, by simp only [Finset.mem_filter, Finset.mem_Iic]; exact ⟨Nat.zero_le _, hc_zero G H⟩⟩
  obtain ⟨r, hr, hr2⟩ := Finset.exists_mem_eq_sup _ hne id
  have e : largestCommonOrder G H = r := by
    unfold largestCommonOrder; rw [hr2]; rfl
  rw [e]
  simp only [Finset.mem_filter] at hr
  exact hr.2

lemma lco_symm {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H = largestCommonOrder H G :=
  le_antisymm (le_lco H G (hc_symm G H (lco_mem G H)))
    (le_lco G H (hc_symm H G (lco_mem H G)))

lemma hc_iso {m m' n n' r : ℕ} (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin m'))
    (H : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin n')) (eG : G ≃g G') (eH : H ≃g H') :
    HasCommonInducedGraph G H r → HasCommonInducedGraph G' H' r := by
  rintro ⟨g, h, hgh⟩
  refine ⟨g.trans eG.toEquiv.toEmbedding, h.trans eH.toEquiv.toEmbedding, fun i j => ?_⟩
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  have h1 := eG.map_rel_iff (a := g i) (b := g j)
  have h2 := eH.map_rel_iff (a := h i) (b := h j)
  change G'.Adj (eG (g i)) (eG (g j)) ↔ H'.Adj (eH (h i)) (eH (h j))
  rw [h1, h2]; exact hgh i j

lemma lco_iso {m m' n n' : ℕ} (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin m'))
    (H : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin n')) (eG : G ≃g G') (eH : H ≃g H') :
    largestCommonOrder G H = largestCommonOrder G' H' :=
  le_antisymm (le_lco _ _ (hc_iso G G' H H' eG eH (lco_mem G H)))
    (le_lco _ _ (hc_iso G' G H' H eG.symm eH.symm (lco_mem G' H')))

lemma card_eq_of_iso {m m' : ℕ} {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    (e : G ≃g G') : m = m' := by
  have := Fintype.card_congr e.toEquiv
  simpa using this

lemma hc_trans {m n k a b : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (J : SimpleGraph (Fin k)) (ha : HasCommonInducedGraph G H a)
    (hb : HasCommonInducedGraph H J b) :
    ∃ c, a + b ≤ n + c ∧ HasCommonInducedGraph G J c := by
  classical
  obtain ⟨g1, h1, e1⟩ := ha
  obtain ⟨g2, h2, e2⟩ := hb
  set S : Finset (Fin n) := Finset.univ.map h1 ∩ Finset.univ.map g2 with hS
  refine ⟨S.card, ?_, ?_⟩
  · have := Finset.card_union_add_card_inter (Finset.univ.map h1) (Finset.univ.map g2)
    have hu : (Finset.univ.map h1 ∪ Finset.univ.map g2).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    rw [← hS] at this
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    omega
  · have mem1 : ∀ s ∈ S, ∃ i, h1 i = s := by
      intro s hs
      simp only [hS, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and] at hs
      exact hs.1
    have mem2 : ∀ s ∈ S, ∃ i, g2 i = s := by
      intro s hs
      simp only [hS, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and] at hs
      exact hs.2
    let e := S.equivFin.symm
    let p1 : Fin S.card → Fin a := fun t => Classical.choose (mem1 (e t).1 (e t).2)
    let p2 : Fin S.card → Fin b := fun t => Classical.choose (mem2 (e t).1 (e t).2)
    have hp1 : ∀ t, h1 (p1 t) = (e t).1 := fun t => Classical.choose_spec (mem1 (e t).1 (e t).2)
    have hp2 : ∀ t, g2 (p2 t) = (e t).1 := fun t => Classical.choose_spec (mem2 (e t).1 (e t).2)
    refine ⟨⟨fun t => g1 (p1 t), ?_⟩, ⟨fun t => h2 (p2 t), ?_⟩, ?_⟩
    · intro t u htu
      have := g1.injective (a₁ := p1 t) (a₂ := p1 u) htu
      have h' : (e t).1 = (e u).1 := by rw [← hp1, ← hp1, this]
      exact e.injective (Subtype.ext h')
    · intro t u htu
      have := h2.injective (a₁ := p2 t) (a₂ := p2 u) htu
      have h' : (e t).1 = (e u).1 := by rw [← hp2, ← hp2, this]
      exact e.injective (Subtype.ext h')
    · intro t u
      show G.Adj (g1 (p1 t)) (g1 (p1 u)) ↔ J.Adj (h2 (p2 t)) (h2 (p2 u))
      rw [e1, hp1, hp1, ← hp2, ← hp2, e2]

lemma caseA (m n k a b c : ℝ) (hm : 0 < max m k) (hn1 : 0 < max m n)
    (hc0 : 0 ≤ c) (hmn : m ≤ n) (hkn : k ≤ n) (hc : a + b ≤ n + c) :
    1 - c / max m k ≤ (1 - a / max m n) + (1 - b / max n k) := by
  rw [max_eq_right hmn, max_eq_left hkn] at *
  have e1 : c / n ≤ c / max m k := div_le_div_of_nonneg_left hc0 hm (max_le hmn hkn)
  have e2 : (a + b) / n ≤ 1 + c / n := by
    rw [div_le_iff₀ hn1, add_mul, div_mul_cancel₀ _ hn1.ne', one_mul]; linarith
  rw [add_div] at e2
  linarith

lemma caseB (m n k a b c : ℝ) (hn1 : 0 < max m n) (hn2 : 0 < max n k) (hm : 0 < max m k)
    (hbn : b ≤ n) (hb0 : 0 ≤ b) (hnm : n ≤ m) (hkm : k ≤ m) (hc : a + b ≤ n + c) :
    1 - c / max m k ≤ (1 - a / max m n) + (1 - b / max n k) := by
  rw [max_eq_left hnm, max_eq_left hkm] at *
  set M := max n k with hM
  have hnM : n ≤ M := le_max_left _ _
  have hMm : M ≤ m := max_le hnm hkm
  have e1 : (a + b - n) / m ≤ c / m := div_le_div_of_nonneg_right (by linarith) hm.le
  have key : b * m ≤ (m + b - n) * M := by
    nlinarith [mul_le_mul_of_nonneg_right (le_trans hbn hnM) (sub_nonneg.mpr hMm),
      mul_le_mul_of_nonneg_left hnM hn2.le]
  have e2 : b / M ≤ (m + b - n) / m := by
    rw [div_le_div_iff₀ hn2 hm]; linarith
  have id1 : (a + b - n) / m = a / m + b / m - n / m := by ring
  have id2 : (m + b - n) / m = 1 + b / m - n / m := by field_simp
  linarith

lemma real_ineq (m n k a b c : ℝ) (hm : 0 < max m k) (hn1 : 0 < max m n) (hn2 : 0 < max n k)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ham : a ≤ m) (han : a ≤ n) (hbn : b ≤ n)
    (hbk : b ≤ k) (hc : a + b ≤ n + c) (hn0 : 0 ≤ n) :
    1 - c / max m k ≤ (1 - a / max m n) + (1 - b / max n k) := by
  rcases le_total m n with hmn | hmn <;> rcases le_total k n with hkn | hkn <;>
    rcases le_total m k with hmk | hmk
  all_goals first
    | (have hA : m ≤ n ∧ k ≤ n := ⟨hmn, hkn⟩
       exact caseA m n k a b c hm hn1 hc0 hA.1 hA.2 hc)
    | (have hB : n ≤ m ∧ k ≤ m := ⟨by linarith, by linarith⟩
       exact caseB m n k a b c hn1 hn2 hm hbn hb0 hB.1 hB.2 hc)
    | (have hC : n ≤ k ∧ m ≤ k := ⟨by linarith, by linarith⟩
       have := caseB k n m b a c (by rw [max_comm]; exact hn2) (by rw [max_comm]; exact hn1)
         (by rw [max_comm]; exact hm) han ha0 hC.1 hC.2 (by linarith)
       rw [max_comm k m, max_comm n m, max_comm k n] at this
       linarith)

lemma iso_of_full {m : ℕ} (G H : SimpleGraph (Fin m)) (g h : Fin m ↪ Fin m)
    (hgh : ∀ i j : Fin m, G.Adj (g i) (g j) ↔ H.Adj (h i) (h j)) : Nonempty (G ≃g H) := by
  let eg := Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
  let eh := Equiv.ofBijective h (Finite.injective_iff_bijective.mp h.injective)
  refine ⟨⟨eg.symm.trans eh, ?_⟩⟩
  intro x y
  have hx : g (eg.symm x) = x := Equiv.ofBijective_apply_symm_apply _ _ x
  have hy : g (eg.symm y) = y := Equiv.ofBijective_apply_symm_apply _ _ y
  change H.Adj (h (eg.symm x)) (h (eg.symm y)) ↔ G.Adj x y
  rw [← hgh, hx, hy]

lemma dist_nonneg {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    0 ≤ graphDistance G H := by
  have hl := lco_le G H
  unfold graphDistance
  split_ifs with h0
  · exact le_refl _
  · have hpos : (0 : ℝ) < max (m : ℝ) (n : ℝ) := by
      have : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      simpa [Nat.cast_max] using this
    rw [sub_nonneg, div_le_one hpos]
    have : largestCommonOrder G H ≤ max m n := le_trans hl (min_le_max)
    have : ((largestCommonOrder G H : ℕ) : ℝ) ≤ ((max m n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_max] using this

theorem sol_aux : type_of% @OMA.S_mo_156501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n G H
    have hl := lco_le G H
    have hsymm : graphDistance G H = graphDistance H G := by
      unfold graphDistance; rw [lco_symm G H, max_comm (m : ℝ), max_comm m n]
    refine ⟨?_, ?_, hsymm, ?_⟩
    · unfold graphDistance
      split_ifs with h0
      · exact le_refl _
      · have hpos : (0 : ℝ) < (max m n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        rw [sub_nonneg, div_le_one (by exact_mod_cast hpos)]
        have : largestCommonOrder G H ≤ max m n := le_trans hl (min_le_max)
        exact_mod_cast this
    · unfold graphDistance
      split_ifs with h0
      · norm_num
      · have : (0 : ℝ) ≤ (largestCommonOrder G H : ℝ) / (max m n : ℝ) := by positivity
        linarith
    · constructor
      · intro hd
        unfold graphDistance at hd
        split_ifs at hd with h0
        · have hm : m = 0 := by omega
          have hn : n = 0 := by omega
          subst hm; subst hn
          exact ⟨⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩⟩
        · have hpos : (0 : ℝ) < (max m n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          have hq : (largestCommonOrder G H : ℝ) = (max m n : ℕ) := by
            have hne : ((max m n : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
            push_cast at hne ⊢
            field_simp at hd
            linarith
          have hq' : largestCommonOrder G H = max m n := by exact_mod_cast hq
          have hmn : m = n := by
            have := hl; rw [hq'] at this; omega
          subst hmn
          have hfull : largestCommonOrder G H = m := by rw [hq']; simp
          have hm := lco_mem G H
          rw [hfull] at hm
          obtain ⟨g, h, hgh⟩ := hm
          exact iso_of_full G H g h hgh
      · rintro ⟨e⟩
        have hmn := card_eq_of_iso e
        subst hmn
        have : HasCommonInducedGraph G H m :=
          ⟨⟨id, fun _ _ h => h⟩, e.toEquiv.toEmbedding, fun i j => by
            show G.Adj i j ↔ H.Adj (e i) (e j)
            exact e.map_rel_iff.symm⟩
        have h1 := le_lco G H this
        have h2 : largestCommonOrder G H = m := le_antisymm (le_trans hl (min_le_left _ _)) h1
        unfold graphDistance
        rw [h2]
        split_ifs with h0
        · rfl
        · have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by simpa using h0)
          simp [this]
  · intro m n k G H J
    have hab := hc_trans G H J (lco_mem G H) (lco_mem H J)
    obtain ⟨c, hc, hcJ⟩ := hab
    have hcl := le_lco G J hcJ
    have l1 := lco_le G H
    have l2 := lco_le H J
    have l3 := lco_le G J
    have n1 := dist_nonneg G H
    have n2 := dist_nonneg H J
    by_cases h3 : max m k = 0
    · have : graphDistance G J = 0 := by unfold graphDistance; rw [if_pos h3]
      linarith
    by_cases h1 : max m n = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0
      have z1 : largestCommonOrder G J = 0 := by simpa using l3
      have z2 : largestCommonOrder H J = 0 := by simpa using l2
      have : graphDistance G J = graphDistance H J := by
        unfold graphDistance; rw [z1, z2]
      linarith
    by_cases h2 : max n k = 0
    · have hk0 : k = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hk0; subst hn0
      have z1 : largestCommonOrder G J = 0 := by simpa using l3
      have z2 : largestCommonOrder G H = 0 := by simpa using l1
      have : graphDistance G J = graphDistance G H := by
        unfold graphDistance; rw [z1, z2]
      linarith
    unfold graphDistance
    rw [if_neg h1, if_neg h2, if_neg h3]
    have p3 : (0 : ℝ) < max (m : ℝ) (k : ℝ) := by
      have : (0 : ℝ) < ((max m k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h3
      simpa [Nat.cast_max] using this
    have p1 : (0 : ℝ) < max (m : ℝ) (n : ℝ) := by
      have : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
      simpa [Nat.cast_max] using this
    have p2 : (0 : ℝ) < max (n : ℝ) (k : ℝ) := by
      have : (0 : ℝ) < ((max n k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h2
      simpa [Nat.cast_max] using this
    have q1 : largestCommonOrder G H ≤ m := le_trans l1 (min_le_left _ _)
    have q2 : largestCommonOrder G H ≤ n := le_trans l1 (min_le_right _ _)
    have q3 : largestCommonOrder H J ≤ n := le_trans l2 (min_le_left _ _)
    have q4 : largestCommonOrder H J ≤ k := le_trans l2 (min_le_right _ _)
    have q5 : largestCommonOrder G H + largestCommonOrder H J ≤ n + largestCommonOrder G J := by
      omega
    apply real_ineq _ _ _ _ _ _ p3 p1 p2 (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)
      (by exact_mod_cast q4) (by exact_mod_cast q5) (by positivity)
  · intro m m' n n' G G' H H' eG eH
    have h1 := card_eq_of_iso eG
    have h2 := card_eq_of_iso eH
    unfold graphDistance
    rw [lco_iso G G' H H' eG eH]
    subst h1; subst h2; rfl
  · intro n hn ⟨choose, hch⟩
    let b0 : (⊥ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n)) :=
      ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, by simp⟩
    let w : Nonempty ((⊥ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n))) := ⟨RelIso.refl _⟩
    let c := choose ⊥ ⊥ w
    have := hch ⊥ ⊥ w (RelIso.refl _) b0 (c.symm ⟨0, by omega⟩)
    change c (c.symm _) = b0 (c (c.symm _)) at this
    rw [RelIso.apply_symm_apply] at this
    have h2 : b0 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      simp [b0]
    rw [h2] at this
    have := congrArg Fin.val this
    simp at this

end P156501

theorem OMA.solution : type_of% @OMA.S_mo_156501.main := P156501.sol_aux
