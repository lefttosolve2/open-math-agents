import OMAStatements.S_mo_207083
import Mathlib

open Set

namespace OMA.P207083

theorem halfA (C : Set (Fin 2 → ℝ)) (hC : Convex ℝ C) (i : Fin 2) (c : ℝ) :
    Convex ℝ {z ∈ C | z i < c} := by
  intro a ha b hb s t hs ht hst
  refine ⟨hC ha.1 hb.1 hs ht hst, ?_⟩
  have h1 := ha.2
  have h2 := hb.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_pos hs' (sub_pos.mpr h1), mul_nonneg ht (sub_nonneg.mpr h2.le)]
  · subst hs'; simp at hst; subst hst; simpa using h2

theorem halfB (C : Set (Fin 2 → ℝ)) (hC : Convex ℝ C) (i : Fin 2) (c : ℝ) :
    Convex ℝ {z ∈ C | c ≤ z i} := by
  intro a ha b hb s t hs ht hst
  refine ⟨hC ha.1 hb.1 hs ht hst, ?_⟩
  have h1 := ha.2
  have h2 := hb.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_nonneg hs (sub_nonneg.mpr h1), mul_nonneg ht (sub_nonneg.mpr h2)]

theorem split (C : Set (Fin 2 → ℝ)) (hC : Convex ℝ C) (hn : C.Nontrivial) :
    ∃ A B : Set (Fin 2 → ℝ), A.Nontrivial ∧ B.Nontrivial ∧ Convex ℝ A ∧ Convex ℝ B ∧
      A ⊆ C ∧ B ⊆ C ∧ Disjoint A B ∧ A ∪ B = C := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  wlog hlt : x i < y i generalizing x y
  · exact this y hy x hx hxy.symm hi.symm (lt_of_le_of_ne (not_lt.mp hlt) hi.symm)
  refine ⟨{z ∈ C | z i < (x i + y i) / 2}, {z ∈ C | (x i + y i) / 2 ≤ z i}, ?_, ?_,
    halfA C hC i _, halfB C hC i _, fun z hz => hz.1, fun z hz => hz.1, ?_, ?_⟩
  · have hm := hC.add_smul_sub_mem hx hy (t := 1/4) ⟨by norm_num, by norm_num⟩
    refine ⟨x, ⟨hx, by linarith⟩, x + (1/4:ℝ) • (y - x), ⟨hm, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith
    · intro h
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      linarith
  · have hm := hC.add_smul_sub_mem hx hy (t := 3/4) ⟨by norm_num, by norm_num⟩
    refine ⟨y, ⟨hy, by linarith⟩, x + (3/4:ℝ) • (y - x), ⟨hm, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith
    · intro h
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      linarith
  · rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h2.2 (not_le.mpr h1.2)
  · ext z
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hz
      by_cases h : z i < (x i + y i) / 2
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, not_lt.mp h⟩

theorem grow {n : ℕ} (X : Set (Fin 2 → ℝ)) (P : Fin n → Set (Fin 2 → ℝ)) :
    ∀ k : ℕ, ∀ Q : Finset (Set (Fin 2 → ℝ)), Q.card + k = n →
      (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) →
      (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id →
      ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X →
      (∃ s ∈ Q, s.Nontrivial) →
      ∃ Q : Finset (Set (Fin 2 → ℝ)),
        Q.card = n ∧
        (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
        (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
        ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X := by
  intro k
  induction k with
  | zero =>
    intro Q hc h1 h2 h3 _
    exact ⟨Q, by simpa using hc, h1, h2, h3⟩
  | succ k ih =>
    intro Q hc h1 h2 h3 ⟨s, hs, hsn⟩
    obtain ⟨hsne, hsc, i, hsi⟩ := h1 s hs
    obtain ⟨A, B, hA, hB, hAc, hBc, hAs, hBs, hAB, hABu⟩ := split s hsc hsn
    have hdisj : ∀ t ∈ Q, t ≠ s → Disjoint s t := fun t ht hts =>
      h2 hs ht (Ne.symm hts)
    have hAnot : A ∉ insert B (Q.erase s) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        obtain ⟨a, ha⟩ := hA.nonempty
        exact Set.disjoint_left.mp hAB ha ha
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
        obtain ⟨a, ha⟩ := hA.nonempty
        exact Set.disjoint_left.mp (hdisj A hmem hne) (hAs ha) ha
    have hBnot : B ∉ Q.erase s := by
      intro h
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
      obtain ⟨a, ha⟩ := hB.nonempty
      exact Set.disjoint_left.mp (hdisj B hmem hne) (hBs ha) ha
    have hcard : (insert A (insert B (Q.erase s))).card = Q.card + 1 := by
      rw [Finset.card_insert_of_notMem hAnot, Finset.card_insert_of_notMem hBnot,
        Finset.card_erase_of_mem hs]
      have : 1 ≤ Q.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    apply ih (insert A (insert B (Q.erase s))) (by omega)
    · intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · subst h; exact ⟨hA.nonempty, hAc, i, hAs.trans hsi⟩
      rcases Finset.mem_insert.mp h with h | h
      · subst h; exact ⟨hB.nonempty, hBc, i, hBs.trans hsi⟩
      · exact h1 t (Finset.mem_of_mem_erase h)
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, Finset.mem_coe] at ha hb
      simp only [Function.onFun, id]
      rcases ha with rfl | rfl | ⟨ha, has⟩ <;> rcases hb with rfl | rfl | ⟨hb, hbs⟩
      · exact absurd rfl hab
      · exact hAB
      · exact (hdisj b hb hbs).mono_left hAs
      · exact hAB.symm
      · exact absurd rfl hab
      · exact (hdisj b hb hbs).mono_left hBs
      · exact ((hdisj a ha has).mono_left hAs).symm
      · exact ((hdisj a ha has).mono_left hBs).symm
      · exact h2 ha hb hab
    · rw [← h3]
      ext z
      simp only [Finset.coe_insert, Finset.coe_erase, Set.sUnion_insert, Set.mem_union,
        Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
      constructor
      · rintro (h | h | ⟨t, ⟨ht, _⟩, hz⟩)
        · exact ⟨s, hs, hAs h⟩
        · exact ⟨s, hs, hBs h⟩
        · exact ⟨t, ht, hz⟩
      · rintro ⟨t, ht, hz⟩
        by_cases hts : t = s
        · subst hts
          rw [← hABu] at hz
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨t, ⟨ht, hts⟩, hz⟩)
    · exact ⟨A, Finset.mem_insert_self _ _, hA⟩

end OMA.P207083

open OMA.P207083 in
theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  intro n X Y P hXi hXc hYc hXY hP hPd hPu
  classical
  let Q0 : Finset (Set (Fin 2 → ℝ)) :=
    (Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).image (fun i => X ∩ P i)
  have hmem : ∀ t, t ∈ Q0 ↔ ∃ i, (X ∩ P i).Nonempty ∧ X ∩ P i = t := by
    intro t; simp [Q0]
  have hcard : Q0.card ≤ n := by
    calc Q0.card ≤ (Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).card :=
          Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hcov : ∀ z ∈ X, ∃ i, z ∈ P i := by
    intro z hz
    have : z ∈ ⋃ i, P i := hPu ▸ hXY hz
    simpa using this
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := grow X P (n - Q0.card) Q0 (by omega)
    (by
      intro t ht
      obtain ⟨i, hne, rfl⟩ := (hmem t).mp ht
      exact ⟨hne, hXc.inter (hP i).2, i, Set.inter_subset_right⟩)
    (by
      intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := (hmem a).mp ha
      obtain ⟨j, _, rfl⟩ := (hmem b).mp hb
      have hij : i ≠ j := by rintro rfl; exact hab rfl
      exact ((hPd hij).mono_left Set.inter_subset_right).mono_right Set.inter_subset_right)
    (by
      ext z
      simp only [Set.mem_sUnion, Finset.mem_coe]
      constructor
      · rintro ⟨t, ht, hz⟩
        obtain ⟨i, _, rfl⟩ := (hmem t).mp ht
        exact hz.1
      · intro hz
        obtain ⟨i, hi⟩ := hcov z hz
        exact ⟨X ∩ P i, (hmem _).mpr ⟨i, ⟨z, hz, hi⟩, rfl⟩, hz, hi⟩)
    (by
      by_contra hcon
      push Not at hcon
      apply hXi
      have : X = ⋃ i, X ∩ P i := by
        ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hz => (hcov z hz).imp fun i hi => ⟨hz, hi⟩, fun ⟨i, hz, _⟩ => hz⟩
      rw [this]
      refine Set.finite_iUnion fun i => ?_
      by_cases hne : (X ∩ P i).Nonempty
      · exact (hcon _ ((hmem _).mpr ⟨i, hne, rfl⟩)).finite
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty)
  exact ⟨Q, hQ1, hQ2, hQ3, hQ4⟩
