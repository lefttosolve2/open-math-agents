import OMAStatements.S_mo_414211

namespace OMA.W414211
open Finset OMA.S_mo_414211

lemma incF {a b : ℝ} : increasing false a b ↔ a ≤ b := by simp [increasing]
lemma incT {a b : ℝ} : increasing true a b ↔ a < b := by simp [increasing]

lemma mk (strict : Bool) (T : Finset ℝ) (a b c d : ℝ) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hd : d ∈ T) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : (increasing strict (b-a) (c-b) ∧ increasing strict (c-b) (d-c)) ∨
      (increasing strict (d-c) (c-b) ∧ increasing strict (c-b) (b-a))) :
    ∃ S ∈ T.powersetCard 4, monotoneFour strict S := by
  refine ⟨{a,b,c,d}, ?_, a,b,c,d,hab,hbc,hcd,rfl,h⟩
  rw [mem_powersetCard]
  refine ⟨?_, card_eq_four.mpr ⟨a,b,c,d, hab.ne, (hab.trans hbc).ne,
    (hab.trans (hbc.trans hcd)).ne, hbc.ne, (hbc.trans hcd).ne, hcd.ne, rfl⟩⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

lemma weakL (T : Finset ℝ) (lo M p1 p2 p3 p4 : ℝ) (m1 : p1 ∈ T) (m2 : p2 ∈ T) (m3 : p3 ∈ T)
    (m4 : p4 ∈ T) (mM : M ∈ T) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hlo : lo ≤ p1) (h4 : p4 ≤ (lo+M)/2) (_hlt : lo < M) :
    ∃ S ∈ T.powersetCard 4, monotoneFour false S := by
  by_cases g1 : p2-p1 ≤ p3-p2
  · exact mk false T p1 p2 p3 M m1 m2 m3 mM h12 h23 (by linarith)
      (Or.inl ⟨incF.2 g1, incF.2 (by linarith)⟩)
  by_cases g2 : p3-p2 ≤ p4-p3
  · exact mk false T p2 p3 p4 M m2 m3 m4 mM h23 h34 (by linarith)
      (Or.inl ⟨incF.2 g2, incF.2 (by linarith)⟩)
  exact mk false T p1 p2 p3 p4 m1 m2 m3 m4 h12 h23 h34
    (Or.inr ⟨incF.2 (by linarith), incF.2 (by linarith)⟩)

lemma weakR (T : Finset ℝ) (lo M q1 q2 q3 q4 : ℝ) (m1 : q1 ∈ T) (m2 : q2 ∈ T) (m3 : q3 ∈ T)
    (m4 : q4 ∈ T) (mlo : lo ∈ T) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hM : q4 ≤ M) (h1 : (lo+M)/2 ≤ q1) (_hlt : lo < M) :
    ∃ S ∈ T.powersetCard 4, monotoneFour false S := by
  by_cases g1 : q4-q3 ≤ q3-q2
  · exact mk false T lo q2 q3 q4 mlo m2 m3 m4 (by linarith) h23 h34
      (Or.inr ⟨incF.2 g1, incF.2 (by linarith)⟩)
  by_cases g2 : q3-q2 ≤ q2-q1
  · exact mk false T lo q1 q2 q3 mlo m1 m2 m3 (by linarith) h12 h23
      (Or.inr ⟨incF.2 g2, incF.2 (by linarith)⟩)
  exact mk false T q1 q2 q3 q4 m1 m2 m3 m4 h12 h23 h34
    (Or.inl ⟨incF.2 (by linarith), incF.2 (by linarith)⟩)

lemma strictL (T : Finset ℝ) (lo M p1 p2 p3 p4 p5 : ℝ) (m1 : p1 ∈ T) (m2 : p2 ∈ T) (m3 : p3 ∈ T)
    (m4 : p4 ∈ T) (m5 : p5 ∈ T) (mM : M ∈ T) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (hlo : lo ≤ p1) (h5 : p5 < (lo+M)/2) (_hlt : lo < M) :
    ∃ S ∈ T.powersetCard 4, monotoneFour true S := by
  by_cases g1 : p2-p1 < p3-p2
  · exact mk true T p1 p2 p3 M m1 m2 m3 mM h12 h23 (by linarith)
      (Or.inl ⟨incT.2 g1, incT.2 (by linarith)⟩)
  by_cases g2 : p3-p2 < p4-p3
  · exact mk true T p2 p3 p4 M m2 m3 m4 mM h23 h34 (by linarith)
      (Or.inl ⟨incT.2 g2, incT.2 (by linarith)⟩)
  by_cases g3 : p2-p1 < p4-p2
  · exact mk true T p1 p2 p4 M m1 m2 m4 mM h12 (by linarith) (by linarith)
      (Or.inl ⟨incT.2 g3, incT.2 (by linarith)⟩)
  by_cases g4 : p3-p2 < p5-p3
  · exact mk true T p2 p3 p5 M m2 m3 m5 mM h23 (by linarith) (by linarith)
      (Or.inl ⟨incT.2 g4, incT.2 (by linarith)⟩)
  exact mk true T p1 p2 p3 p4 m1 m2 m3 m4 h12 h23 h34
    (Or.inr ⟨incT.2 (by linarith), incT.2 (by linarith)⟩)

lemma strictR (T : Finset ℝ) (lo M q1 q2 q3 q4 q5 : ℝ) (m1 : q1 ∈ T) (m2 : q2 ∈ T) (m3 : q3 ∈ T)
    (m4 : q4 ∈ T) (m5 : q5 ∈ T) (mlo : lo ∈ T) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (h45 : q4 < q5) (hM : q5 ≤ M) (h1 : (lo+M)/2 < q1) (_hlt : lo < M) :
    ∃ S ∈ T.powersetCard 4, monotoneFour true S := by
  by_cases g1 : q5-q4 < q4-q3
  · exact mk true T lo q3 q4 q5 mlo m3 m4 m5 (by linarith) h34 h45
      (Or.inr ⟨incT.2 g1, incT.2 (by linarith)⟩)
  by_cases g2 : q4-q3 < q3-q2
  · exact mk true T lo q2 q3 q4 mlo m2 m3 m4 (by linarith) h23 h34
      (Or.inr ⟨incT.2 g2, incT.2 (by linarith)⟩)
  by_cases g3 : q5-q4 < q4-q2
  · exact mk true T lo q2 q4 q5 mlo m2 m4 m5 (by linarith) (by linarith) h45
      (Or.inr ⟨incT.2 g3, incT.2 (by linarith)⟩)
  by_cases g4 : q4-q3 < q3-q1
  · exact mk true T lo q1 q3 q4 mlo m1 m3 m4 (by linarith) (by linarith) h34
      (Or.inr ⟨incT.2 g4, incT.2 (by linarith)⟩)
  exact mk true T q2 q3 q4 q5 m2 m3 m4 m5 h23 h34 h45
    (Or.inl ⟨incT.2 (by linarith), incT.2 (by linarith)⟩)

lemma weakKey (T : Finset ℝ) (hT : 7 ≤ T.card) :
    ∃ S ∈ T.powersetCard 4, monotoneFour false S := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  have hlt : T.min' hne < T.max' hne := Finset.min'_lt_max'_of_card T (by omega)
  have hc := Finset.card_filter_add_card_filter_not (s := T)
    (fun x => x ≤ (T.min' hne + T.max' hne)/2)
  by_cases hL : 4 ≤ (T.filter (fun x => x ≤ (T.min' hne + T.max' hne)/2)).card
  · have h : ∀ i, _ := fun i => mem_filter.mp (orderEmbOfCardLe_mem _ hL i)
    have sm := (orderEmbOfCardLe _ hL).strictMono
    exact weakL T _ _ _ _ _ _ (h 0).1 (h 1).1 (h 2).1 (h 3).1 (T.max'_mem hne)
      (sm (by decide : (0 : Fin 4) < 1)) (sm (by decide : (1 : Fin 4) < 2))
      (sm (by decide : (2 : Fin 4) < 3)) (T.min'_le _ (h 0).1) (h 3).2 hlt
  · have hR : 4 ≤ (T.filter (fun x => ¬ x ≤ (T.min' hne + T.max' hne)/2)).card := by omega
    have h : ∀ i, _ := fun i => mem_filter.mp (orderEmbOfCardLe_mem _ hR i)
    have sm := (orderEmbOfCardLe _ hR).strictMono
    exact weakR T _ _ _ _ _ _ (h 0).1 (h 1).1 (h 2).1 (h 3).1 (T.min'_mem hne)
      (sm (by decide : (0 : Fin 4) < 1)) (sm (by decide : (1 : Fin 4) < 2))
      (sm (by decide : (2 : Fin 4) < 3)) (T.le_max' _ (h 3).1) (not_le.mp (h 0).2).le hlt

lemma strictKey (T : Finset ℝ) (hT : 11 ≤ T.card) :
    ∃ S ∈ T.powersetCard 4, monotoneFour true S := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  have hlt : T.min' hne < T.max' hne := Finset.min'_lt_max'_of_card T (by omega)
  have hc := Finset.card_filter_add_card_filter_not (s := T)
    (fun x => x < (T.min' hne + T.max' hne)/2)
  by_cases hL : 5 ≤ (T.filter (fun x => x < (T.min' hne + T.max' hne)/2)).card
  · have h : ∀ i, _ := fun i => mem_filter.mp (orderEmbOfCardLe_mem _ hL i)
    have sm := (orderEmbOfCardLe _ hL).strictMono
    exact strictL T _ _ _ _ _ _ _ (h 0).1 (h 1).1 (h 2).1 (h 3).1 (h 4).1 (T.max'_mem hne)
      (sm (by decide : (0 : Fin 5) < 1)) (sm (by decide : (1 : Fin 5) < 2))
      (sm (by decide : (2 : Fin 5) < 3)) (sm (by decide : (3 : Fin 5) < 4))
      (T.min'_le _ (h 0).1) (h 4).2 hlt
  · have he := Finset.pred_card_le_card_erase
      (s := T.filter (fun x => ¬ x < (T.min' hne + T.max' hne)/2))
      (a := (T.min' hne + T.max' hne)/2)
    have hR : 5 ≤ ((T.filter (fun x => ¬ x < (T.min' hne + T.max' hne)/2)).erase
      ((T.min' hne + T.max' hne)/2)).card := by omega
    have h : ∀ i, _ := fun i => mem_erase.mp (orderEmbOfCardLe_mem _ hR i)
    have h' : ∀ i, _ := fun i => mem_filter.mp (h i).2
    have sm := (orderEmbOfCardLe _ hR).strictMono
    exact strictR T _ _ _ _ _ _ _ (h' 0).1 (h' 1).1 (h' 2).1 (h' 3).1 (h' 4).1 (T.min'_mem hne)
      (sm (by decide : (0 : Fin 5) < 1)) (sm (by decide : (1 : Fin 5) < 2))
      (sm (by decide : (2 : Fin 5) < 3)) (sm (by decide : (3 : Fin 5) < 4))
      (T.le_max' _ (h' 4).1) (lt_of_le_of_ne (not_lt.mp (h' 0).2) (Ne.symm (h 0).1)) hlt

lemma count (strict : Bool) (k : ℕ) (hk : 4 ≤ k)
    (H : ∀ U : Finset ℝ, U.card = k → ∃ S ∈ U.powersetCard 4, monotoneFour strict S)
    (A : Finset ℝ) : A.card.choose k ≤ countFour strict A * A.card.choose (k-4) := by
  classical
  have key : ∀ F : Finset (Finset ℝ), (∀ S ∈ F, S ∈ A.powersetCard 4) →
      (∀ U ∈ A.powersetCard k, ∃ S ∈ F, S ⊆ U) →
      A.card.choose k ≤ F.card * A.card.choose (k-4) := by
    intro F hF hU
    have hsub : A.powersetCard k ⊆
        F.biUnion (fun S => (A.powersetCard k).filter (fun U => S ⊆ U)) := by
      intro U hUm
      obtain ⟨S, hS, hSU⟩ := hU U hUm
      exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hUm, hSU⟩⟩
    calc A.card.choose k = (A.powersetCard k).card := (card_powersetCard k A).symm
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le_card_mul _ _ _ (fun S hS => by
        have hS4 := mem_powersetCard.mp (hF S hS)
        rw [← card_powersetCard (k-4) A]
        apply card_le_card_of_injOn (fun U => U \ S)
        · intro U hUm
          rw [mem_coe, mem_filter, mem_powersetCard] at hUm
          rw [mem_coe, mem_powersetCard]
          refine ⟨sdiff_subset.trans hUm.1.1, ?_⟩
          have h1 := card_sdiff_add_card_eq_card hUm.2
          have h2 := hUm.1.2
          have h3 := hS4.2
          show (U \ S).card = k - 4
          omega
        · intro U1 h1 U2 h2 heq
          rw [mem_coe, mem_filter] at h1 h2
          simp only at heq
          rw [← sdiff_union_of_subset h1.2, ← sdiff_union_of_subset h2.2, heq])
  unfold countFour
  refine key _ (fun S hS => (mem_filter.mp hS).1) ?_
  intro U hUm
  have hUc := mem_powersetCard.mp hUm
  obtain ⟨S, hS, hm⟩ := H U hUc.2
  have hS' := mem_powersetCard.mp hS
  exact ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS'.1.trans hUc.1, hS'.2⟩, hm⟩, hS'.1⟩

end OMA.W414211

theorem OMA.solution : type_of% @OMA.S_mo_414211.main := by
  intro A
  exact ⟨OMA.W414211.count false 7 (by norm_num) (fun U hU => OMA.W414211.weakKey U hU.ge) A,
    OMA.W414211.count true 79 (by norm_num)
      (fun U hU => OMA.W414211.strictKey U (by omega)) A⟩
