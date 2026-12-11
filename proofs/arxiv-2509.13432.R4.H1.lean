import OMAReductions.R_arxiv_2509_13432_R4

-- Problem: arxiv-2509.13432.R4.H1 (1-factorization of vertex-transitive 2-regular digraphs)
-- Credit: @vidyakin

open Finset

theorem OMA.solution : OMA.R_arxiv_2509_13432_R4.H1 := by
  intro n hn edge _ _ hvt hout
  classical
  let outN : Fin n → Finset (Fin n) := fun v => univ.filter (fun u => edge v u)
  let inN : Fin n → Finset (Fin n) := fun u => univ.filter (fun v => edge v u)
  have hout_card : ∀ v : Fin n, (outN v).card = 2 := by
    intro v
    have hset : (outN v : Set (Fin n)) = {u | edge v u} := by
      ext u; simp [outN]
    rw [← Set.ncard_coe_finset, hset]
    exact hout v
  have hin_eq : ∀ x y : Fin n, (inN x).card = (inN y).card := by
    intro x y
    obtain ⟨σ, hxy, hσ⟩ := hvt x y
    have hmap : inN y = (inN x).map σ.toEmbedding := by
      ext v
      simp only [inN, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hv
        refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
        rw [← hσ (σ.symm v) x, σ.apply_symm_apply v, hxy]
        exact hv
      · rintro ⟨w, hw, rfl⟩
        rw [← hxy, hσ]
        exact hw
    rw [hmap, card_map]
  have hsum_out : ∀ S : Finset (Fin n),
      ∑ v ∈ S, (outN v).card = ∑ v ∈ S, ∑ u : Fin n, if edge v u then 1 else 0 := by
    intro S
    refine sum_congr rfl fun v _ => ?_
    dsimp [outN]
    rw [Finset.card_filter]
  have hsum_in : ∀ T : Finset (Fin n),
      ∑ u ∈ T, (inN u).card = ∑ u ∈ T, ∑ v : Fin n, if edge v u then 1 else 0 := by
    intro T
    refine sum_congr rfl fun u _ => ?_
    dsimp [inN]
    rw [Finset.card_filter]
  have hin_card : ∀ u : Fin n, (inN u).card = 2 := by
    let u0 : Fin n := ⟨0, hn⟩
    have htot : ∑ v : Fin n, (outN v).card = ∑ u : Fin n, (inN u).card := by
      rw [hsum_out, hsum_in, Finset.sum_comm]
    have hlhs : ∑ v : Fin n, (outN v).card = n * 2 := by
      simp [hout_card]
    have hrhs : ∑ u : Fin n, (inN u).card = n * (inN u0).card := by
      have hcon : ∀ u ∈ (univ : Finset (Fin n)), (inN u).card = (inN u0).card :=
        fun u _ => hin_eq u u0
      rw [sum_congr rfl hcon]
      simp
    have hu0 : (inN u0).card = 2 := by
      have : n * 2 = n * (inN u0).card := hlhs.symm.trans (htot.trans hrhs)
      exact (Nat.mul_left_cancel hn this).symm
    intro u
    rw [hin_eq u u0, hu0]
  have hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion outN).card := by
    intro S
    have h1 : 2 * S.card = ∑ v ∈ S, (outN v).card := by
      simp [hout_card, mul_comm]
    have h2 : ∑ v ∈ S, (outN v).card =
        ∑ v ∈ S, ∑ u ∈ S.biUnion outN, if edge v u then 1 else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [outN, mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun h => ⟨⟨v, hv, h⟩, h⟩, fun h => h.2⟩
    have h3 : ∑ v ∈ S, ∑ u ∈ S.biUnion outN, (if edge v u then 1 else 0) ≤
        ∑ u ∈ S.biUnion outN, (inN u).card := by
      rw [Finset.sum_comm, hsum_in]
      refine sum_le_sum fun u _ => ?_
      exact Finset.sum_le_univ_sum_of_nonneg (fun v => by split_ifs <;> omega)
    have h4 : ∑ u ∈ S.biUnion outN, (inN u).card = 2 * (S.biUnion outN).card := by
      simp [hin_card, mul_comm]
    omega
  obtain ⟨f0, hf0_inj, hf0_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective outN).mp hhall
  let F0 : Equiv.Perm (Fin n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp hf0_inj)
  have hF0_edge : ∀ v : Fin n, edge v (F0 v) := by
    intro v
    have h := hf0_mem v
    simp only [outN, mem_filter, mem_univ, true_and] at h
    exact h
  have hrem : ∀ v : Fin n, ∃ u : Fin n, (outN v).erase (F0 v) = {u} := by
    intro v
    apply Finset.card_eq_one.mp
    rw [Finset.card_erase_of_mem, hout_card]
    simp [outN, hF0_edge v]
  choose f1 hf1 using hrem
  have hf1_edge : ∀ v : Fin n, edge v (f1 v) := by
    intro v
    have h : f1 v ∈ (outN v).erase (F0 v) := by rw [hf1 v]; simp
    exact (mem_filter.mp (mem_erase.mp h).2).2
  have hf1_ne : ∀ v : Fin n, f1 v ≠ F0 v := by
    intro v
    have h : f1 v ∈ (outN v).erase (F0 v) := by rw [hf1 v]; simp
    exact (mem_erase.mp h).1
  have hf1_inj : Function.Injective f1 := by
    intro v1 v2 h12
    by_contra hne
    let u := f1 v1
    let v3 := F0.symm u
    have hv1 : v1 ∈ inN u := mem_filter.mpr ⟨mem_univ _, hf1_edge v1⟩
    have hv2 : v2 ∈ inN u := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp [u]
      rw [h12]
      exact hf1_edge v2
    have hv3 : v3 ∈ inN u := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [v3] using hF0_edge v3
    have h13 : v1 ≠ v3 := by
      intro h
      have : F0 v1 = u := by rw [h]; simp [v3]
      exact hf1_ne v1 this.symm
    have h23 : v2 ≠ v3 := by
      intro h
      have : F0 v2 = u := by rw [h]; simp [v3]
      exact hf1_ne v2 (h12.symm.trans this.symm)
    have hsub : ({v1, v2, v3} : Finset (Fin n)) ⊆ inN u := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({v1, v2, v3} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h23]
      · simp [hne, h13]
    have hle := card_le_card hsub
    rw [hcard3, hin_card u] at hle
    omega
  let F1 : Equiv.Perm (Fin n) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
  refine ⟨fun i => if i = 0 then F0 else F1, ?_, ?_⟩
  · intro v i
    fin_cases i
    · simpa using hF0_edge v
    · simpa [F1] using hf1_edge v
  · intro v u hvu
    by_cases hu0 : u = F0 v
    · refine ⟨0, by simp [hu0], ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exfalso
        have : f1 v = F0 v := by simpa [F1, hu0] using hi
        exact hf1_ne v this
    · have hu1 : u = f1 v := by
        have hmem : u ∈ (outN v).erase (F0 v) :=
          mem_erase.mpr ⟨hu0, mem_filter.mpr ⟨mem_univ _, hvu⟩⟩
        rw [hf1 v, mem_singleton] at hmem
        exact hmem
      refine ⟨1, by simp [F1, hu1], ?_⟩
      intro i hi
      fin_cases i
      · exact absurd (by simpa using hi.symm) hu0
      · rfl
