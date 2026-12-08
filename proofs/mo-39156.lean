import OMAStatements.S_mo_39156

open OMA.S_mo_39156

noncomputable section

open Polynomial

def pol {F : Type} [Field F] (l : ℕ) (c : Fin l → F) : F[X] :=
  ∑ i : Fin l, C (c i) * X ^ (i : ℕ)

lemma pol_coeff {F : Type} [Field F] (l : ℕ) (c : Fin l → F) (i : Fin l) :
    (pol l c).coeff (i : ℕ) = c i := by
  unfold pol
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

lemma pol_degree {F : Type} [Field F] (l : ℕ) (c : Fin l → F) :
    (pol l c).degree < l := by
  unfold pol
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast i.2

def graph {F : Type} [Field F] [Fintype F] [DecidableEq F] (l : ℕ) (c : Fin l → F) : Finset (F × F) :=
  Finset.univ.image (fun x : F => (x, (pol l c).eval x))

lemma graph_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (l : ℕ) (c : Fin l → F) :
    (graph l c).card = Fintype.card F := by
  unfold graph
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_univ]

lemma graph_inter {F : Type} [Field F] [Fintype F] [DecidableEq F] (l : ℕ) (c d : Fin l → F)
    (h : c ≠ d) : (graph l c ∩ graph l d).card < l := by
  have hne : pol l c - pol l d ≠ 0 := by
    intro h0
    apply h
    funext i
    have := congrArg (fun p => p.coeff (i : ℕ)) h0
    simp only [coeff_sub, pol_coeff, coeff_zero] at this
    exact sub_eq_zero.mp this
  have hdeg : (pol l c - pol l d).degree < l :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (pol_degree l c) (pol_degree l d))
  have hnat : (pol l c - pol l d).natDegree < l := by
    exact (natDegree_lt_iff_degree_lt hne).mpr hdeg
  have hsub : graph l c ∩ graph l d ⊆
      ((pol l c - pol l d).roots.toFinset).image (fun x : F => (x, (pol l c).eval x)) := by
    intro p hp
    rw [Finset.mem_inter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    unfold graph at hp1 hp2
    rw [Finset.mem_image] at hp1 hp2 ⊢
    obtain ⟨x, _, rfl⟩ := hp1
    obtain ⟨y, _, hy⟩ := hp2
    have hxy : y = x := (Prod.mk.inj hy).1
    subst hxy
    have hv : (pol l d).eval y = (pol l c).eval y := (Prod.mk.inj hy).2
    refine ⟨y, ?_, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, hv, sub_self]
  calc (graph l c ∩ graph l d).card
      ≤ (((pol l c - pol l d).roots.toFinset).image (fun x : F => (x, (pol l c).eval x))).card :=
        Finset.card_le_card hsub
    _ ≤ (pol l c - pol l d).roots.toFinset.card := Finset.card_image_le
    _ ≤ (pol l c - pol l d).roots.card := Multiset.toFinset_card_le _
    _ ≤ (pol l c - pol l d).natDegree := card_roots' _
    _ < l := hnat

lemma graph_inj {F : Type} [Field F] [Fintype F] [DecidableEq F] (l : ℕ)
    (hlq : l ≤ Fintype.card F) : Function.Injective (graph (F := F) l) := by
  intro c d hcd
  by_contra h
  have := graph_inter l c d h
  rw [← hcd, Finset.inter_self, graph_card] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro F _ _ _ l hl hlq
  refine ⟨⟨Finset.univ.image (graph (F := F) l), ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ (graph_inj l hlq), Finset.card_univ]
    simp
  · intro A hA
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
    exact graph_card l c
  · intro A hA B hB hAB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hB
    exact graph_inter l c d (fun h => hAB (by rw [h]))
  · intro 𝓕 hk hint
    have hdisj : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ≠ B →
        Disjoint (Finset.powersetCard l A) (Finset.powersetCard l B) := by
      intro A hA B hB hAB
      rw [Finset.disjoint_left]
      intro S hSA hSB
      rw [Finset.mem_powersetCard] at hSA hSB
      have h1 : S ⊆ A ∩ B := Finset.subset_inter hSA.1 hSB.1
      have h2 := Finset.card_le_card h1
      have h3 := hint A hA B hB hAB
      omega
    have hcard : (𝓕.biUnion (fun A => Finset.powersetCard l A)).card = 𝓕.card * (Fintype.card F).choose l := by
      rw [Finset.card_biUnion hdisj]
      rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card F).choose l)]
      · simp
      · intro A hA
        rw [Finset.card_powersetCard, hk A hA]
    rw [← hcard]
    calc (𝓕.biUnion (fun A => Finset.powersetCard l A)).card
        ≤ (Finset.powersetCard l (Finset.univ : Finset (F × F))).card := by
          apply Finset.card_le_card
          intro S hS
          rw [Finset.mem_biUnion] at hS
          obtain ⟨A, _, hSA⟩ := hS
          rw [Finset.mem_powersetCard] at hSA ⊢
          exact ⟨Finset.subset_univ _, hSA.2⟩
      _ = ((Fintype.card F) ^ 2).choose l := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, sq]

end
