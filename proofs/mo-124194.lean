import OMAStatements.S_mo_124194

namespace OMA.S_mo_124194_Disproof

/-- Adjacency relation for the disjoint union of C_5 on {0,1,2,3,4} and an isolated vertex 5. -/
private abbrev c5k1Adj (u v : Fin 6) : Prop :=
  (u.val < 5 ∧ v.val < 5) ∧
    ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)

private abbrev G : SimpleGraph (Fin 6) where
  Adj := c5k1Adj
  symm := ⟨fun _ _ h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨⟨hu, _⟩, h | h⟩ <;> omega⟩

private lemma adj_01 : G.Adj 0 1 := by
  refine ⟨⟨by decide, by decide⟩, Or.inl (by decide)⟩

private lemma adj_12 : G.Adj 1 2 := by
  refine ⟨⟨by decide, by decide⟩, Or.inl (by decide)⟩

private lemma adj_23 : G.Adj 2 3 := by
  refine ⟨⟨by decide, by decide⟩, Or.inl (by decide)⟩

private lemma adj_34 : G.Adj 3 4 := by
  refine ⟨⟨by decide, by decide⟩, Or.inl (by decide)⟩

private lemma adj_04 : G.Adj 0 4 := by
  refine ⟨⟨by decide, by decide⟩, Or.inr (by decide)⟩

private lemma card_le_three_of_subset_triple {S : Finset (Fin 6)} {a b c : Fin 6}
    (hsub : S ⊆ {a, b, c}) : S.card ≤ 3 := by
  calc S.card ≤ ({a, b, c} : Finset (Fin 6)).card := Finset.card_le_card hsub
    _ ≤ 3 := by
      have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin 6))
      have h2 := Finset.card_insert_le b ({c} : Finset (Fin 6))
      simp at h1 h2 ⊢
      omega

private lemma indep_card_le_three (S : Finset (Fin 6)) (hS : OMA.S_mo_124194.Indep G S) :
    S.card ≤ 3 := by
  by_cases h0 : (0 : Fin 6) ∈ S
  · have h1 : (1 : Fin 6) ∉ S := fun h => hS 0 h0 1 h adj_01
    have h4 : (4 : Fin 6) ∉ S := fun h => hS 0 h0 4 h adj_04
    by_cases h2 : (2 : Fin 6) ∈ S
    · have h3 : (3 : Fin 6) ∉ S := fun h => hS 2 h2 3 h adj_23
      apply card_le_three_of_subset_triple (a := 0) (b := 2) (c := 5)
      intro x hx
      fin_cases x <;> simp_all
    · apply card_le_three_of_subset_triple (a := 0) (b := 3) (c := 5)
      intro x hx
      fin_cases x <;> simp_all
  · by_cases h1 : (1 : Fin 6) ∈ S
    · have h2 : (2 : Fin 6) ∉ S := fun h => hS 1 h1 2 h adj_12
      by_cases h3 : (3 : Fin 6) ∈ S
      · have h4 : (4 : Fin 6) ∉ S := fun h => hS 3 h3 4 h adj_34
        apply card_le_three_of_subset_triple (a := 1) (b := 3) (c := 5)
        intro x hx
        fin_cases x <;> simp_all
      · apply card_le_three_of_subset_triple (a := 1) (b := 4) (c := 5)
        intro x hx
        fin_cases x <;> simp_all
    · by_cases h3 : (3 : Fin 6) ∈ S
      · have h4 : (4 : Fin 6) ∉ S := fun h => hS 3 h3 4 h adj_34
        apply card_le_three_of_subset_triple (a := 2) (b := 3) (c := 5)
        intro x hx
        fin_cases x <;> simp_all
      · apply card_le_three_of_subset_triple (a := 2) (b := 4) (c := 5)
        intro x hx
        fin_cases x <;> simp_all

private lemma clique_card_le_two (K : Finset (Fin 6))
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : K.card ≤ 2 := by
  by_contra hgt
  have hlt : 2 < K.card := Nat.lt_of_not_ge hgt
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have h1 := hK a ha b hb hab
  have h2 := hK b hb c hc hbc
  have h3 := hK a ha c hc hac
  rcases h1 with ⟨⟨ha5, hb5⟩, h1 | h1⟩ <;>
    rcases h2 with ⟨⟨_, hc5⟩, h2 | h2⟩ <;>
    rcases h3 with ⟨_, h3 | h3⟩ <;>
    omega

private lemma exists_indep_three_disjoint_edge (u v : Fin 6) (huv : G.Adj u v) :
    ∃ S : Finset (Fin 6), Disjoint S {u, v} ∧ OMA.S_mo_124194.Indep G S ∧ S.card = 3 := by
  have helper : ∀ x y : Fin 6, x.val < 5 → y.val < 5 → (x.val + 1) % 5 = y.val →
      ∃ S : Finset (Fin 6), Disjoint S {x, y} ∧ OMA.S_mo_124194.Indep G S ∧ S.card = 3 := by
    intro x y hx hy hxy
    let a : Fin 6 := ⟨(x.val + 2) % 5, by omega⟩
    let b : Fin 6 := ⟨(x.val + 4) % 5, by omega⟩
    let c : Fin 6 := 5
    refine ⟨{a, b, c}, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hmem
      rcases hz with rfl | rfl | rfl <;> rcases hmem with h | h <;>
        have hval := congrArg Fin.val h <;>
        dsimp [a, b, c] at hval <;> omega
    · intro p hp q hq hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        rcases hadj with ⟨⟨hp5, hq5⟩, h1 | h1⟩ <;>
        dsimp [a, b, c] at hp5 hq5 h1 <;> omega
    · have hab : a ≠ b := by
        intro h; have hval := congrArg Fin.val h; dsimp [a, b] at hval; omega
      have hac : a ≠ c := by
        intro h; have hval := congrArg Fin.val h; dsimp [a, c] at hval; omega
      have hbc : b ≠ c := by
        intro h; have hval := congrArg Fin.val h; dsimp [b, c] at hval; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
  rcases huv with ⟨⟨hu, hv⟩, h | h⟩
  · exact helper u v hu hv h
  · obtain ⟨S, hdisj, hind, hcard⟩ := helper v u hv hu h
    refine ⟨S, ?_, hind, hcard⟩
    simpa [Finset.pair_comm] using hdisj

end OMA.S_mo_124194_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124194.main) := by
  intro hmain
  obtain ⟨m, hm1, hm3, I, K, _hdisj, hIcard, hKcard, _hIind, hKclq, hrem⟩ :=
    hmain 3 (by decide) OMA.S_mo_124194_Disproof.G OMA.S_mo_124194_Disproof.indep_card_le_three
  have hKle2 := OMA.S_mo_124194_Disproof.clique_card_le_two K hKclq
  have hm_eq : m = 1 := by omega
  subst hm_eq
  have hIempty : I = ∅ := Finset.card_eq_zero.mp hIcard
  subst hIempty
  rw [Finset.empty_union] at hrem
  obtain ⟨u, v, huv_ne, hKpair⟩ := Finset.card_eq_two.mp hKcard
  subst hKpair
  have huv : OMA.S_mo_124194_Disproof.G.Adj u v :=
    hKclq u (by simp) v (by simp) huv_ne
  obtain ⟨S, hSdisj, hSind, hScard⟩ :=
    OMA.S_mo_124194_Disproof.exists_indep_three_disjoint_edge u v huv
  have hle := hrem S hSdisj hSind
  omega
