import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2

-- Credit: @dogaozden

open OMA.S_opg_caccetta_haggkvist_conjecture in
theorem OMA.R_opg_caccetta_haggkvist_conjecture_R2.H1_holds :
    OMA.R_opg_caccetta_haggkvist_conjecture_R2.H1 := by
  intro V _ _ G _ r hr hl hd hn
  classical
  obtain ⟨n, hndef⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hndef ▸ Fintype.card_pos
  rw [hndef] at hn ⊢
  -- every outdegree is at most `n - 1`
  have hout : ∀ v, outdegree G v ≤ n - 1 := by
    intro v
    have hsub : (Finset.univ.filter (fun w => G.Adj v w)) ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.2 ⟨fun h => hl v (h ▸ hw), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hndef] at this
    exact this
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hrn : r < n := by have := hd v0; have := hout v0; omega
  -- a pair of opposite arcs
  have hpair : ∃ u v, G.Adj u v ∧ G.Adj v u := by
    by_contra hno
    push_neg at hno
    let A := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => G.Adj p.1 p.2)
    have hA : A.card = ∑ u, outdegree G u := by
      simp only [A, outdegree, Finset.card_filter, Finset.sum_product]
    have hAr : n * r ≤ A.card := by
      rw [hA]
      have := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset V)) => hd u)
      simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, hndef] using this
    let B := A.image Prod.swap
    have hB : B.card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hpB
      simp only [A, Finset.mem_filter] at hpA hq
      have : p.2 = q.1 ∧ p.1 = q.2 := by rw [← hqp]; exact ⟨rfl, rfl⟩
      exact hno p.1 p.2 hpA.2 (by rw [this.1, this.2]; exact hq.2)
    have hsub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · simp only [A, Finset.mem_filter] at hp
        exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h => hl p.1 (h ▸ hp.2)⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        simp only [A, Finset.mem_filter] at hq
        exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h => by
            have h' : q.2 = q.1 := by simpa using h
            have h2 := hq.2
            rw [h'] at h2
            exact hl _ h2⟩
    have hc0 := Finset.card_le_card hsub
    have hc : A.card + A.card ≤ n * n - n := by
      rw [Finset.card_union_of_disjoint hdisj, hB, Finset.offDiag_card, Finset.card_univ,
        hndef] at hc0
      exact hc0
    have hsq : n * n ≤ 2 * (n * r) := by
      have := Nat.mul_le_mul_left n hn
      calc n * n ≤ n * (2 * r) := this
        _ = 2 * (n * r) := by ring
    have hle : n ≤ n * n := Nat.le_mul_self n
    have hAr' : ((n : ℤ) * r) ≤ (A.card : ℤ) := by exact_mod_cast hAr
    have hsq' : ((n : ℤ) * n) ≤ 2 * ((n : ℤ) * r) := by exact_mod_cast hsq
    have hc' : (A.card : ℤ) + A.card ≤ (n : ℤ) * n - n := by
      have := hc
      zify [hle] at this
      exact this
    have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    linarith
  obtain ⟨u, v, huv, hvu⟩ := hpair
  have hne : u ≠ v := fun h => hl u (h ▸ huv)
  refine ⟨2, ?_, le_refl 2, ![u, v], ?_, ?_⟩
  · have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    have h1 : (1 : ℚ) < (n : ℚ) / r := by
      rw [one_lt_div hrq]; exact_mod_cast hrn
    have := (Nat.lt_ceil (a := (n : ℚ) / r) (n := 1)).2 (by exact_mod_cast h1)
    omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    have r0 : finRotate 2 0 = 1 := by decide
    have r1 : finRotate 2 1 = 0 := by decide
    fin_cases i
    · simp only [Fin.zero_eta, r0]; simpa using huv
    · simp only [Fin.mk_one, r1]; simpa using hvu
