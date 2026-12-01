import FormalConjectures.ErdosProblems.«357»

noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ) / Real.log (n : ℝ)

open Finset Filter Asymptotics in
theorem OMA.solution :
    Erdos357.erdos_357.parts.ii.littleO_version.answer = OMA.answer →
      type_of% @Erdos357.erdos_357.parts.ii.littleO_version := by
  intro h; rw [h]
  refine ((isBigO_refl (fun n : ℕ ↦ √(n : ℝ)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
      |>.congr' (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm) EventuallyEq.rfl).trans_isBigO
    (.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let c : ℤ := n - n.sqrt + 1
  let a (i : Fin n.sqrt) : ℤ := c + i.1
  have ha : StrictMono a := fun _ _ hij => by dsimp [a]; omega
  have hle : n.sqrt ≤ Erdos357.f n := by
    refine le_csSup ⟨n, ?_⟩ ⟨a, ?_, ha, ?_⟩
    · rintro _ ⟨b, hR, hM, _⟩
      have := (card_image_of_injective univ hM.injective).symm.trans_le <|
        card_le_card (image_subset_iff.2 fun i _ => mem_Icc.2 (hR ⟨i, rfl⟩) : univ.image b ⊆ Icc (1 : ℤ) n)
      simpa [Int.card_Icc] using this
    · rintro _ ⟨i, rfl⟩; have := n.sqrt_le_self; exact ⟨by dsimp [a, c]; omega, by dsimp [a, c]; omega⟩
    · intro J hJ K hK hsum
      have hlt {A B : Finset (Fin n.sqrt)} (h : A.card < B.card) : ∑ i ∈ A, a i < ∑ i ∈ B, a i := by
        have h1 := sum_le_card_nsmul A a n fun i _ => by dsimp [a, c]; omega
        have h2 := card_nsmul_le_sum B a c fun i _ => by dsimp [a]; omega
        simp only [nsmul_eq_mul] at h1 h2
        have : (A.card : ℤ) < B.card := mod_cast h
        have : (B.card : ℤ) ≤ n.sqrt := mod_cast (by simpa using B.card_le_univ : B.card ≤ n.sqrt)
        have : (n.sqrt : ℤ) * n.sqrt ≤ n := mod_cast n.sqrt_le
        nlinarith
      have hc : J.card = K.card := le_antisymm (not_lt.1 fun h => (hlt h).ne' hsum)
        (not_lt.1 fun h => (hlt h).ne hsum)
      by_contra hne
      have hs {A B : Finset (Fin n.sqrt)} (hA : (A : Set (Fin n.sqrt)).OrdConnected) (hc : A.card = B.card)
          (he : ∑ i ∈ A, a i = ∑ i ∈ B, a i) (h1 : (A \ B).Nonempty) (h2 : (B \ A).Nonempty)
          (hxy : (A \ B).min' h1 < (B \ A).min' h2) : False := by
        let y := (B \ A).min' h2
        have h1s := sum_lt_sum_of_nonempty h1 (f := a) (g := fun _ => a y) fun i hi => ha <| by
          by_contra! h
          exact (mem_sdiff.1 (min'_mem _ h2)).2
            (hA.out (mem_sdiff.1 (min'_mem _ h1)).1 (mem_sdiff.1 hi).1 ⟨hxy.le, h⟩)
        have h2s := card_nsmul_le_sum (B \ A) a (a y) fun j hj => ha.monotone (min'_le _ _ hj)
        simp only [sum_const] at h1s
        have := card_sdiff_add_card_inter A B; have := card_sdiff_add_card_inter B A
        have hA' := sum_sdiff (f := a) (inter_subset_left (s₁ := A) (s₂ := B))
        have hB' := sum_sdiff (f := a) (inter_subset_left (s₁ := B) (s₂ := A))
        simp only [sdiff_inter_self_left] at hA' hB'; rw [inter_comm B A] at *
        rw [show (A \ B).card = (B \ A).card by omega] at h1s; linarith
      have h1 : (J \ K).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hc.ge)
      have h2 : (K \ J).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hc.le).symm
      rcases lt_trichotomy ((J \ K).min' h1) ((K \ J).min' h2) with h | h | h
      · exact hs hJ hc hsum h1 h2 h
      · exact (mem_sdiff.1 (min'_mem _ h1)).2 (h ▸ (mem_sdiff.1 (min'_mem _ h2)).1)
      · exact hs hK hc.symm hsum.symm h2 h1 h
  have hsq : √(n : ℝ) < n.sqrt + 1 := (Real.sqrt_lt' (by positivity)).2 <|
    mod_cast (by simpa [sq] using n.lt_succ_sqrt : n < (n.sqrt + 1) ^ 2)
  have : (n.sqrt : ℝ) ≤ Erdos357.f n := mod_cast hle
  have : (1 : ℝ) ≤ n.sqrt := mod_cast Nat.sqrt_pos.2 hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    (by linarith : √(n : ℝ) ≤ 2 * (Erdos357.f n : ℝ))
