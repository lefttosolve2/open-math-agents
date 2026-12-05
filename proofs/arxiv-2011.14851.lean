import OMAStatements.S_arxiv_2011_14851

namespace OMA.P_arxiv_2011_14851

open OMA.S_arxiv_2011_14851 MeasureTheory Set

theorem solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  -- The diagonal set where two distinct coordinates are equal has volume 0
  let diag : Set (Fin (n + 1) → ℝ) :=
    ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≠ j), {f | f i = f j}
  have hdiag_null : volume diag = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    let S : Submodule ℝ (Fin (n + 1) → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j)
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∈ S := by rw [htop]; trivial
      simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero, one_ne_zero] at hmem
    have hset : {f : Fin (n + 1) → ℝ | f i = f j} = (S : Set (Fin (n + 1) → ℝ)) := by
      ext f
      simp [S, sub_eq_zero]
    rw [hset]
    exact Measure.addHaar_submodule volume S hS_ne_top
  have hdiag_ae : ∀ᵐ times : Fin (n + 1) → ℝ ∂volume.restrict (Set.univ.pi fun _ => Set.Icc 0 1),
      times ∉ diag := by
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hdiag_null)) bot_le
  filter_upwards [hdiag_ae] with times hnotdiag
  have hinj : Function.Injective times := by
    intro i j hij
    by_contra hne
    exact hnotdiag (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, hij⟩⟩⟩)
  -- At most one permutation σ makes times ∘ σ monotone
  have huniq : ∀ σ τ : Equiv.Perm (Fin (n + 1)),
      Monotone (times ∘ σ) → Monotone (times ∘ τ) → σ = τ := by
    intro σ τ hσ hτ
    have hσ_s : StrictMono (times ∘ σ) := hσ.strictMono_of_injective (hinj.comp σ.injective)
    have hτ_s : StrictMono (times ∘ τ) := hτ.strictMono_of_injective (hinj.comp τ.injective)
    have hperm : ∀ k : Fin (n + 1), σ k = τ k := by
      intro k
      -- Use card of elements strictly less than (times (σ k))
      have hcard_σ : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (σ k)).card = k.val := by
        have hbij : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (σ k)).card =
            (Finset.univ.filter fun i : Fin (n + 1) => times (σ i) < times (σ k)).card := by
          refine Finset.card_bij (fun m _ => σ.symm m) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            simpa using hm
          · intro m₁ _ m₂ _ h; exact σ.symm.injective h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨σ i, by simp [hi], by simp⟩
        rw [hbij]
        have hlt : (Finset.univ.filter fun i : Fin (n + 1) => times (σ i) < times (σ k)) =
            Finset.univ.filter fun i : Fin (n + 1) => i < k := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hσ_s.lt_iff_lt
        rw [hlt]
        have hcard : (Finset.univ.filter fun i : Fin (n + 1) => i < k).card = k.val := by
          have : (Finset.univ.filter fun i : Fin (n + 1) => i < k) = Finset.Iio k := by
            ext i; simp
          rw [this, Fin.card_Iio]
        exact hcard
      have hcard_τ : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (τ k)).card = k.val := by
        have hbij : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (τ k)).card =
            (Finset.univ.filter fun i : Fin (n + 1) => times (τ i) < times (τ k)).card := by
          refine Finset.card_bij (fun m _ => τ.symm m) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            simpa using hm
          · intro m₁ _ m₂ _ h; exact τ.symm.injective h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨τ i, by simp [hi], by simp⟩
        rw [hbij]
        have hlt : (Finset.univ.filter fun i : Fin (n + 1) => times (τ i) < times (τ k)) =
            Finset.univ.filter fun i : Fin (n + 1) => i < k := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hτ_s.lt_iff_lt
        rw [hlt]
        have : (Finset.univ.filter fun i : Fin (n + 1) => i < k) = Finset.Iio k := by
          ext i; simp
        rw [this, Fin.card_Iio]
      -- If times (σ k) ≠ times (τ k), one has strictly larger filter card
      apply hinj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hss : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (σ k)) ⊂
            (Finset.univ.filter fun m : Fin (n + 1) => times m < times (τ k)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun m hm => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact lt_trans hm hlt
          · have hmem : σ k ∈ Finset.univ.filter fun m : Fin (n + 1) => times m < times (τ k) := by
              simp [hlt]
            rw [← heq] at hmem
            simp at hmem
        have := Finset.card_lt_card hss
        omega
      · have hss : (Finset.univ.filter fun m : Fin (n + 1) => times m < times (τ k)) ⊂
            (Finset.univ.filter fun m : Fin (n + 1) => times m < times (σ k)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun m hm => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact lt_trans hm hgt
          · have hmem : τ k ∈ Finset.univ.filter fun m : Fin (n + 1) => times m < times (σ k) := by
              simp [hgt]
            rw [← heq] at hmem
            simp at hmem
        have := Finset.card_lt_card hss
        omega
    exact Equiv.ext hperm
  -- Now at most one term is nonzero
  by_cases hex : ∃ σ : Equiv.Perm (Fin (n + 1)), orderedTerm a x₀ t times σ ≠ 0
  · obtain ⟨σ₀, hσ₀⟩ := hex
    have hmon₀ : Monotone (times ∘ σ₀) := by
      by_contra hnm
      apply hσ₀
      simp [orderedTerm, hnm]
    have hzero : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ≠ σ₀ → orderedTerm a x₀ t times σ = 0 := by
      intro σ hne
      by_contra hnz
      have hmon : Monotone (times ∘ σ) := by
        by_contra hnm
        exact hnz (by simp [orderedTerm, hnm])
      exact hne (huniq σ σ₀ hmon hmon₀)
    rw [Finset.sum_eq_single σ₀ (fun σ _ hne => hzero σ hne) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single σ₀ (fun σ _ hne => by rw [hzero σ hne, zero_pow (by norm_num)])
      (fun h => (h (Finset.mem_univ _)).elim)]
  · push Not at hex
    simp [hex]

end OMA.P_arxiv_2011_14851

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main :=
  OMA.P_arxiv_2011_14851.solution
