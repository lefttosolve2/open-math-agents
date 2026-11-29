import OMAStatements.S_mo_366212

-- Credit: @Oceanswave
/-! Direct refutation of `mo-366212`: in `R⟦X⟧` over `R = MvPolynomial ℕ ℤ`, the ideal `A` of
series annihilated by setting some finite set of variables `Y_i` to `0` is prime (since `R⟦X⟧` is
a domain) and excludes `X`, yet `C (Y_i) ∈ A` for every `i` while `∑ C (Y_i) X^i ∉ A`. -/

open OMA.S_mo_366212

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366212.main) := by
  classical
  intro h
  let R := MvPolynomial ℕ ℤ
  let kill (F : Finset ℕ) : R →+* R :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∈ F then 0 else MvPolynomial.X i)
  have hkill_union : ∀ F₁ F₂ : Finset ℕ, kill (F₁ ∪ F₂) = (kill F₂).comp (kill F₁) := by
    intro F₁ F₂
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [kill]
    · intro i
      by_cases h1 : i ∈ F₁
      · simp [kill, h1, MvPolynomial.eval₂Hom_X']
      · by_cases h2 : i ∈ F₂
        · simp only [kill, RingHom.comp_apply, Finset.mem_union, h1, h2, or_true, ↓reduceIte, MvPolynomial.eval₂Hom_X']
          rw [MvPolynomial.eval₂Hom_X', if_pos h2]
        · simp only [kill, RingHom.comp_apply, Finset.mem_union, h1, h2, or_self, ↓reduceIte, MvPolynomial.eval₂Hom_X']
          rw [MvPolynomial.eval₂Hom_X', if_neg h2]
  let Φ (F : Finset ℕ) : PowerSeries R →+* PowerSeries R := PowerSeries.map (kill F)
  have hΦ_union : ∀ F₁ F₂ : Finset ℕ, Φ (F₁ ∪ F₂) = (Φ F₂).comp (Φ F₁) := fun F₁ F₂ => by
    simp only [Φ, hkill_union, PowerSeries.map_comp]
  let A : Ideal (PowerSeries R) :=
    { carrier := {g | ∃ F : Finset ℕ, Φ F g = 0}
      zero_mem' := ⟨∅, map_zero _⟩
      add_mem' := by
        rintro g₁ g₂ ⟨F₁, h₁⟩ ⟨F₂, h₂⟩
        have ha : Φ (F₁ ∪ F₂) g₁ = 0 := by rw [hΦ_union, RingHom.comp_apply, h₁, map_zero]
        have hb : Φ (F₁ ∪ F₂) g₂ = 0 := by
          rw [Finset.union_comm, hΦ_union, RingHom.comp_apply, h₂, map_zero]
        exact ⟨F₁ ∪ F₂, by rw [map_add, ha, hb, add_zero]⟩
      smul_mem' := by
        rintro c g ⟨F, hg⟩
        exact ⟨F, by rw [smul_eq_mul, map_mul, hg, mul_zero]⟩ }
  have hA_prime : A.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : PowerSeries R) ∈ A := htop.symm ▸ Submodule.mem_top
      obtain ⟨F, hF⟩ := h1
      rw [map_one] at hF
      exact one_ne_zero hF
    · rintro g₁ g₂ ⟨F, hF⟩
      rw [map_mul] at hF
      rcases mul_eq_zero.mp hF with h1 | h2
      · exact Or.inl ⟨F, h1⟩
      · exact Or.inr ⟨F, h2⟩
  have hX_not : (PowerSeries.X : PowerSeries R) ∉ A := by
    rintro ⟨F, hF⟩
    dsimp only [Φ] at hF
    rw [PowerSeries.map_X] at hF
    exact PowerSeries.X_ne_zero hF
  let f : ℕ → PowerSeries R := fun i => PowerSeries.C (MvPolynomial.X i)
  have hf_mem : ∀ i, f i ∈ A := fun i =>
    ⟨{i}, by
      dsimp only [Φ, f]
      rw [PowerSeries.map_C]
      have hk : kill {i} (MvPolynomial.X i) = 0 := by
        dsimp only [kill]
        rw [MvPolynomial.eval₂Hom_X', if_pos (Finset.mem_singleton_self i)]
      rw [hk, map_zero]⟩
  obtain ⟨F, hF⟩ := h R A hA_prime hX_not f hf_mem
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
  have hcoeff : PowerSeries.coeff n (Φ F (seriesSum f)) = 0 := by rw [hF, map_zero]
  dsimp only [Φ] at hcoeff
  rw [PowerSeries.coeff_map] at hcoeff
  have hsum : PowerSeries.coeff n (seriesSum f) = MvPolynomial.X n := by
    simp only [seriesSum, PowerSeries.coeff_mk, f, PowerSeries.coeff_C]
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, if_pos rfl]
    · intro i hi hne
      have hsub : n - i ≠ 0 := by
        rw [Finset.mem_range] at hi
        omega
      rw [if_neg hsub]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  rw [hsum] at hcoeff
  have hval : kill F (MvPolynomial.X n) = MvPolynomial.X n := by
    dsimp only [kill]
    rw [MvPolynomial.eval₂Hom_X', if_neg hn]
  rw [hval] at hcoeff
  exact MvPolynomial.X_ne_zero n hcoeff
