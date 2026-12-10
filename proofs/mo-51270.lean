import OMAStatements.S_mo_51270

open OMA.S_mo_51270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51270.main) := by
  classical
  rintro ⟨V, hc, hV⟩
  have hs (A : Set ℕ) (hA : A.Finite ∨ Aᶜ.Finite) :
      ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A := by
    have hm : A ∈ {A : Set ℕ | A.Finite ∨ Aᶜ.Finite} := hA
    rw [← hV] at hm
    exact hm
  have hsingle (i : ℕ) (x : ℝ) :
      (lp.single (E := fun _ : ℕ => ℝ) 2 i x) ∈ V := by
    obtain ⟨v, hv, he⟩ := hs {i} (Or.inl (Set.finite_singleton i))
    have hi : v i ≠ 0 := by
      have hm : i ∈ Function.support (v : ℕ → ℝ) := by rw [he]; simp
      exact hm
    have heq : lp.single (E := fun _ : ℕ => ℝ) 2 i x = (x / v i) • v := by
      apply lp.ext
      funext j
      change lp.single (E := fun _ : ℕ => ℝ) 2 i x j = (x / v i) * v j
      by_cases hj : j = i
      · subst j
        rw [lp.single_apply_self, div_mul_cancel₀ _ hi]
      · have hz : v j = 0 := by
          by_contra hn
          have hm : j ∈ Function.support (v : ℕ → ℝ) := hn
          rw [he, Set.mem_singleton_iff] at hm
          exact hj hm
        rw [lp.single_apply_ne _ _ _ hj, hz, mul_zero]
    rw [heq]
    exact V.smul_mem _ hv
  obtain ⟨v, hv, he⟩ := hs Set.univ (Or.inr (by simp))
  have hn (n : ℕ) : v n ≠ 0 := by
    have hm : n ∈ Function.support (v : ℕ → ℝ) := by rw [he]; simp
    exact hm
  let f : ℕ → ℝ := fun n => if n % 2 = 0 then v n else 0
  have hf : Memℓp f 2 := (lp.memℓp v).mono' (by
    intro i
    dsimp [f]
    split
    · exact le_rfl
    · simp)
  let w : lp (fun _ : ℕ => ℝ) 2 := ⟨f, hf⟩
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hw : w ∈ V := by
    apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num) w)
    exact Filter.Eventually.of_forall (fun s => V.sum_mem (fun i _ => hsingle i (w i)))
  have hm : Function.support (w : ℕ → ℝ) ∈
      {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} := ⟨w, hw, rfl⟩
  rw [hV] at hm
  have hEven : (Set.range (fun n : ℕ => 2 * n)).Infinite :=
    Set.infinite_range_of_injective (by intro a b h; dsimp at h; omega)
  have hOdd : (Set.range (fun n : ℕ => 2 * n + 1)).Infinite :=
    Set.infinite_range_of_injective (by intro a b h; dsimp at h; omega)
  change (Function.support (w : ℕ → ℝ)).Finite ∨
    (Function.support (w : ℕ → ℝ))ᶜ.Finite at hm
  rcases hm with h | h
  · apply hEven
    apply h.subset
    rintro _ ⟨n, rfl⟩
    change f (2 * n) ≠ 0
    have hmod : (2 * n) % 2 = 0 := by omega
    simpa [f, hmod] using hn (2 * n)
  · apply hOdd
    apply h.subset
    rintro _ ⟨n, rfl⟩
    change ¬ f (2 * n + 1) ≠ 0
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    simp [f, hmod]
