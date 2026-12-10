import OMAStatements.S_mo_51270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51270.main) := by
  classical
  rintro ⟨V, hClosed, hSupports⟩
  have h (A : Set ℕ) :
      (∃ v ∈ V, Function.support (v : ℕ → ℝ) = A) ↔ A.Finite ∨ Aᶜ.Finite :=
    Set.ext_iff.mp hSupports A
  have hsingle (n : ℕ) (a : ℝ) : lp.single 2 n a ∈ V := by
    obtain ⟨v, hv, hs⟩ := (h {n}).mpr (Or.inl (Set.finite_singleton n))
    have hn : v n ≠ 0 := by
      change n ∈ Function.support (v : ℕ → ℝ)
      simp [hs]
    have heq : (a / v n) • v = lp.single 2 n a := by
      apply lp.ext
      funext j
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = n
      · subst j
        rw [lp.single_apply_self, div_mul_cancel₀ _ hn]
      · have hz : v j = 0 := by
          by_contra hne
          have hm : j ∈ Function.support (v : ℕ → ℝ) := hne
          rw [hs] at hm
          exact hj (Set.mem_singleton_iff.mp hm)
        rw [lp.single_apply_ne _ _ _ hj, hz, mul_zero]
    rw [← heq]
    exact V.smul_mem _ hv
  have hall (w : lp (fun _ : ℕ => ℝ) 2) : w ∈ V := by
    refine hClosed.mem_of_tendsto (lp.hasSum_single (by norm_num) w) ?_
    exact Filter.Eventually.of_forall fun s => V.sum_mem fun i _ => hsingle i (w i)
  obtain ⟨v, _, hv⟩ := (h Set.univ).mpr (Or.inr (by simp))
  have hvne (i : ℕ) : v i ≠ 0 := by
    change i ∈ Function.support (v : ℕ → ℝ)
    simp [hv]
  let A : Set ℕ := Set.range fun n : ℕ => 2 * n
  let f : ℕ → ℝ := fun i => if i ∈ A then v i else 0
  have hf : Memℓp f 2 := (lp.memℓp v).mono' (by
    intro i
    by_cases hi : i ∈ A <;> simp [f, hi])
  let w : lp (fun _ : ℕ => ℝ) 2 := ⟨f, hf⟩
  have hw : Function.support (w : ℕ → ℝ) = A := by
    ext i
    change (f i ≠ 0) ↔ i ∈ A
    by_cases hi : i ∈ A <;> simp [f, hi, hvne i]
  have hEven : A.Infinite :=
    Set.infinite_range_of_injective (by
      intro i j hij
      change 2 * i = 2 * j at hij
      omega)
  have hOdd : (Set.range fun n : ℕ => 2 * n + 1).Infinite :=
    Set.infinite_range_of_injective (by
      intro i j hij
      change 2 * i + 1 = 2 * j + 1 at hij
      omega)
  have hSubset : (Set.range fun n : ℕ => 2 * n + 1) ⊆ Aᶜ := by
    rintro _ ⟨n, rfl⟩
    change (2 * n + 1) ∉ A
    rintro ⟨k, hk⟩
    change 2 * k = 2 * n + 1 at hk
    omega
  rcases (h A).mp ⟨w, hall w, hw⟩ with hfin | hfin
  · exact hEven hfin
  · exact hOdd (hfin.subset hSubset)
