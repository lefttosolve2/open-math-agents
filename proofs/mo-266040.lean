import OMAStatements.S_mo_266040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  -- the constant configurations force at least card A ^ n symbols
  have hlb : ∀ n k : ℕ, OMA.S_mo_266040.admitsEmbedding G A n k → Fintype.card A ^ n ≤ k := by
    intro n k hk
    unfold OMA.S_mo_266040.admitsEmbedding at hk
    obtain ⟨f, -, hinj, heq⟩ := hk
    have hconst : ∀ (c : Fin n → A) (h : G),
        f (fun i _ => c i) h = f (fun i _ => c i) 1 := by
      intro c h
      have h0 := heq h (fun i _ => c i) h
      simpa using h0
    have hinj' : Function.Injective (fun c : Fin n → A => f (fun i _ => c i) 1) := by
      intro c c' hcc
      have h1 : f (fun i _ => c i) = f (fun i _ => c' i) := by
        funext h
        rw [hconst c h, hconst c' h]
        exact hcc
      have h2 := hinj h1
      funext i
      exact congrFun (congrFun h2 i) 1
    have h3 := Fintype.card_le_of_injective _ hinj'
    rwa [Fintype.card_pi_const, Fintype.card_fin] at h3
  -- recoding the product alphabet gives an embedding with card A ^ n symbols
  have hmem : ∀ n : ℕ, OMA.S_mo_266040.admitsEmbedding G A n (Fintype.card A ^ n) := by
    intro n
    unfold OMA.S_mo_266040.admitsEmbedding
    letI : TopologicalSpace A := ⊥
    haveI : DiscreteTopology A := ⟨rfl⟩
    obtain ⟨e⟩ : Nonempty ((Fin n → A) ≃ Fin (Fintype.card A ^ n)) :=
      ⟨Fintype.equivFinOfCardEq (Fintype.card_pi_const A n)⟩
    refine ⟨fun x h => e (fun i => x i h), ?_, ?_, ?_⟩
    · apply continuous_pi
      intro h
      have hc : Continuous (fun x : Fin n → G → A => (fun i => x i h)) := by
        apply continuous_pi
        intro i
        exact (continuous_apply h).comp (continuous_apply i)
      exact (continuous_of_discreteTopology (f := e)).comp hc
    · intro x y hxy
      funext i h
      have h1 := e.injective (congrFun hxy h)
      exact congrFun h1 i
    · intro g x h
      rfl
  have key : ∀ n : ℕ, OMA.S_mo_266040.alphabetSize G A n = Fintype.card A ^ n := by
    intro n
    unfold OMA.S_mo_266040.alphabetSize
    exact le_antisymm (Nat.sInf_le (hmem n)) (le_csInf ⟨_, hmem n⟩ (fun k hk => hlb n k hk))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Fintype.card A : ℝ) = (OMA.S_mo_266040.alphabetSize G A n : ℝ) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [key n, Nat.cast_pow]
    exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn.ne').symm
  exact (Filter.tendsto_congr' hev).mp tendsto_const_nhds
