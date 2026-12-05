import OMAStatements.S_mo_266040
open OMA.S_mo_266040
open Filter
open scoped Topology
namespace OMAAux_S_mo_266040
open Filter Topology
theorem main_aux : ∀ (G A : Type*) [Group G] [Group.FG G] [Fintype A],
    Tendsto (fun n : ℕ => (alphabetSize G A n : ℝ) ^ (n⁻¹ : ℝ)) atTop
      (𝓝 (Fintype.card A : ℝ))  := by
  intro G A _ _ _
  have key : ∀ n : ℕ, 0 < n → alphabetSize G A n = Fintype.card A ^ n := by
    intro n hn
    have hmem : admitsEmbedding G A n (Fintype.card A ^ n) := by
      unfold admitsEmbedding
      letI : TopologicalSpace A := ⊥
      letI : TopologicalSpace (Fin (Fintype.card A ^ n)) := ⊥
      haveI : DiscreteTopology A := ⟨rfl⟩
      haveI : DiscreteTopology (Fin (Fintype.card A ^ n)) := ⟨rfl⟩
      classical
      have e : (Fin n → A) ≃ Fin (Fintype.card A ^ n) :=
        Fintype.equivFinOfCardEq (by simp)
      refine ⟨fun x g => e (fun i => x i g), ?_, ?_, ?_⟩
      · apply continuous_pi
        intro g
        have h1 : Continuous (fun x : Fin n → G → A => fun i => x i g) :=
          continuous_pi (fun i => (continuous_apply g).comp (continuous_apply i))
        exact (continuous_of_discreteTopology (f := e)).comp h1
      · intro x y h
        funext i g
        have := e.injective (congrFun h g)
        exact congrFun this i
      · intro g x h
        rfl
    have hlow : ∀ k, admitsEmbedding G A n k → Fintype.card A ^ n ≤ k := by
      intro k hk
      unfold admitsEmbedding at hk
      obtain ⟨f, -, hinj, heq⟩ := hk
      let c : (Fin n → A) → (Fin n → G → A) := fun a i _ => a i
      have hc : ∀ a (g : G), f (c a) g = f (c a) 1 := by
        intro a g
        have := heq g⁻¹ (c a) 1
        have e1 : (fun i j => c a i (g⁻¹⁻¹ * j)) = c a := rfl
        rw [e1] at this
        rw [this]
        simp
      have : Function.Injective (fun a => f (c a) 1) := by
        intro a b h
        have h' : c a = c b := by
          apply hinj
          funext g
          rw [hc a g, hc b g]
          exact h
        funext i
        exact congrFun (congrFun h' i) 1
      have := Fintype.card_le_of_injective _ this
      simpa using this
    unfold alphabetSize
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · exact le_csInf ⟨_, hmem⟩ hlow
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [key n hn]
  push_cast
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn.ne']
end OMAAux_S_mo_266040

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by exact @OMAAux_S_mo_266040.main_aux
