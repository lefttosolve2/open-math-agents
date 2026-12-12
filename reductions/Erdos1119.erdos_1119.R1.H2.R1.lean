import OMAReductions.R_Erdos1119_erdos_1119_R1

namespace OMA.R_Erdos1119_erdos_1119_R1_H2_R1
open Cardinal Order
open scoped Cardinal

/-- Schedule columns of an arbitrary matrix at distinct stages, by which time
every entry in that column has already occurred. For a regular successor,
choose one row per value, then recursively schedule each column above its
representatives and all previously assigned stages. -/
def H1 : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → succ m = 𝔠 →
  ∀ (A : (𝔠 : Cardinal.{0}).ord.ToType → ℂ → ℂ),
    (∀ z : ℂ, #(Set.range fun i => A i z) ≤ m) →
    ∃ t : ℂ ↪ (𝔠 : Cardinal.{0}).ord.ToType, ∀ (z : ℂ) (i : (𝔠 : Cardinal.{0}).ord.ToType),
      t z ≤ i → ∃ j < t z, A j z = A i z

/-- Triangular interpolation obstruction. Given distinct entire functions
and distinct stages assigned to points, some function at or after a point's
stage must escape all values attained there before that stage. -/
def H2 : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → succ m = 𝔠 →
  ∀ (f : (𝔠 : Cardinal.{0}).ord.ToType ↪ (ℂ → ℂ)), (∀ i, Differentiable ℂ (f i)) →
  ∀ t : ℂ ↪ (𝔠 : Cardinal.{0}).ord.ToType, ∃ (z : ℂ) (i : (𝔠 : Cardinal.{0}).ord.ToType),
    t z ≤ i ∧ ∀ j < t z, f j z ≠ f i z

theorem main : H1 → H2 → OMA.R_Erdos1119_erdos_1119_R1.H2 := by
  intro schedule escape m hm hs F hF hv
  by_contra h
  have hsize : #(𝔠 : Cardinal.{0}).ord.ToType ≤ #F := by
    rw [mk_ord_toType, ← hs]
    exact succ_le_iff.mpr (lt_of_not_ge h)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
  let f : (𝔠 : Cardinal.{0}).ord.ToType ↪ (ℂ → ℂ) := e.trans (Function.Embedding.subtype _)
  have hr : ∀ z : ℂ, #(Set.range fun i => f i z) ≤ m := by
    intro z
    refine le_trans (mk_le_mk_of_subset ?_) (hv z)
    rintro y ⟨i, rfl⟩
    exact ⟨(e i).val, (e i).property, rfl⟩
  obtain ⟨t, ht⟩ := schedule m hm hs f hr
  obtain ⟨z, i, hi, fresh⟩ := escape m hm hs f (fun i => hF _ (e i).property) t
  obtain ⟨j, hj, he⟩ := ht z i hi
  exact fresh j hj he

end OMA.R_Erdos1119_erdos_1119_R1_H2_R1
