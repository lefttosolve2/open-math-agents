import OMAStatements.S_mo_96275

/-!
# Proof for MathOverflow 96275

Let `W = LinearMap.range i ⊆ E` be the embedded quotient subspace. Since `A` is symmetric and
`A ∘ i = i ∘ B`, both `W` and `Wᗮ` are `A`-invariant. Because `E` is finite-dimensional,
`E = W ⊔ Wᗮ`, so any `s`-eigenvector `x = w + z` decomposes into `A`-eigenvectors
`w ∈ W` and `z ∈ Wᗮ` with eigenvalue `s`. Consequently `r` (already the least eigenvalue of `B`
and hence an eigenvalue of `A` via `i`) is the least eigenvalue of `A` if and only if
every eigenvalue of `A` on `Wᗮ` is at least `r`.
-/

namespace OMA.S_mo_96275_Proof

open scoped InnerProductSpace

end OMA.S_mo_96275_Proof

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hsymm hinj hcomp r hr hminB
  constructor
  · rintro ⟨_, hminA⟩ s x _ hx0 hAx
    exact hminA s ⟨x, hx0, hAx⟩
  · intro h_orth
    refine ⟨?_, ?_⟩
    · rcases hr with ⟨y, hy0, hBy⟩
      refine ⟨i y, fun h => hy0 (hinj (by rw [h, map_zero])), ?_⟩
      have hAi : A (i y) = i (B y) := LinearMap.congr_fun hcomp y
      rw [hAi, hBy, map_smul]
    · intro s ⟨x, hx0, hAx⟩
      let K : Submodule ℝ E := LinearMap.range i
      have hsup : K ⊔ Kᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have hx_sup : x ∈ K ⊔ Kᗮ := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx_sup with ⟨w, hw, z, hz, hwz⟩
      have hwA : A w ∈ K := by
        rcases hw with ⟨u, rfl⟩
        exact ⟨B u, (LinearMap.congr_fun hcomp u).symm⟩
      have hzA : A z ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal] at hz ⊢
        rintro _ ⟨u, rfl⟩
        have hAi : A (i u) = i (B u) := LinearMap.congr_fun hcomp u
        rw [← hsymm (i u) z, hAi]
        exact hz (i (B u)) ⟨B u, rfl⟩
      have hsum : A w + A z = s • w + s • z := by
        rw [← map_add, hwz, hAx, ← hwz, smul_add]
      have hdiff : A w - s • w = -(A z - s • z) := by
        apply eq_neg_of_add_eq_zero_left
        calc (A w - s • w) + (A z - s • z)
            = (A w + A z) - (s • w + s • z) := by abel
          _ = 0 := sub_eq_zero.mpr hsum
      have hmem : A w - s • w ∈ K ⊓ Kᗮ := by
        refine ⟨K.sub_mem hwA (K.smul_mem s hw), ?_⟩
        rw [hdiff]
        exact Kᗮ.neg_mem (Kᗮ.sub_mem hzA (Kᗮ.smul_mem s hz))
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      have hAw : A w = s • w := sub_eq_zero.mp hmem
      have hAz : A z = s • z := sub_eq_zero.mp (neg_eq_zero.mp (hdiff.symm.trans hmem))
      by_cases hw0 : w = 0
      · have hz0 : z ≠ 0 := by
          intro hz_eq
          apply hx0
          rw [← hwz, hw0, hz_eq, add_zero]
        exact h_orth s z hz hz0 hAz
      · rcases hw with ⟨u, rfl⟩
        have hu0 : u ≠ 0 := fun hu => hw0 (by rw [hu, map_zero])
        have hBu : B u = s • u := by
          apply hinj
          have hAi : A (i u) = i (B u) := LinearMap.congr_fun hcomp u
          rw [map_smul, ← hAi]
          exact hAw
        exact hminB s ⟨u, hu0, hBu⟩
