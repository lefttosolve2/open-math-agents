import OMAStatements.S_mo_336103
import Mathlib

/-!
# Proof of MO 336103: Triple-product threshold `t(S_3) = 3`

* Upper bound (`3 ∈ S`): if `|X| ≥ 4` in `S_3`, picking `x₀ ∈ X` gives `|X * X| ≥ |x₀ • X| = |X| ≥ 4`,
  and for any `g ∈ S_3`, `|g • X⁻¹| = |X| ≥ 4`. Since `4 + 4 > 6 = |S_3|`, `X * X` meets `g • X⁻¹`,
  yielding `g ∈ X * X * X`.
* Lower bound (`3 ≤ t`): if `t < 3`, the three transpositions `X = {s₀₁, s₀₂, s₁₂}` have `|X| = 3 > t`,
  generate `S_3`, and satisfy `sign = -1` on `X * X * X`, so `1 ∉ X * X * X`.
-/

open Pointwise

private abbrev S3 := Equiv.Perm (Fin 3)

private lemma s3_card : Fintype.card S3 = 6 := by decide

private lemma s3_cover : ∀ g : S3,
    g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2 ∨
      g = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ g = Equiv.swap 0 2 * Equiv.swap 0 1 := by
  decide

private def transX : Finset S3 := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

private lemma transX_card : transX.card = 3 := by
  have h012 : (Equiv.swap 0 1 : S3) ≠ Equiv.swap 0 2 := by decide
  have h013 : (Equiv.swap 0 1 : S3) ≠ Equiv.swap 1 2 := by decide
  have h023 : (Equiv.swap 0 2 : S3) ≠ Equiv.swap 1 2 := by decide
  simp [transX, h012, h013, h023]

private lemma transX_sign : ∀ x ∈ transX, Equiv.Perm.sign x = -1 := by
  have hs01 : Equiv.Perm.sign (Equiv.swap 0 1 : S3) = -1 := by decide
  have hs02 : Equiv.Perm.sign (Equiv.swap 0 2 : S3) = -1 := by decide
  have hs12 : Equiv.Perm.sign (Equiv.swap 1 2 : S3) = -1 := by decide
  intro x hx
  simp only [transX, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hs01
  · exact hs02
  · exact hs12

private lemma one_notMem_triple (X : Finset S3) (hsign : ∀ x ∈ X, Equiv.Perm.sign x = -1) :
    (1 : S3) ∉ X * X * X := by
  intro hmem
  rcases Finset.mem_mul.mp hmem with ⟨ab, hab, c, hc, hmul1⟩
  rcases Finset.mem_mul.mp hab with ⟨a, ha, b, hb, rfl⟩
  have h1 := congrArg Equiv.Perm.sign hmul1
  rw [map_mul, map_mul, map_one, hsign a ha, hsign b hb, hsign c hc] at h1
  norm_num at h1

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  refine ⟨?_, ?_⟩
  · intro X hcard _
    rw [Finset.eq_univ_iff_forall]
    intro g
    have hXnon : X.Nonempty := Finset.card_pos.mp (by omega)
    rcases hXnon with ⟨x₀, hx₀⟩
    let L : Finset S3 := X.image (fun y => x₀ * y)
    let R : Finset S3 := X.image (fun c => g * c⁻¹)
    have hLsub : L ⊆ X * X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mem_mul.mpr ⟨x₀, hx₀, y, hy, rfl⟩
    have hLcard : L.card = X.card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact mul_left_cancel h
    have hRcard : R.card = X.card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact inv_injective (mul_left_cancel h)
    have hnotdisj : ¬ Disjoint L R := by
      intro hdisj
      have hsum : (L ∪ R).card = L.card + R.card := Finset.card_union_of_disjoint hdisj
      have hle : (L ∪ R).card ≤ Fintype.card S3 := Finset.card_le_univ _
      rw [s3_card, hsum, hLcard, hRcard] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨z, hzL, hzR⟩
    rcases Finset.mem_image.mp hzR with ⟨c, hc, hzc⟩
    have hzXX : z ∈ X * X := hLsub hzL
    refine Finset.mem_mul.mpr ⟨z, hzXX, c, hc, ?_⟩
    rw [← hzc, mul_assoc, inv_mul_cancel, mul_one]
  · intro t ht
    by_contra hlt
    have ht2 : t < 3 := by omega
    have hXgt : t < transX.card := by rw [transX_card]; omega
    have hXgen : Subgroup.closure (transX : Set S3) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hs01 : (Equiv.swap 0 1 : S3) ∈ Subgroup.closure (transX : Set S3) :=
        Subgroup.subset_closure (by simp [transX])
      have hs02 : (Equiv.swap 0 2 : S3) ∈ Subgroup.closure (transX : Set S3) :=
        Subgroup.subset_closure (by simp [transX])
      have hs12 : (Equiv.swap 1 2 : S3) ∈ Subgroup.closure (transX : Set S3) :=
        Subgroup.subset_closure (by simp [transX])
      rcases s3_cover g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact hs01
      · exact hs02
      · exact hs12
      · exact Subgroup.mul_mem _ hs01 hs02
      · exact Subgroup.mul_mem _ hs02 hs01
    have hfull := ht transX hXgt hXgen
    have h1mem : (1 : S3) ∈ transX * transX * transX := by
      rw [hfull]
      exact Finset.mem_univ 1
    exact one_notMem_triple transX transX_sign h1mem
