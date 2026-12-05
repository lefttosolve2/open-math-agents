import OMAStatements.S_mo_336592
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow

namespace OMA.S_mo_336592.Proof

open Subgroup

/-!
Proof of `OMA.S_mo_336592.main`:
1. In a finite simple group `G` with maximal factorization `G = A * B` and no
   extra intermediate subgroup above `A ⊓ B`, `A` and `B` cannot be conjugate
   (via `g = a * b`) and are nontrivial self-normalizing maximal subgroups;
   every `x ∈ normalizer (A ⊓ B)` permutes `{H | A ⊓ B < H < ⊤} = {A, B}`,
   hence fixes both `A` and `B`, forcing `x ∈ A ⊓ B`.
2. Any `p`-subgroup `A ⊓ B` lies in a Sylow `p`-subgroup `P`, and by the
   normalizer condition in the nilpotent finite `p`-group `P`, strict
   inclusion `A ⊓ B < P` would contradict `normalizer (A ⊓ B) = A ⊓ B`.
-/

private lemma main_proof : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (A B : Subgroup G), IsCoatom A → IsCoatom B →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g) →
    (∀ H : Subgroup G, A ⊓ B < H → H < ⊤ → H = A ∨ H = B) →
    normalizer (A ⊓ B : Subgroup G) = A ⊓ B ∧
      (∀ p : ℕ, p.Prime → IsPGroup p (↥(A ⊓ B)) →
        ∃ P : Sylow p G, (P : Subgroup G) = A ⊓ B) := by
  intro G _ _ _ A B hA hB hAB hMid
  have hAneB : A ≠ B := by
    intro heq
    subst heq
    apply hA.1
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    exact A.mul_mem ha hb
  have hAneBot : A ≠ ⊥ := by
    intro heq
    apply hB.1
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    rw [heq, mem_bot] at ha
    simpa [ha] using hb
  have hBneBot : B ≠ ⊥ := by
    intro heq
    apply hA.1
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    rw [heq, mem_bot] at hb
    simpa [hb] using ha
  have hAB_lt_A : A ⊓ B < A := by
    refine lt_of_le_of_ne inf_le_left fun heq => hAneB ?_
    have hle : A ≤ B := heq ▸ inf_le_right
    exact False.elim (hB.1 (hA.2 B (lt_of_le_of_ne hle hAneB)))
  have hAB_lt_B : A ⊓ B < B := by
    refine lt_of_le_of_ne inf_le_right fun heq => hAneB.symm ?_
    have hle : B ≤ A := heq ▸ inf_le_left
    exact False.elim (hA.1 (hB.2 A (lt_of_le_of_ne hle hAneB.symm)))
  have hnormA : normalizer A = A := by
    rcases (le_normalizer : A ≤ normalizer A).eq_or_lt with heq | hlt
    · exact heq.symm
    · have htop : normalizer A = ⊤ := hA.2 _ hlt
      have hNA : A.Normal := normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal A hNA with rfl | rfl
      · exact False.elim (hAneBot rfl)
      · exact False.elim (hA.1 rfl)
  have hnormB : normalizer B = B := by
    rcases (le_normalizer : B ≤ normalizer B).eq_or_lt with heq | hlt
    · exact heq.symm
    · have htop : normalizer B = ⊤ := hB.2 _ hlt
      have hNB : B.Normal := normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal B hNB with rfl | rfl
      · exact False.elim (hBneBot rfl)
      · exact False.elim (hB.1 rfl)
  have hnot_conj_AB : ∀ x : G, Subgroup.map (MulAut.conj x).toMonoidHom A ≠ B := by
    intro x hmap
    obtain ⟨a, ha, b, hb, hxa⟩ := hAB x⁻¹
    have hBA : B ≤ A := by
      intro y hy
      have hginB : b⁻¹ * y * b ∈ B := B.mul_mem (B.mul_mem (B.inv_mem hb) hy) hb
      rw [← hmap, mem_map] at hginB
      obtain ⟨u, huA, hu_eq⟩ := hginB
      have hx_inv : x = b⁻¹ * a⁻¹ := by
        have := congrArg Inv.inv hxa
        simpa [mul_inv_rev] using this.symm
      have hu_y : u = a * y * a⁻¹ := by
        have h1 : x * u * x⁻¹ = b⁻¹ * y * b := by
          simpa [MulAut.conj_apply] using hu_eq
        calc u = x⁻¹ * (x * u * x⁻¹) * x := by group
          _ = x⁻¹ * (b⁻¹ * y * b) * x := by rw [h1]
          _ = (a * b) * (b⁻¹ * y * b) * (b⁻¹ * a⁻¹) := by rw [hxa, hx_inv]
          _ = a * y * a⁻¹ := by group
      have hy' : y = a⁻¹ * u * a := by rw [hu_y]; group
      rw [hy']
      exact A.mul_mem (A.mul_mem (A.inv_mem ha) huA) ha
    have hlt : B < A := lt_of_le_of_ne hBA hAneB.symm
    exact hA.1 (hB.2 A hlt)
  have hnot_conj_BA : ∀ x : G, Subgroup.map (MulAut.conj x).toMonoidHom B ≠ A := by
    intro x hmap
    obtain ⟨a, ha, b, hb, hxb⟩ := hAB x
    have hAB_le : A ≤ B := by
      intro y hy
      have hginA : a * y * a⁻¹ ∈ A := A.mul_mem (A.mul_mem ha hy) (A.inv_mem ha)
      rw [← hmap, mem_map] at hginA
      obtain ⟨u, huB, hu_eq⟩ := hginA
      have hx_inv : x⁻¹ = b⁻¹ * a⁻¹ := by rw [← hxb, mul_inv_rev]
      have hy_eq : y = b * u * b⁻¹ := by
        have h1 : x * u * x⁻¹ = a * y * a⁻¹ := by
          simpa [MulAut.conj_apply] using hu_eq
        calc y = a⁻¹ * (a * y * a⁻¹) * a := by group
          _ = a⁻¹ * (x * u * x⁻¹) * a := by rw [h1]
          _ = a⁻¹ * ((a * b) * u * (b⁻¹ * a⁻¹)) * a := by rw [hxb, hx_inv]
          _ = b * u * b⁻¹ := by group
      rw [hy_eq]
      exact B.mul_mem (B.mul_mem hb huB) (B.inv_mem hb)
    have hlt : A < B := lt_of_le_of_ne hAB_le hAneB
    exact hB.1 (hA.2 B hlt)
  have hconj_fix : ∀ x ∈ normalizer (A ⊓ B : Subgroup G),
      ∀ (C D : Subgroup G), A ⊓ B < C → C < ⊤ →
        (Subgroup.map (MulAut.conj x).toMonoidHom C ≠ D) →
        (∀ H : Subgroup G, A ⊓ B < H → H < ⊤ → H = C ∨ H = D) →
        x ∈ normalizer C := by
    intro x hx C D hAB_C hC_top hno hdisj
    let Cx := Subgroup.map (MulAut.conj x).toMonoidHom C
    have hle_Cx : A ⊓ B ≤ Cx := by
      intro z hz
      have hxzx : x⁻¹ * z * x ∈ A ⊓ B := by
        have := (mem_normalizer_iff.mp hx) (x⁻¹ * z * x)
        have hsimp : x * (x⁻¹ * z * x) * x⁻¹ = z := by group
        rw [hsimp] at this
        exact this.mpr hz
      exact mem_map.mpr ⟨x⁻¹ * z * x, hAB_C.le hxzx, by
        simpa [MulAut.conj_apply] using (by group : x * (x⁻¹ * z * x) * x⁻¹ = z)⟩
    have hne_Cx : A ⊓ B ≠ Cx := by
      intro heq
      obtain ⟨c, hcC, hcnAB⟩ := SetLike.not_le_iff_exists.mp hAB_C.not_ge
      have hxcx : x * c * x⁻¹ ∈ A ⊓ B := by
        rw [heq]
        exact mem_map.mpr ⟨c, hcC, by simp [MulAut.conj_apply]⟩
      exact hcnAB ((mem_normalizer_iff.mp hx c).mpr hxcx)
    have hCx_top : Cx < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop => ?_
      obtain ⟨g, _, hgC⟩ := SetLike.not_le_iff_exists.mp hC_top.not_ge
      have hmem : x * g * x⁻¹ ∈ Cx := htop ▸ mem_top _
      obtain ⟨u, huC, hu_eq⟩ := mem_map.mp hmem
      have hu_g : u = g := by
        have h1 : x * u * x⁻¹ = x * g * x⁻¹ := by simpa [MulAut.conj_apply] using hu_eq
        calc u = x⁻¹ * (x * u * x⁻¹) * x := by group
          _ = x⁻¹ * (x * g * x⁻¹) * x := by rw [h1]
          _ = g := by group
      exact hgC (hu_g ▸ huC)
    have hCx_eq : Cx = C := (hdisj Cx (lt_of_le_of_ne hle_Cx hne_Cx) hCx_top).resolve_right hno
    rw [mem_normalizer_iff]
    intro n
    constructor
    · intro hnC
      rw [← hCx_eq]
      exact mem_map.mpr ⟨n, hnC, by simp [MulAut.conj_apply]⟩
    · intro hxn
      rw [← hCx_eq, mem_map] at hxn
      obtain ⟨m, hmC, hm_eq⟩ := hxn
      have hmn : m = n := by
        have h1 : x * m * x⁻¹ = x * n * x⁻¹ := by simpa [MulAut.conj_apply] using hm_eq
        calc m = x⁻¹ * (x * m * x⁻¹) * x := by group
          _ = x⁻¹ * (x * n * x⁻¹) * x := by rw [h1]
          _ = n := by group
      exact hmn ▸ hmC
  have hnorm_AB : normalizer (A ⊓ B : Subgroup G) = A ⊓ B := by
    refine le_antisymm ?_ le_normalizer
    intro x hx
    have hxA : x ∈ normalizer A := hconj_fix x hx A B hAB_lt_A hA.1.lt_top
      (hnot_conj_AB x) hMid
    have hxB : x ∈ normalizer B := hconj_fix x hx B A hAB_lt_B hB.1.lt_top
      (hnot_conj_BA x) (fun H h1 h2 => (hMid H h1 h2).symm)
    rw [hnormA] at hxA
    rw [hnormB] at hxB
    exact ⟨hxA, hxB⟩
  refine ⟨hnorm_AB, fun p hp hpG => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hle⟩ := hpG.exists_le_sylow
  refine ⟨P, ?_⟩
  by_contra hne
  let K : Subgroup ↥(P : Subgroup G) := (A ⊓ B).subgroupOf (P : Subgroup G)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hne
    refine le_antisymm ?_ hle
    intro g hgP
    have : (⟨g, hgP⟩ : ↥(P : Subgroup G)) ∈ K := htop ▸ mem_top _
    exact this
  have hnilp : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup'.isNilpotent
  have hnc := normalizerCondition_iff_only_full_group_self_normalizing.mp
    (@Group.normalizerCondition_of_isNilpotent ↥(P : Subgroup G) _ hnilp) K
  have hK_lt_norm : K < normalizer K := by
    refine lt_of_le_of_ne le_normalizer fun heq => hK_ne_top (hnc heq.symm)
  obtain ⟨x, hx_norm, hxK⟩ := SetLike.not_le_iff_exists.mp hK_lt_norm.not_ge
  have hx_normG : (x : G) ∈ normalizer (A ⊓ B : Subgroup G) := by
    rw [mem_normalizer_iff]
    intro n
    constructor
    · intro hnAB
      have h1 : x * ⟨n, hle hnAB⟩ * x⁻¹ ∈ K :=
        (mem_normalizer_iff.mp hx_norm ⟨n, hle hnAB⟩).mp hnAB
      exact h1
    · intro hxnAB
      have hxP : (x : G) ∈ (P : Subgroup G) := x.2
      have hxnP : (x : G) * n * (x : G)⁻¹ ∈ (P : Subgroup G) := hle hxnAB
      have hnP : n ∈ (P : Subgroup G) := by
        have hcalc : n = (x : G)⁻¹ * ((x : G) * n * (x : G)⁻¹) * (x : G) := by group
        rw [hcalc]
        exact (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem
          ((P : Subgroup G).inv_mem hxP) hxnP) hxP
      exact (mem_normalizer_iff.mp hx_norm ⟨n, hnP⟩).mpr hxnAB
  rw [hnorm_AB] at hx_normG
  exact hxK hx_normG

end OMA.S_mo_336592.Proof

theorem OMA.solution : type_of% @OMA.S_mo_336592.main :=
  OMA.S_mo_336592.Proof.main_proof
