import OMAStatements.S_mo_282683
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating

-- Problem: Non-Boolean Eulerian interval of finite groups
-- Credit: @magician-blue

namespace OMA.P282683

open OMA.S_mo_282683 (P4)
open scoped Pointwise commutatorElement

private def emptyFace : P4 := ⟨∅, Or.inl rfl⟩
private def fullFace : P4 := ⟨Finset.univ, Or.inr (Or.inr (Or.inr rfl))⟩

local instance : Fintype P4 := Subtype.fintype _
local instance : DecidableRel (fun x y : P4 => x ≤ y) :=
  fun x y => inferInstanceAs (Decidable (x.val ⊆ y.val))

variable {G : Type*} [Group G] {H : Subgroup G}

private def inInterval (H : Subgroup G) (K : Subgroup G) (h : H ≤ K) :
    Set.Icc H (⊤ : Subgroup G) :=
  ⟨K, h, le_top⟩

private lemma eq_bottom_of_face (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (K : Set.Icc H (⊤ : Subgroup G)) (h : e K = emptyFace) : K.val = H := by
  apply le_antisymm _ K.property.1
  have hk : K ≤ inInterval H H le_rfl := e.le_iff_le.mp (by rw [h]; exact Finset.empty_subset _)
  exact hk

private lemma eq_top_of_face (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (K : Set.Icc H (⊤ : Subgroup G)) (h : e K = fullFace) : K.val = ⊤ := by
  apply le_antisymm le_top _
  have hk : inInterval H ⊤ le_top ≤ K := e.le_iff_le.mp (by rw [h]; exact Finset.subset_univ _)
  exact hk

-- Dedekind's modular law for a subgroup product.
private lemma inf_sup_dedekind (N X Y : Subgroup G)
    (hXN : X ≤ Subgroup.normalizer (N : Set G)) (hXY : X ≤ Y) :
    (X ⊔ N) ⊓ Y = X ⊔ (N ⊓ Y) := by
  have hn : X ≤ Subgroup.normalizer ((N ⊓ Y : Subgroup G) : Set G) :=
    (le_inf hXN (hXY.trans Y.le_normalizer)).trans Subgroup.inf_normalizer_le_normalizer_inf
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf (X ⊔ N) Y, Subgroup.coe_mul_of_left_le_normalizer_right X N hXN,
    Subgroup.coe_mul_of_left_le_normalizer_right X (N ⊓ Y) hn, Subgroup.mul_inf_assoc X N Y hXY]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- Every proper face has two comparable complements.
private theorem faceHasComparableComplements :
    ∀ m : P4, m ≠ emptyFace → m ≠ fullFace →
      ∃ x y : P4, x ≤ y ∧ ¬ y ≤ x ∧
        (∀ k : P4, k ≤ m → k ≤ y → k = emptyFace) ∧
        (∀ k : P4, x ≤ k → m ≤ k → k = fullFace) := by
  decide

set_option maxHeartbeats 1500000 in
theorem exists_nonpermuting (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    {M : Subgroup G} (hHM : H < M) (hMG : M < ⊤) :
    ∃ X Y : Subgroup G, H ≤ X ∧ X < Y ∧ M ⊓ Y = H ∧ X ⊔ M = ⊤ ∧
      (↑(X ⊔ M) : Set G) ≠ (X : Set G) * (M : Set G) := by
  let m := inInterval H M hHM.le
  have hm₀ : e m ≠ emptyFace := fun h => hHM.ne' (eq_bottom_of_face e m h)
  have hm₁ : e m ≠ fullFace := fun h => hMG.ne (eq_top_of_face e m h)
  obtain ⟨x, y, hxy, hnyx, hinf, hsup⟩ := faceHasComparableComplements (e m) hm₀ hm₁
  let X := e.symm x
  let Y := e.symm y
  have hXY : X.val < Y.val := e.symm.lt_iff_lt.mpr (lt_of_le_not_ge hxy hnyx)
  have hinf' : M ⊓ Y.val = H := by
    let I := inInterval H (M ⊓ Y.val) (le_inf hHM.le Y.property.1)
    have hIm : I ≤ m := show M ⊓ Y.val ≤ M from inf_le_left
    have hIY : I ≤ Y := show M ⊓ Y.val ≤ Y.val from inf_le_right
    exact eq_bottom_of_face e I (hinf _ (e.monotone hIm)
      (by simpa only [Y, e.apply_symm_apply] using e.monotone hIY))
  have hsup' : X.val ⊔ M = ⊤ := by
    let S := inInterval H (X.val ⊔ M) (X.property.1.trans le_sup_left)
    have hXS : X ≤ S := show X.val ≤ X.val ⊔ M from le_sup_left
    have hmS : m ≤ S := show M ≤ X.val ⊔ M from le_sup_right
    exact eq_top_of_face e S (hsup _
      (by simpa only [X, e.apply_symm_apply] using e.monotone hXS) (e.monotone hmS))
  refine ⟨X.val, Y.val, X.property.1, hXY, hinf', hsup', fun h => hXY.not_ge fun g hg => ?_⟩
  have hg' : g ∈ (X.val : Set G) * (M : Set G) := h ▸ (show g ∈ (X.val ⊔ M : Subgroup G) from
    hsup'.symm ▸ Subgroup.mem_top g)
  obtain ⟨x, hx, m, hm, rfl⟩ := hg'
  apply X.val.mul_mem hx
  have hmY : m ∈ Y.val := (Y.val.mul_mem_cancel_left (hXY.le hx)).mp hg
  exact X.property.1 (hinf' ▸ Subgroup.mem_inf.mpr ⟨hm, hmY⟩)

theorem normal_le_or_sup_eq_top (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] : N ≤ H ∨ H ⊔ N = ⊤ := by
  by_cases hN : N ≤ H
  · exact Or.inl hN
  right
  by_contra htop
  have hH : H < H ⊔ N := lt_of_le_not_ge le_sup_left (fun h => hN (le_sup_right.trans h))
  obtain ⟨X, _, hHX, _, _, _, hprod⟩ :=
    exists_nonpermuting e hH (lt_top_iff_ne_top.mpr htop)
  have hp : (↑(X ⊔ (H ⊔ N)) : Set G) = (X : Set G) * (↑(H ⊔ N) : Set G) := by
    calc
      (↑(X ⊔ (H ⊔ N)) : Set G) = (↑((X ⊔ H) ⊔ N) : Set G) := by rw [sup_assoc]
      _ = (↑(X ⊔ H) : Set G) * (N : Set G) := Subgroup.mul_normal _ _
      _ = ((X : Set G) * (H : Set G)) * (N : Set G) := by
        rw [Subgroup.coe_mul_of_right_le_normalizer_left X H (hHX.trans X.le_normalizer)]
      _ = (X : Set G) * (↑(H ⊔ N) : Set G) := by rw [mul_assoc, Subgroup.mul_normal H N]
  exact hprod hp

private def firstVertex : P4 := ⟨{0}, Or.inr (Or.inl ⟨0, rfl⟩)⟩

private lemma firstVertex_ne_empty : firstVertex ≠ emptyFace := by decide
private lemma firstVertex_ne_full : firstVertex ≠ fullFace := by decide

private lemma exists_intermediate (e : Set.Icc H (⊤ : Subgroup G) ≃o P4) :
    ∃ K : Subgroup G, H < K ∧ K < ⊤ := by
  let K := e.symm firstVertex
  refine ⟨K.val, lt_of_le_of_ne K.property.1 ?_, lt_of_le_of_ne le_top ?_⟩
  · intro h
    have hk : K = inInterval H H le_rfl := Subtype.ext h.symm
    apply firstVertex_ne_empty
    have hle : e (inInterval H H le_rfl) ≤ emptyFace := by
      have hh : inInterval H H le_rfl ≤ e.symm emptyFace := (e.symm emptyFace).property.1
      simpa only [e.apply_symm_apply] using e.monotone hh
    rw [← e.apply_symm_apply firstVertex, show e.symm firstVertex = inInterval H H le_rfl from hk]
    exact le_antisymm hle (Finset.empty_subset _)
  · intro h
    have hk : K = inInterval H ⊤ le_top := Subtype.ext h
    apply firstVertex_ne_full
    have hle : fullFace ≤ e (inInterval H ⊤ le_top) := by
      have hh : e.symm fullFace ≤ inInterval H ⊤ le_top := show (e.symm fullFace).val ≤ ⊤ from le_top
      simpa only [e.apply_symm_apply] using e.monotone hh
    rw [← e.apply_symm_apply firstVertex, show e.symm firstVertex = inInterval H ⊤ le_top from hk]
    exact le_antisymm (Finset.subset_univ _) hle

-- Source: https://arxiv.org/abs/1205.1927 (Lemma 3.7 uses the same normalizer argument)
theorem centralizer_le_of_normal_not_le (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hN : ¬ N ≤ H) : Subgroup.centralizer (N : Set G) ≤ H := by
  let C := Subgroup.centralizer (N : Set G)
  rcases normal_le_or_sup_eq_top e C with hC | hCG
  · exact hC
  exfalso
  obtain ⟨K, hHK, hKG⟩ := exists_intermediate e
  have hnormH : H ≤ Subgroup.normalizer ((N ⊓ K : Subgroup G) : Set G) :=
    (le_inf (Subgroup.le_normalizer_of_normal : H ≤ Subgroup.normalizer (N : Set G))
      (hHK.le.trans K.le_normalizer)).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hnormC : C ≤ Subgroup.normalizer ((N ⊓ K : Subgroup G) : Set G) :=
    (Subgroup.centralizer_le (show (↑(N ⊓ K) : Set G) ⊆ N from inf_le_left)).trans
      (Subgroup.centralizer_le_normalizer _)
  have hnorm : (N ⊓ K).Normal :=
    Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (hCG ▸ sup_le hnormH hnormC))
  rcases normal_le_or_sup_eq_top e (N ⊓ K) with hNK | hNKG
  · have h : H ⊔ (N ⊓ K) = K := by
      rw [← inf_sup_dedekind N H K Subgroup.le_normalizer_of_normal hHK.le, (normal_le_or_sup_eq_top e N).resolve_left hN, top_inf_eq]
    exact hHK.not_ge (h ▸ sup_le le_rfl hNK)
  · have h : H ⊔ (N ⊓ K) ≤ K := sup_le hHK.le inf_le_right
    exact hKG.not_ge (hNKG ▸ h)

theorem abelian_normal_le (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] : N ≤ H := by
  by_contra hn
  exact hn ((Subgroup.le_centralizer N).trans (centralizer_le_of_normal_not_le e N hn))

-- Source: https://lefttosolve.com/p/oeis-a124900
private lemma exists_nontrivial_abelian_normal {Q : Type*} [Group Q]
    [Group.IsSolvable Q] [Nontrivial Q] :
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N := by
  classical
  have hS : ∃ n : ℕ, derivedSeries Q n = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hS
  have hm : derivedSeries Q m = ⊥ := Nat.find_spec hS
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    exact (Subgroup.nontrivial_iff_ne_bot (⊤ : Subgroup Q)).mp
      (inferInstance : Nontrivial (⊤ : Subgroup Q)) hm
  let k := m - 1
  have hk_lt : k < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos
  have hk_succ : k + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)
  refine ⟨derivedSeries Q k, inferInstance, Nat.find_min hS hk_lt, ⟨⟨fun a b => ?_⟩⟩⟩
  apply Subtype.ext
  have hcomm : ⁅(a : Q), (b : Q)⁆ ∈ derivedSeries Q (k + 1) := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator a.property b.property
  rwa [hk_succ, hm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm

theorem quotientInterval (D : Subgroup G) [D.Normal] (hD : D ≤ H) :
    Nonempty (Set.Icc (H.map (QuotientGroup.mk' D)) ⊤ ≃o Set.Icc H (⊤ : Subgroup G)) := by
  let c := QuotientGroup.comapMk'OrderIso D
  let H' := H.map (QuotientGroup.mk' D)
  have hc : (c H').val = H := by
    change (H.map (QuotientGroup.mk' D)).comap (QuotientGroup.mk' D) = H
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hD]
  refine ⟨{
    toFun := fun K => inInterval H (c K.val).val (hc.ge.trans (c.monotone K.property.1 :
      c H' ≤ c K.val))
    invFun := fun K => inInterval H' (c.symm ⟨K.val, hD.trans K.property.1⟩) (by
      apply c.le_iff_le.mp
      rw [c.apply_symm_apply]
      exact hc.le.trans K.property.1)
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := fun {a b} => c.le_iff_le }⟩
  · intro K
    apply Subtype.ext
    apply c.injective
    change c (c.symm ⟨(c K.val).val, _⟩) = c K.val
    rw [c.apply_symm_apply]
  · intro K
    apply Subtype.ext
    change (c (c.symm ⟨K.val, hD.trans K.property.1⟩)).val = K.val
    rw [c.apply_symm_apply]

private lemma map_normalCore_eq_bot :
    (H.map (QuotientGroup.mk' H.normalCore)).normalCore = ⊥ := by
  let π := QuotientGroup.mk' H.normalCore
  let K := (H.map π).normalCore
  have hK : K.comap π ≤ H := by
    simpa only [π, QuotientGroup.comap_map_mk', sup_eq_right.mpr H.normalCore_le] using
      (Subgroup.comap_mono (H.map π).normalCore_le : K.comap π ≤ (H.map π).comap π)
  have hc : K.comap π ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hK
  have hb : (⊥ : Subgroup (G ⧸ H.normalCore)).comap π = H.normalCore := by
    simp [π]
  exact le_antisymm ((Subgroup.comap_le_comap_of_surjective (QuotientGroup.mk'_surjective _)).mp
    (hb.symm ▸ hc)) bot_le

theorem not_solvable_of_square (e : Set.Icc H (⊤ : Subgroup G) ≃o P4) :
    ¬ Group.IsSolvable G := by
  intro h
  let H' := H.map (QuotientGroup.mk' H.normalCore)
  obtain ⟨eqv⟩ := quotientInterval H.normalCore H.normalCore_le
  let e' : Set.Icc H' ⊤ ≃o P4 := eqv.trans e
  obtain ⟨K, hHK, hKG⟩ := exists_intermediate e'
  let : Nontrivial (⊤ : Subgroup (G ⧸ H.normalCore)) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr (bot_le.trans_lt hKG).ne'
  let : Nontrivial (G ⧸ H.normalCore) := Function.Injective.nontrivial
    (f := ((⊤ : Subgroup (G ⧸ H.normalCore)).subtype)) Subtype.val_injective
  obtain ⟨N, hN, hNne, hNa⟩ := exists_nontrivial_abelian_normal (Q := G ⧸ H.normalCore)
  let := hN
  let := hNa
  exact hNne (le_antisymm ((map_normalCore_eq_bot (H := H)) ▸
    Subgroup.normal_le_normalCore.mpr (abelian_normal_le e' N)) bot_le)

theorem normalCore_eq_bot_of_proper (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (hH : H.normalCore = ⊥) {K : Subgroup G} (hHK : H ≤ K) (hK : K ≠ ⊤) :
    K.normalCore = ⊥ := by
  rcases normal_le_or_sup_eq_top e K.normalCore with h | h
  · exact le_antisymm (hH ▸ Subgroup.normal_le_normalCore.mpr h) bot_le
  · exact (hK (top_unique (h ▸ sup_le hHK K.normalCore_le))).elim

-- Source: https://arxiv.org/abs/1205.1927 (transport of a minimal normal subgroup via its centralizer)
theorem exists_least_nontrivial_normal (e : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    [Finite G] (hH : H.normalCore = ⊥) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Subgroup.centralizer (M : Set G) = ⊥ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N := by
  obtain ⟨K, _, hKT⟩ := exists_intermediate e
  have htop : (⊤ : Subgroup G) ≠ ⊥ := (bot_le.trans_lt hKT).ne'
  let : Finite (Subgroup G) := Finite.of_injective (fun U : Subgroup G => (U : Set G))
    SetLike.coe_injective
  let : WellFoundedLT (Subgroup G) := Finite.to_wellFoundedLT
  let P := fun U : Subgroup G => U.Normal ∧ U ≠ ⊥
  obtain ⟨M, hm⟩ := exists_minimal_of_wellFoundedLT P ⟨⊤, inferInstance, htop⟩
  let : M.Normal := hm.prop.1
  have hMH : ¬ M ≤ H := fun h => hm.prop.2
    (le_antisymm (hH ▸ Subgroup.normal_le_normalCore.mpr h) bot_le)
  have hc : Subgroup.centralizer (M : Set G) = ⊥ :=
    le_antisymm (hH ▸ Subgroup.normal_le_normalCore.mpr (centralizer_le_of_normal_not_le e M hMH)) bot_le
  refine ⟨M, inferInstance, hm.prop.2, hc, fun N hN hn => ?_⟩
  by_contra hMN
  have hi : M ⊓ N = ⊥ := by
    by_contra h
    have he := hm.eq_of_le (show P (M ⊓ N) from ⟨inferInstance, h⟩) inf_le_left
    exact hMN (he ▸ inf_le_right : M ≤ N)
  have hcomm : ⁅N, M⁆ = ⊥ := by
    have h' : ⁅N, M⁆ ≤ N ⊓ M := Subgroup.commutator_le_inf N M
    rw [inf_comm, hi] at h'
    exact le_antisymm h' bot_le
  exact hn (le_antisymm (hc ▸ Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm) bot_le)

-- Source: https://arxiv.org/abs/1204.4305 (Lemma 5.4.2)
theorem invariantSubgroupInterval (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) :
    Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o
      {K : Subgroup G // K ≤ N ∧ H ⊓ N ≤ K ∧ H ≤ Subgroup.normalizer (K : Set G)}) := by
  refine ⟨{
    toFun := fun K => ⟨K.val ⊓ N, inf_le_right, inf_le_inf_right N K.property.1,
      (le_inf (K.property.1.trans K.val.le_normalizer) Subgroup.le_normalizer_of_normal).trans
        Subgroup.inf_normalizer_le_normalizer_inf⟩
    invFun := fun K => inInterval H (H ⊔ K.val) le_sup_left
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }⟩
  · intro K
    apply Subtype.ext
    change H ⊔ (K.val ⊓ N) = K.val
    rw [inf_comm K.val N, ← inf_sup_dedekind N H K.val Subgroup.le_normalizer_of_normal K.property.1,
      hHN, top_inf_eq]
  · intro K
    apply Subtype.ext
    change (H ⊔ K.val) ⊓ N = K.val
    apply SetLike.coe_injective
    rw [Subgroup.coe_inf (H ⊔ K.val) N, Subgroup.coe_mul_of_left_le_normalizer_right H K.val K.property.2.2,
      Set.inter_comm, ← Subgroup.inf_mul_assoc N H K.val K.property.1, inf_comm N H]
    have h : (H ⊓ N : Subgroup G) ⊔ K.val = K.val := sup_eq_right.mpr K.property.2.1
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right (H ⊓ N) K.val
      (inf_le_left.trans K.property.2.2), h]
  · intro X Y
    change X.val ⊓ N ≤ Y.val ⊓ N ↔ X.val ≤ Y.val
    refine ⟨fun h => ?_, fun h => inf_le_inf_right N h⟩
    have eq (K : Set.Icc H (⊤ : Subgroup G)) : H ⊔ (K.val ⊓ N) = K.val := by
      rw [inf_comm K.val N, ← inf_sup_dedekind N H K.val Subgroup.le_normalizer_of_normal K.property.1,
        hHN, top_inf_eq]
    exact (eq X).ge.trans ((sup_le_sup_left h H).trans (eq Y).le)

theorem square_iff_exists_transitive_blocks :
    (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (K : Subgroup Q),
      Nonempty (Set.Icc K (⊤ : Subgroup Q) ≃o P4)) ↔
    ∃ (Q Ω : Type) (_ : Group Q) (_ : Finite Q) (_ : Finite Ω) (_ : MulAction Q Ω)
      (_ : MulAction.IsPretransitive Q Ω) (a : Ω),
      Nonempty ({B : Set Ω // a ∈ B ∧ MulAction.IsBlock Q B} ≃o P4) := by
  constructor
  · rintro ⟨Q, _, _, K, ⟨e⟩⟩
    let a : Q ⧸ K := (1 : Q)
    have hs : MulAction.stabilizer Q a = K := by
      ext g
      change g • a = a ↔ g ∈ K
      change ((g * 1 : Q) : Q ⧸ K) = (1 : Q) ↔ g ∈ K
      rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    have hsets : Set.Ici (MulAction.stabilizer Q a) = Set.Icc K (⊤ : Subgroup Q) := by
      rw [hs, Set.Icc_top]
    exact ⟨Q, Q ⧸ K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a,
      ⟨(MulAction.block_stabilizerOrderIso (G := Q) a).trans ((OrderIso.setCongr _ _ hsets).trans e)⟩⟩
  · rintro ⟨Q, Ω, _, _, _, _, _, a, ⟨e⟩⟩
    let K := MulAction.stabilizer Q a
    exact ⟨Q, inferInstance, inferInstance, K,
      ⟨(OrderIso.setCongr (Set.Icc K ⊤) (Set.Ici K) Set.Icc_top).trans
        ((MulAction.block_stabilizerOrderIso (G := Q) a).symm.trans e)⟩⟩

section Subdirect

variable {ι T : Type*} [Group T]

private def coordEval (D : Subgroup (ι → T)) (i : ι) : D →* T :=
  (Pi.evalMonoidHom (fun _ : ι => T) i).comp D.subtype

/-- Two coordinates are equivalent when their projections have the same kernel on the subgroup. -/
def coordinateSetoid (D : Subgroup (ι → T)) : Setoid ι :=
  Setoid.ker (fun i => (coordEval D i).ker)

private lemma coordSetoid_iff (D : Subgroup (ι → T)) (i j : ι) :
    coordinateSetoid D i j ↔ ∀ d : D, d.val i = 1 ↔ d.val j = 1 := by
  change (coordEval D i).ker = (coordEval D j).ker ↔ _
  exact Subgroup.ext_iff

private lemma coordSetoid_antitone {D E : Subgroup (ι → T)} (h : D ≤ E) :
    coordinateSetoid E ≤ coordinateSetoid D :=
  fun {i j} hij => (coordSetoid_iff D i j).mpr fun d =>
    (coordSetoid_iff E i j).mp hij ⟨d.val, h d.property⟩

private lemma coord_eq_of_agree {D : Subgroup (ι → T)} {i j : ι} (h : coordinateSetoid D i j)
    {x y : D} (hxy : x.val i = y.val i) : x.val j = y.val j := by
  have h₁ : (x / y).val i = 1 := by
    change x.val i / y.val i = 1
    rw [hxy, div_self']
  have h₂ : (x / y).val j = 1 := ((coordSetoid_iff D i j).mp h (x / y)).mp h₁
  exact div_eq_one.mp h₂

private lemma exists_mulAut_of_coordinateSetoid {S : Subgroup (ι → T)}
    {i j : ι} (h : coordinateSetoid S i j)
    (hi : Function.Surjective (coordEval S i)) (hj : Function.Surjective (coordEval S j)) :
    ∃ α : MulAut T, ∀ d : S, α (d.val i) = d.val j := by
  let qi := QuotientGroup.quotientKerEquivOfSurjective (coordEval S i) hi
  let qj := QuotientGroup.quotientKerEquivOfSurjective (coordEval S j) hj
  let z := QuotientGroup.quotientMulEquivOfEq
    (show (coordEval S i).ker = (coordEval S j).ker from h)
  refine ⟨qi.symm.trans (z.trans qj), fun d => ?_⟩
  change qj (z (qi.symm (qi (QuotientGroup.mk d)))) = d.val j
  rw [qi.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FiniteSimpleGroup/ScottLemma.lean
private lemma map_ker_eq_top_of_not_coordSetoid [IsSimpleGroup T]
    {D : Subgroup (ι → T)} (hs : ∀ i, Function.Surjective (coordEval D i))
    {i j : ι} (h : ¬ coordinateSetoid D i j) :
    ((coordEval D j).ker.map (coordEval D i)) = ⊤ := by
  let a := coordEval D i
  let b := coordEval D j
  have hba : (b.ker.map a).Normal := Subgroup.Normal.map inferInstance a (hs i)
  have hab' : (a.ker.map b).Normal := Subgroup.Normal.map inferInstance b (hs j)
  have hab (hbot : b.ker.map a = ⊥) : b.ker ≤ a.ker := by
    intro x hx
    have hm : a x ∈ b.ker.map a := ⟨x, hx, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at hm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (b.ker.map a) hba with hb | hb
  · have hb_le := hab hb
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (a.ker.map b) hab' with ha | ha
    · exfalso
      apply h
      change a.ker = b.ker
      refine le_antisymm (fun x hx => ?_) hb_le
      have hm : b x ∈ a.ker.map b := ⟨x, hx, rfl⟩
      rwa [ha, Subgroup.mem_bot] at hm
    · exfalso
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      obtain ⟨x, hx⟩ := hs i t
      have hm : b x ∈ a.ker.map b := ha.symm ▸ Subgroup.mem_top _
      obtain ⟨y, hy, hxy⟩ := hm
      have hdiv : x / y ∈ b.ker := by
        rw [MonoidHom.mem_ker, map_div, hxy, div_self']
      have hax : a (x / y) = 1 := hb_le hdiv
      have hay : a y = 1 := hy
      rw [map_div, hay, div_one] at hax
      exact ht (hx.symm.trans hax)
  · exact hb

private def oneOn (D : Subgroup (ι → T)) (s : Finset ι) : Subgroup D :=
  ⨅ j : s, (coordEval D j.val).ker

private instance (D : Subgroup (ι → T)) (s : Finset ι) : (oneOn D s).Normal := by
  unfold oneOn
  exact Subgroup.normal_iInf_normal fun _ => inferInstance

private lemma mem_oneOn {D : Subgroup (ι → T)} {s : Finset ι} {d : D} :
    d ∈ oneOn D s ↔ ∀ j ∈ s, d.val j = 1 := by
  rw [oneOn, Subgroup.mem_iInf]
  exact Subtype.forall

private lemma map_oneOn_eq_top [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    {D : Subgroup (ι → T)} (hs : ∀ i, Function.Surjective (coordEval D i))
    (i : ι) (s : Finset ι) (h : ∀ j ∈ s, ¬ coordinateSetoid D i j) :
    (oneOn D s).map (coordEval D i) = ⊤ := by
  classical
  have hcomm : commutator T = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T) inferInstance).resolve_left
      (fun he => hnc ((commutator_eq_bot_iff T).mp he))
  induction s using Finset.induction_on with
  | empty =>
    have he : oneOn D ∅ = ⊤ := top_unique fun _ _ => mem_oneOn.mpr (by simp)
    rw [he, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact hs i
  | insert j s hjs ih =>
    have he : oneOn D (insert j s) = (coordEval D j).ker ⊓ oneOn D s := by
      ext d
      simp only [mem_oneOn, Finset.mem_insert, Subgroup.mem_inf, MonoidHom.mem_ker]
      exact ⟨fun hd => ⟨hd j (Or.inl rfl), fun k hk => hd k (Or.inr hk)⟩,
        fun hd k hk => hk.elim (fun hkj => hkj.symm ▸ hd.1) (hd.2 k)⟩
    have htop : (oneOn D s).map (coordEval D i) = ⊤ :=
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have hjtop : ((coordEval D j).ker.map (coordEval D i)) = ⊤ :=
      map_ker_eq_top_of_not_coordSetoid hs (h j (Finset.mem_insert_self _ _))
    rw [he]
    have hc : (⁅(coordEval D j).ker, oneOn D s⁆ : Subgroup D).map (coordEval D i) = ⊤ := by
      rw [Subgroup.map_commutator, htop, hjtop, ← commutator_def, hcomm]
    exact top_unique (hc ▸ Subgroup.map_mono (Subgroup.commutator_le_inf _ _))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FiniteSimpleGroup/ScottLemma.lean
private lemma mem_of_coord_witnesses [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {D : Subgroup (ι → T)}
    (hs : ∀ i, Function.Surjective (coordEval D i)) (f : ι → T)
    (hf : ∀ i j, coordinateSetoid D i j → ∃ d : D, d.val i = f i ∧ d.val j = f j) :
    f ∈ D := by
  classical
  let := Fintype.ofFinite ι
  have fit (s : Finset ι) : ∃ d : D, ∀ i ∈ s, d.val i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert i s his ih =>
      obtain ⟨d, hd⟩ := ih
      by_cases h : ∃ j ∈ s, coordinateSetoid D i j
      · obtain ⟨j, hj, hij⟩ := h
        obtain ⟨w, hwi, hwj⟩ := hf i j hij
        have hdi : d.val i = f i :=
          (coord_eq_of_agree ((coordinateSetoid D).iseqv.symm hij) ((hd j hj).trans hwj.symm)).trans hwi
        exact ⟨d, fun k hk => (Finset.mem_insert.mp hk).elim (fun hki => hki.symm ▸ hdi) (hd k)⟩
      · have ht := map_oneOn_eq_top hnc hs i s (fun j hj hij => h ⟨j, hj, hij⟩)
        have hm : f i / d.val i ∈ (oneOn D s).map (coordEval D i) :=
          ht.symm ▸ Subgroup.mem_top _
        obtain ⟨w, hw, hwi⟩ := hm
        refine ⟨w * d, fun k hk => ?_⟩
        change w.val k * d.val k = f k
        rcases Finset.mem_insert.mp hk with rfl | hk
        · change w.val k = f k / d.val k at hwi
          rw [hwi, div_mul_cancel]
        · rw [mem_oneOn.mp hw k hk, one_mul, hd k hk]
  obtain ⟨d, hd⟩ := fit Finset.univ
  exact (funext fun i => hd i (Finset.mem_univ _)) ▸ d.property

private lemma exists_distinct_related_coordinates [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {E : Subgroup (ι → T)} (hne : E ≠ ⊤)
    (hs : ∀ i, Function.Surjective (coordEval E i)) :
    ∃ i j : ι, i ≠ j ∧ coordinateSetoid E i j := by
  classical
  by_contra h
  apply hne
  refine top_unique fun f _ => mem_of_coord_witnesses hnc hs f fun i j hij => ?_
  have he : i = j := by
    by_contra hn
    exact h ⟨i, j, hn, hij⟩
  subst j
  obtain ⟨d, hd⟩ := hs i (f i)
  exact ⟨d, hd, hd⟩

/-- A subdirect subgroup is a product indexed by its coordinate classes.
The equivalence evaluates at a representative of each class. -/
noncomputable def subdirectCoordinateClassMulEquiv [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (S : Subgroup (ι → T))
    (hs : ∀ i, Function.Surjective (fun d : S => d.val i)) :
    S ≃* (Quotient (coordinateSetoid S) → T) := by
  classical
  let r := coordinateSetoid S
  let e : S →* (Quotient r → T) :=
    { toFun := fun s q => s.val q.out
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective e ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    funext i
    exact coord_eq_of_agree (Quotient.exact (Quotient.out_eq (Quotient.mk r i)))
      (congrFun he (Quotient.mk r i))
  · intro f
    choose d hd using fun q : Quotient r => hs q.out (f q)
    let g (i : ι) := (d (Quotient.mk r i)).val i
    have hg : g ∈ S := mem_of_coord_witnesses hnc hs g (fun i j hij =>
      ⟨d (Quotient.mk r i), rfl, by rw [show Quotient.mk r i = Quotient.mk r j from Quotient.sound hij]⟩)
    refine ⟨⟨g, hg⟩, funext fun q => ?_⟩
    have h := hd q
    change (d q).val q.out = f q at h
    change (d (Quotient.mk r q.out)).val q.out = f q
    rw [Quotient.out_eq, h]

private def refineCoords (D : Subgroup (ι → T)) (r : Setoid ι) : Subgroup (ι → T) where
  carrier := {f | ∀ i j, r i j → ∃ d : D, d.val i = f i ∧ d.val j = f j}
  one_mem' := fun _ _ _ => ⟨1, rfl, rfl⟩
  mul_mem' := by
    intro f g hf hg i j hij
    obtain ⟨d, hdi, hdj⟩ := hf i j hij
    obtain ⟨e, hei, hej⟩ := hg i j hij
    exact ⟨d * e, congrArg₂ (· * ·) hdi hei, congrArg₂ (· * ·) hdj hej⟩
  inv_mem' := by
    intro f hf i j hij
    obtain ⟨d, hdi, hdj⟩ := hf i j hij
    exact ⟨d⁻¹, congrArg Inv.inv hdi, congrArg Inv.inv hdj⟩

private lemma le_refineCoords (D : Subgroup (ι → T)) (r : Setoid ι) :
    D ≤ refineCoords D r :=
  fun f hf _ _ _ => ⟨⟨f, hf⟩, rfl, rfl⟩

private lemma refineCoords_antitone (D : Subgroup (ι → T)) {r s : Setoid ι} (h : r ≤ s) :
    refineCoords D s ≤ refineCoords D r :=
  fun _ hf i j hij => hf i j (h hij)

private lemma coordSetoid_refineCoords_of_nontrivial_projections {D : Subgroup (ι → T)}
    (hs : ∀ i, ∃ d : D, d.val i ≠ 1)
    {r : Setoid ι} (hr : r ≤ coordinateSetoid D) :
    coordinateSetoid (refineCoords D r) = r := by
  classical
  refine le_antisymm ?_ ?_
  · intro i j hij
    by_contra hn
    obtain ⟨d, hd⟩ := hs j
    let f : ι → T := fun k => if r i k then 1 else d.val k
    have hf : f ∈ refineCoords D r := by
      intro a b hab
      by_cases ha : r i a
      · have hb := r.iseqv.trans ha hab
        exact ⟨1, by simp [f, ha], by simp [f, hb]⟩
      · have hb : ¬ r i b := fun h => ha (r.iseqv.trans h (r.iseqv.symm hab))
        exact ⟨d, by simp [f, ha], by simp [f, hb]⟩
    have hfi : f i = 1 := if_pos (r.iseqv.refl i)
    have hfj : f j = d.val j := if_neg hn
    exact hd (hfj.symm.trans (((coordSetoid_iff _ _ _).mp hij ⟨f, hf⟩).mp hfi))
  · intro i j hij
    refine (coordSetoid_iff _ _ _).mpr fun f => ?_
    obtain ⟨d, hdi, hdj⟩ := f.property i j hij
    rw [← hdi, ← hdj]
    exact (coordSetoid_iff _ _ _).mp (hr hij) d

private lemma coordSetoid_refineCoords [Nontrivial T] {D : Subgroup (ι → T)}
    (hs : ∀ i, Function.Surjective (coordEval D i))
    {r : Setoid ι} (hr : r ≤ coordinateSetoid D) :
    coordinateSetoid (refineCoords D r) = r := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  refine coordSetoid_refineCoords_of_nontrivial_projections (fun i => ?_) hr
  obtain ⟨d, hd⟩ := hs i t
  exact ⟨d, hd.trans_ne ht⟩

private lemma refineCoords_coordSetoid [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {D E : Subgroup (ι → T)} (h : D ≤ E)
    (hs : ∀ i, Function.Surjective (coordEval D i)) :
    refineCoords D (coordinateSetoid E) = E := by
  refine le_antisymm (fun f hf => ?_) (fun f hf i j hij => ?_)
  · have hE (i : ι) : Function.Surjective (coordEval E i) := fun t => by
      obtain ⟨d, hd⟩ := hs i t
      exact ⟨⟨d.val, h d.property⟩, hd⟩
    apply mem_of_coord_witnesses hnc hE f
    intro i j hij
    obtain ⟨d, hdi, hdj⟩ := hf i j hij
    exact ⟨⟨d.val, h d.property⟩, hdi, hdj⟩
  · obtain ⟨d, hd⟩ := hs i (f i)
    exact ⟨d, hd, coord_eq_of_agree hij (x := ⟨d.val, h d.property⟩) (y := ⟨f, hf⟩) hd⟩

/-- Overgroups of a subdirect subgroup of a finite power of a nonabelian simple group
correspond, in reverse order, to refinements of its coordinate partition. -/
def coordinatePartitionOrderIso [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (D : Subgroup (ι → T)) (hs : ∀ i : ι, Function.Surjective (fun d : D => d.val i)) :
    Set.Ici D ≃o (Set.Iic (coordinateSetoid D))ᵒᵈ where
  toFun E := ⟨coordinateSetoid E.val, coordSetoid_antitone E.property⟩
  invFun r := ⟨refineCoords D r.val, le_refineCoords D r.val⟩
  left_inv E := Subtype.ext (refineCoords_coordSetoid hnc E.property hs)
  right_inv r := Subtype.ext (coordSetoid_refineCoords hs r.property)
  map_rel_iff' {E F} := by
    change coordinateSetoid F.val ≤ coordinateSetoid E.val ↔ E.val ≤ F.val
    refine ⟨fun h => ?_, coordSetoid_antitone⟩
    simpa only [refineCoords_coordSetoid hnc E.property hs,
      refineCoords_coordSetoid hnc F.property hs] using refineCoords_antitone D h

end Subdirect

section Invariant

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

/-- Every element of the acting group preserves the equivalence relation. -/
def PreservesSetoid (A : Type*) {ι : Type*} [SMul A ι] (r : Setoid ι) : Prop :=
  ∀ (a : A) ⦃i j : ι⦄, r i j → r (a • i) (a • j)

private lemma invariant_coordinateSetoid (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (E : Subgroup (ι → T)) (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) :
    PreservesSetoid A (coordinateSetoid E) := by
  intro a i j hij
  obtain ⟨α, hα⟩ := hφ a i
  obtain ⟨β, hβ⟩ := hφ a j
  refine (coordSetoid_iff E _ _).mpr fun f => ?_
  let w : E := ⟨φ a⁻¹ f.val, hE a⁻¹ f.property⟩
  have hw : φ a w.val = f.val := by
    change (φ a * φ a⁻¹) f.val = f.val
    rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hi := hα w.val
  have hj := hβ w.val
  rw [hw] at hi hj
  rw [hi, hj]
  have he : α (w.val i) = α 1 ↔ β (w.val j) = β 1 :=
    α.injective.eq_iff.trans (((coordSetoid_iff E i j).mp hij w).trans β.injective.eq_iff.symm)
  simpa only [map_one] using he

private lemma invariant_refineCoords (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (D : Subgroup (ι → T)) (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D)
    {r : Setoid ι} (hr : PreservesSetoid A r) :
    ∀ (a : A) ⦃f⦄, f ∈ refineCoords D r → φ a f ∈ refineCoords D r := by
  intro a f hf i j hij
  obtain ⟨d, hi, hj⟩ := hf _ _ (hr a⁻¹ hij)
  refine ⟨⟨φ a d.val, hD a d.property⟩, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := hφ a (a⁻¹ • i)
    have he (g : ι → T) : φ a g i = α (g (a⁻¹ • i)) := by
      simpa only [smul_inv_smul] using hα g
    change φ a d.val i = φ a f i
    rw [he, he, hi]
  · obtain ⟨α, hα⟩ := hφ a (a⁻¹ • j)
    have he (g : ι → T) : φ a g j = α (g (a⁻¹ • j)) := by
      simpa only [smul_inv_smul] using hα g
    change φ a d.val j = φ a f j
    rw [he, he, hj]

/-- The coordinate partition correspondence restricts to invariant subgroups and partitions. -/
def invariantCoordinatePartitionOrderIso [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (D : Subgroup (ι → T)) (hs : ∀ i : ι, Function.Surjective (fun d : D => d.val i))
    (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D) :
    {E : Subgroup (ι → T) // D ≤ E ∧ ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E} ≃o
      {r : Setoid ι // r ≤ coordinateSetoid D ∧ PreservesSetoid A r}ᵒᵈ where
  toFun E := ⟨coordinateSetoid E.val,
    coordSetoid_antitone E.property.1, invariant_coordinateSetoid φ hφ E.val E.property.2⟩
  invFun r := ⟨refineCoords D r.val, le_refineCoords D r.val,
    invariant_refineCoords φ hφ D hD r.property.2⟩
  left_inv E := Subtype.ext (refineCoords_coordSetoid hnc E.property.1 hs)
  right_inv r := Subtype.ext (coordSetoid_refineCoords hs r.property.1)
  map_rel_iff' {E F} := (coordinatePartitionOrderIso hnc D hs).le_iff_le
    (x := ⟨E.val, E.property.1⟩) (y := ⟨F.val, F.property.1⟩)

end Invariant

section SetoidBlocks

variable {A ι : Type*} [Group A] [MulAction A ι]

private def setoidClass (r : Setoid ι) (i : ι) : Set ι := {j | r i j}

private lemma smul_setoidClass {r : Setoid ι} (hr : PreservesSetoid A r) (g : A) (a : ι) :
    g • setoidClass r a = setoidClass r (g • a) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hr g hy
  · intro hx
    refine ⟨g⁻¹ • x, ?_, smul_inv_smul _ _⟩
    have h := hr g⁻¹ hx
    rw [inv_smul_smul] at h
    exact h

/-- In a finite transitive action preserving a partition, the number of points
is the product of the number of classes and the size of any class. -/
theorem card_eq_card_quotient_mul_card_class [Finite ι] [MulAction.IsPretransitive A ι]
    {r : Setoid ι} (hr : PreservesSetoid A r) (i : ι) :
    Nat.card ι = Nat.card (Quotient r) * Nat.card {j : ι // r i j} := by
  classical
  let _ := Fintype.ofFinite (Quotient r)
  have hfiber (q : Quotient r) :
      Nat.card {x : ι // Quotient.mk r x = q} = Nat.card {x : ι // r i x} := by
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A j i
    let e : {x : ι // Quotient.mk r x = Quotient.mk r j} ≃ {x : ι // r i x} :=
      { toFun := fun x => ⟨g • x.val, hg ▸ hr g (Quotient.exact x.property.symm)⟩
        invFun := fun x => ⟨g⁻¹ • x.val, Quotient.sound (r.symm (by
          have h := hr g⁻¹ x.property
          have hg' : g⁻¹ • i = j := by rw [← hg, inv_smul_smul]
          simpa only [hg'] using h))⟩
        left_inv := fun x => Subtype.ext (inv_smul_smul g x.val)
        right_inv := fun x => Subtype.ext (smul_inv_smul g x.val) }
    exact Nat.card_congr e
  calc
    Nat.card ι = Nat.card (Σ q : Quotient r, {x : ι // Quotient.mk r x = q}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
    _ = ∑ q : Quotient r, Nat.card {x : ι // Quotient.mk r x = q} := Nat.card_sigma
    _ = _ := by simp [hfiber, Nat.card_eq_fintype_card]

private lemma isBlock_setoidClass {r : Setoid ι} (hr : PreservesSetoid A r) (a : ι) :
    MulAction.IsBlock A (setoidClass r a) := by
  rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
  rintro g h ⟨x, hx, hx'⟩
  simp only [smul_setoidClass hr] at hx hx' ⊢
  have hgh : r (g • a) (h • a) := r.iseqv.trans hx (r.iseqv.symm hx')
  exact Set.ext fun y => ⟨r.iseqv.trans (r.iseqv.symm hgh), r.iseqv.trans hgh⟩

variable [MulAction.IsPretransitive A ι]

private def setoidOfBlock {B : Set ι} (hB : MulAction.IsBlock A B) {a : ι} (ha : a ∈ B) :
    Setoid ι where
  r x y := ∃ g : A, x ∈ g • B ∧ y ∈ g • B
  iseqv := {
    refl x := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A a x
      exact ⟨g, Set.smul_mem_smul_set ha, Set.smul_mem_smul_set ha⟩
    symm := fun ⟨g, hx, hy⟩ => ⟨g, hy, hx⟩
    trans := by
      rintro x y z ⟨g, hx, hy⟩ ⟨h, hy', hz⟩
      have he := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hB) ⟨y, hy, hy'⟩
      exact ⟨g, hx, he.symm ▸ hz⟩ }

private lemma preserves_setoidOfBlock {B : Set ι} (hB : MulAction.IsBlock A B) {a : ι}
    (ha : a ∈ B) : PreservesSetoid A (setoidOfBlock hB ha) := by
  rintro g x y ⟨h, hx, hy⟩
  refine ⟨g * h, ?_, ?_⟩
  · rw [mul_smul]
    exact Set.smul_mem_smul_set hx
  · rw [mul_smul]
    exact Set.smul_mem_smul_set hy

private lemma setoidClass_setoidOfBlock {B : Set ι} (hB : MulAction.IsBlock A B) {a : ι}
    (ha : a ∈ B) : setoidClass (setoidOfBlock hB ha) a = B := by
  ext x
  constructor
  · rintro ⟨g, hga, hx⟩
    have he := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hB)
      (g₁ := g) (g₂ := 1) ⟨a, hga, by simpa only [one_smul] using ha⟩
    rw [one_smul] at he
    exact he ▸ hx
  · intro hx
    exact ⟨1, by simpa only [one_smul] using ha, by simpa only [one_smul] using hx⟩

private lemma setoid_le_iff_class_subset {r s : Setoid ι}
    (hr : PreservesSetoid A r) (hs : PreservesSetoid A s) (a : ι) :
    r ≤ s ↔ setoidClass r a ⊆ setoidClass s a := by
  refine ⟨fun h _ hx => h hx, fun h x y hxy => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A a x
  have hx := hr g⁻¹ hxy
  rw [inv_smul_smul] at hx
  have hy : s a (g⁻¹ • y) := h hx
  have hz := hs g hy
  rwa [smul_inv_smul] at hz

private def invariantSetoidBlockOrderIso (a : ι) :
    {r : Setoid ι // PreservesSetoid A r} ≃o {B : Set ι // a ∈ B ∧ MulAction.IsBlock A B} where
  toFun r := ⟨setoidClass r.val a, r.val.iseqv.refl a, isBlock_setoidClass r.property a⟩
  invFun B := ⟨setoidOfBlock B.property.2 B.property.1,
    preserves_setoidOfBlock B.property.2 B.property.1⟩
  left_inv r := by
    apply Subtype.ext
    have ha : a ∈ setoidClass r.val a := r.val.iseqv.refl a
    change setoidOfBlock (isBlock_setoidClass r.property a) ha = r.val
    have h := preserves_setoidOfBlock (isBlock_setoidClass r.property a) ha
    have he := setoidClass_setoidOfBlock (isBlock_setoidClass r.property a) ha
    apply le_antisymm
    · exact (setoid_le_iff_class_subset h r.property a).mpr he.le
    · exact (setoid_le_iff_class_subset r.property h a).mpr he.ge
  right_inv B := Subtype.ext (setoidClass_setoidOfBlock B.property.2 B.property.1)
  map_rel_iff' {r s} := (setoid_le_iff_class_subset r.property s.property a).symm

/-- Invariant refinements of a partition of a transitive set form a subgroup interval. -/
theorem exists_invariantSetoidOrderIso (a : ι) (r : Setoid ι) (hr : PreservesSetoid A r) :
    ∃ L : Subgroup A, MulAction.stabilizer A a ≤ L ∧ Nonempty
      ({s : Setoid ι // s ≤ r ∧ PreservesSetoid A s} ≃o Set.Icc (MulAction.stabilizer A a) L) := by
  let e := (invariantSetoidBlockOrderIso (A := A) a).trans
    (MulAction.block_stabilizerOrderIso A a)
  let R : {s : Setoid ι // PreservesSetoid A s} := ⟨r, hr⟩
  refine ⟨(e R).val, (e R).property, ⟨{
    toFun s := ⟨(e ⟨s.val, s.property.2⟩).val, (e ⟨s.val, s.property.2⟩).property,
      (e.monotone (show ⟨s.val, s.property.2⟩ ≤ R from s.property.1))⟩
    invFun M := by
      let S : Set.Ici (MulAction.stabilizer A a) := ⟨M.val, M.property.1⟩
      have h : e.symm S ≤ R := by
        have hle : S ≤ e R := M.property.2
        simpa only [e.symm_apply_apply] using e.symm.monotone hle
      exact ⟨(e.symm S).val, h, (e.symm S).property⟩
    left_inv s := by
      apply Subtype.ext
      exact congrArg (fun z : {s : Setoid ι // PreservesSetoid A s} => z.val)
        (e.symm_apply_apply ⟨s.val, s.property.2⟩)
    right_inv M := by
      apply Subtype.ext
      exact congrArg (fun z : Set.Ici (MulAction.stabilizer A a) => z.val)
        (e.apply_symm_apply ⟨M.val, M.property.1⟩)
    map_rel_iff' {s t} := e.le_iff_le (x := ⟨s.val, s.property.2⟩) (y := ⟨t.val, t.property.2⟩) }⟩⟩

end SetoidBlocks

private def vertexFace (i : ZMod 4) : P4 := ⟨{i}, Or.inr (Or.inl ⟨i, rfl⟩)⟩
private def edgeFace (i : ZMod 4) : P4 := ⟨{i, i + 1}, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))⟩

private def dualFace (f : P4) : P4 :=
  if f.val = emptyFace.val then fullFace
  else if f.val = fullFace.val then emptyFace
  else if f.val = (vertexFace 0).val then edgeFace 0
  else if f.val = (vertexFace 1).val then edgeFace 3
  else if f.val = (vertexFace 2).val then edgeFace 2
  else if f.val = (vertexFace 3).val then edgeFace 1
  else if f.val = (edgeFace 0).val then vertexFace 0
  else if f.val = (edgeFace 1).val then vertexFace 3
  else if f.val = (edgeFace 2).val then vertexFace 2
  else vertexFace 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma dualFace_involutive : ∀ f : P4, dualFace (dualFace f) = f := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma dualFace_le_iff : ∀ f g : P4, dualFace g ≤ dualFace f ↔ f ≤ g := by decide

private def squareDual : P4 ≃o P4ᵒᵈ where
  toFun := dualFace
  invFun := dualFace
  left_inv := dualFace_involutive
  right_inv := dualFace_involutive
  map_rel_iff' := fun {f g} => dualFace_le_iff f g

private def subgroupIntervalOrderIso {K L : Subgroup G} (h : K ≤ L) :
    Set.Icc (K.subgroupOf L) ⊤ ≃o Set.Icc K L where
  toFun M := ⟨M.val.map L.subtype, by
    calc
      K = (K.subgroupOf L).map L.subtype := (Subgroup.map_subgroupOf_eq_of_le h).symm
      _ ≤ M.val.map L.subtype := Subgroup.map_mono M.property.1,
    Subgroup.map_subtype_le M.val⟩
  invFun M := inInterval (K.subgroupOf L) (M.val.subgroupOf L)
    (Subgroup.comap_mono M.property.1)
  left_inv M := Subtype.ext (Subgroup.comap_map_eq_self_of_injective L.subtype_injective M.val)
  right_inv M := Subtype.ext (Subgroup.map_subgroupOf_eq_of_le M.property.2)
  map_rel_iff' := Subgroup.map_subtype_le_map_subtype

section NormalPower

variable {ι T : Type*} [Group T]

/-- Conjugation on a normal subgroup, expressed in coordinates of a direct product. -/
def conjugationOnPower (N : Subgroup G) [N.Normal] (e : N ≃* (ι → T)) :
    G →* MulAut (ι → T) where
  toFun g := (e.symm.trans (MulAut.conjNormal g)).trans e
  map_one' := by
    apply MulEquiv.ext
    intro f
    change e (MulAut.conjNormal (1 : G) (e.symm f)) = f
    rw [map_one, MulAut.one_apply, e.apply_symm_apply]
  map_mul' g h := by
    apply MulEquiv.ext
    intro f
    change e (MulAut.conjNormal (g * h) (e.symm f)) =
      e (MulAut.conjNormal g (e.symm (e (MulAut.conjNormal h (e.symm f)))))
    rw [map_mul, MulAut.mul_apply, e.symm_apply_apply]

private lemma conjugationOnPower_apply (N : Subgroup G) [N.Normal]
    (e : N ≃* (ι → T)) (g : G) (x : N) :
    conjugationOnPower N e g (e x) = e (MulAut.conjNormal g x) := by
  change e (MulAut.conjNormal g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

private lemma invariant_subgroupOf_normalPower (N : Subgroup G) [N.Normal]
    (e : N ≃* (ι → T)) (a : H) {f : ι → T} (hf : f ∈ e.mapSubgroup (H.subgroupOf N)) :
    conjugationOnPower N e a.val f ∈ e.mapSubgroup (H.subgroupOf N) := by
  have hx : (e.symm f).val ∈ H := (Subgroup.mem_map_equiv.mp hf : e.symm f ∈ H.subgroupOf N)
  rw [← e.apply_symm_apply f, conjugationOnPower_apply]
  apply (Subgroup.mem_map_iff_mem e.injective).mpr
  change a.val * (e.symm f).val * a.val⁻¹ ∈ H
  exact H.mul_mem (H.mul_mem a.property hx) (H.inv_mem a.property)

private theorem invariantNormalPowerOrderIso (N : Subgroup G) [N.Normal]
    (hHN : H ⊔ N = ⊤) (e : N ≃* (ι → T)) :
    Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o
      {E : Subgroup (ι → T) // e.mapSubgroup (H.subgroupOf N) ≤ E ∧
        ∀ (a : H) ⦃f⦄, f ∈ E → conjugationOnPower N e a.val f ∈ E}) := by
  obtain ⟨v⟩ := invariantSubgroupInterval N hHN
  let s := e.symm.mapSubgroup.trans (Subgroup.MapSubtype.orderIso N)
  let D := e.mapSubgroup (H.subgroupOf N)
  have hm (E : Subgroup (ι → T)) (x : N) : x.val ∈ (s E).val ↔ e x ∈ E := by
    change N.subtype x ∈ (E.map e.symm.toMonoidHom).map N.subtype ↔ _
    rw [Subgroup.mem_map_iff_mem N.subtype_injective, Subgroup.mem_map_equiv, MulEquiv.symm_symm]
  have hD (x : N) : e x ∈ D ↔ x.val ∈ H := by
    change e x ∈ (H.subgroupOf N).map e.toMonoidHom ↔ x ∈ H.subgroupOf N
    exact Subgroup.mem_map_iff_mem e.injective
  have hle (E : Subgroup (ι → T)) : D ≤ E ↔ H ⊓ N ≤ (s E).val := by
    constructor
    · rintro h x ⟨hxH, hxN⟩
      exact (hm E ⟨x, hxN⟩).mpr (h ((hD ⟨x, hxN⟩).mpr hxH))
    · intro h f hf
      let x : N := e.symm f
      have hx : e x = f := e.apply_symm_apply f
      have hxH : x.val ∈ H := (hD x).mp (hx.symm ▸ hf)
      exact hx ▸ (hm E x).mp (h ⟨hxH, x.property⟩)
  have hnorm (E : Subgroup (ι → T)) :
      (∀ (a : H) ⦃f⦄, f ∈ E → conjugationOnPower N e a.val f ∈ E) ↔
        H ≤ Subgroup.normalizer ((s E).val : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    constructor
    · intro hinv a ha x hx
      let xN : N := ⟨x, (s E).property hx⟩
      have hc := hinv ⟨a, ha⟩ ((hm E xN).mp hx)
      rw [conjugationOnPower_apply] at hc
      exact (hm E (MulAut.conjNormal a xN)).mpr hc
    · intro h a f hf
      let x : N := e.symm f
      have hx : e x = f := e.apply_symm_apply f
      rw [← hx, conjugationOnPower_apply]
      exact (hm E (MulAut.conjNormal a.val x)).mp (h a.val a.property x.val
        ((hm E x).mpr (hx.symm ▸ hf)))
  refine ⟨v.trans ({
    toFun K := by
      let K' : {J : Subgroup G // J ≤ N} := ⟨K.val, K.property.1⟩
      have he : (s (s.symm K')).val = K.val := congrArg Subtype.val (s.apply_symm_apply K')
      exact ⟨s.symm K', (hle _).mpr (he.symm ▸ K.property.2.1),
        (hnorm _).mpr (he.symm ▸ K.property.2.2)⟩
    invFun E := ⟨(s E.val).val, (s E.val).property,
      (hle E.val).mp E.property.1, (hnorm E.val).mp E.property.2⟩
    left_inv K := by
      apply Subtype.ext
      exact congrArg (fun z : {J : Subgroup G // J ≤ N} => z.val)
        (s.apply_symm_apply ⟨K.val, K.property.1⟩)
    right_inv E := Subtype.ext (s.symm_apply_apply E.val)
    map_rel_iff' {K L} := s.symm.le_iff_le (x := ⟨K.val, K.property.1⟩)
      (y := ⟨L.val, L.property.1⟩) })⟩

universe u

/-- A subdirect normal-power model with transitive coordinate action gives a smaller realization. -/
theorem exists_smaller_square_of_subdirect_model {Q : Type u} [Group Q] [Finite Q]
    {K : Subgroup Q} (sq : Set.Icc K (⊤ : Subgroup Q) ≃o P4)
    [Finite ι] [Nonempty ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (N : Subgroup Q) [N.Normal] (hKN : K ⊔ N = ⊤) (e : N ≃* (ι → T))
    [MulAction K ι] [MulAction.IsPretransitive K ι]
    (hφ : ∀ (a : K) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i))
    (hs : ∀ i : ι, Function.Surjective
      (fun d : e.mapSubgroup (K.subgroupOf N) => d.val i)) :
    ∃ (Q' : Type u) (_ : Group Q') (_ : Finite Q') (K' : Subgroup Q'),
      Nat.card Q' < Nat.card Q ∧ Nonempty (Set.Icc K' (⊤ : Subgroup Q') ≃o P4) := by
  let D := e.mapSubgroup (K.subgroupOf N)
  let φ := (conjugationOnPower N e).comp K.subtype
  obtain ⟨v⟩ := invariantNormalPowerOrderIso N hKN e
  have hD : ∀ (a : K) ⦃f⦄, f ∈ D → φ a f ∈ D := invariant_subgroupOf_normalPower N e
  let w := invariantCoordinatePartitionOrderIso hnc φ hφ D hs hD
  let a : ι := Classical.choice inferInstance
  obtain ⟨L, hKL, ⟨z⟩⟩ := exists_invariantSetoidOrderIso a (coordinateSetoid D)
    (invariant_coordinateSetoid φ hφ D hD)
  let L' := (MulAction.stabilizer K a).subgroupOf L
  have hK : K ≠ ⊤ := by
    obtain ⟨M, hKM, hM⟩ := exists_intermediate sq
    exact (hKM.trans hM).ne
  have hc : Nat.card K < Nat.card Q := by
    let := Fintype.ofFinite K
    let := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective K.subtype K.subtype_injective
    exact fun h => hK (top_unique fun x _ => by
      obtain ⟨y, rfl⟩ := h x
      exact y.property)
  refine ⟨L, inferInstance, inferInstance, L',
    (Nat.card_le_card_of_injective L.subtype L.subtype_injective).trans_lt hc, ⟨?_⟩⟩
  exact (subgroupIntervalOrderIso hKL).trans
    (z.symm.trans ((v.trans w).symm.dual.trans (sq.dual.trans squareDual.symm)))

end NormalPower

section CoordinateAction

variable {ι T : Type*} [Group T] [IsSimpleGroup T] [Finite ι]

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FiniteSimpleGroup/ScottLemma.lean
private lemma exists_coordinate_factor (hnc : ¬ IsMulCommutative T)
    (f : (ι → T) →* T) (hf : Function.Surjective f) :
    ∃ i : ι, ∃ α : MulAut T, ∀ x, f x = α (x i) := by
  classical
  let F (i : ι) := f.comp (MonoidHom.mulSingle (fun _ : ι => T) i)
  have hnormal (i : ι) : (F i).range.Normal := by
    let M := (MonoidHom.mulSingle (fun _ : ι => T) i).range
    have hM : M.Normal := by
      constructor
      rintro _ ⟨t, rfl⟩ g
      refine ⟨g i * t * (g i)⁻¹, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [MonoidHom.range_comp]
    exact hM.map _ hf
  have hex : ∃ i, (F i).range = ⊤ := by
    by_contra! h
    have he : f = 1 := by
      apply MonoidHom.pi_ext
      intro i x
      have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (F i).range (hnormal i)).resolve_right (h i)
      have hx : f (Pi.mulSingle i x) ∈ (F i).range := ⟨x, rfl⟩
      rwa [hb, Subgroup.mem_bot] at hx
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨x, hx⟩ := hf t
    exact ht (hx.symm.trans (he ▸ rfl))
  obtain ⟨i, hi⟩ := hex
  have hi_surj := MonoidHom.range_eq_top.mp hi
  have hi_inj : Function.Injective (F i) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (F i).ker inferInstance with h | h
    · exact h
    · obtain ⟨t, ht⟩ := exists_ne (1 : T)
      obtain ⟨x, hx⟩ := hi_surj t
      exact (ht (hx.symm.trans (show x ∈ (F i).ker from h.symm ▸ Subgroup.mem_top x))).elim
  let α : MulAut T := MulEquiv.ofBijective (F i) ⟨hi_inj, hi_surj⟩
  have hF (j : ι) (hji : j ≠ i) : (F j).range = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (F j).range (hnormal j)).resolve_right ?_
    intro hj
    apply hnc
    constructor
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := hi_surj x
    obtain ⟨b, rfl⟩ := MonoidHom.range_eq_top.mp hj y
    exact (Pi.mulSingle_commute hji.symm a b).map f
  have he : f = α.toMonoidHom.comp (Pi.evalMonoidHom (fun _ : ι => T) i) := by
    apply MonoidHom.pi_ext
    intro j x
    change F j x = α (Pi.mulSingle (M := fun _ : ι => T) j x i)
    by_cases h : i = j
    · subst j
      rw [Pi.mulSingle_eq_same]
      rfl
    · rw [Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) h x, map_one]
      have hx : F j x ∈ (F j).range := ⟨x, rfl⟩
      rwa [hF j (Ne.symm h), Subgroup.mem_bot] at hx
  exact ⟨i, α, fun x => DFunLike.congr_fun he x⟩

omit [Finite ι] in
private lemma coordinate_factor_unique {f : (ι → T) → T} {i j : ι}
    {α β : MulAut T} (hi : ∀ x, f x = α (x i)) (hj : ∀ x, f x = β (x j)) : i = j := by
  classical
  by_contra h
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have he := (hi (Pi.mulSingle i t)).symm.trans (hj (Pi.mulSingle i t))
  rw [Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) (Ne.symm h) t, map_one] at he
  exact ht (α.injective (he.trans α.map_one.symm))

private lemma exists_automorphism_coordinate_factor (hnc : ¬ IsMulCommutative T)
    (a : MulAut (ι → T)) (i : ι) : ∃ j : ι, ∃ α : MulAut T, ∀ f, a f i = α (f j) := by
  let f := (Pi.evalMonoidHom (fun _ : ι => T) i).comp a.toMonoidHom
  exact exists_coordinate_factor hnc f (fun t => ⟨a.symm (fun _ => t), by
    change a (a.symm (fun _ => t)) i = t
    rw [a.apply_symm_apply]⟩)

private noncomputable def coordinateSource (hnc : ¬ IsMulCommutative T)
    (a : MulAut (ι → T)) (i : ι) : ι := (exists_automorphism_coordinate_factor hnc a i).choose

private lemma coordinateSource_spec (hnc : ¬ IsMulCommutative T)
    (a : MulAut (ι → T)) (i : ι) :
    ∃ α : MulAut T, ∀ f, a f i = α (f (coordinateSource hnc a i)) :=
  (exists_automorphism_coordinate_factor hnc a i).choose_spec

private lemma coordinateSource_one (hnc : ¬ IsMulCommutative T) (i : ι) :
    coordinateSource hnc (1 : MulAut (ι → T)) i = i := by
  obtain ⟨α, hα⟩ := coordinateSource_spec hnc (1 : MulAut (ι → T)) i
  exact coordinate_factor_unique hα (β := 1) (fun _ => rfl)

private lemma coordinateSource_mul (hnc : ¬ IsMulCommutative T) (a b : MulAut (ι → T)) (i : ι) :
    coordinateSource hnc (a * b) i = coordinateSource hnc b (coordinateSource hnc a i) := by
  obtain ⟨α, hα⟩ := coordinateSource_spec hnc a i
  obtain ⟨β, hβ⟩ := coordinateSource_spec hnc b (coordinateSource hnc a i)
  obtain ⟨γ, hγ⟩ := coordinateSource_spec hnc (a * b) i
  refine coordinate_factor_unique hγ (β := α * β) fun f => ?_
  rw [MulAut.mul_apply, hα, hβ, MulAut.mul_apply]

/-- The permutation action of automorphisms of a finite power of a nonabelian simple group
on its coordinates. -/
noncomputable abbrev automorphismCoordinateAction (hnc : ¬ IsMulCommutative T) :
    MulAction (MulAut (ι → T)) ι where
  smul a i := coordinateSource hnc a⁻¹ i
  one_smul i := by
    change coordinateSource hnc (1 : MulAut (ι → T))⁻¹ i = i
    rw [inv_one, coordinateSource_one]
  mul_smul a b i := by
    change coordinateSource hnc (a * b)⁻¹ i =
      coordinateSource hnc a⁻¹ (coordinateSource hnc b⁻¹ i)
    rw [mul_inv_rev, coordinateSource_mul]

theorem automorphismCoordinateAction_spec (hnc : ¬ IsMulCommutative T)
    (a : MulAut (ι → T)) (i : ι) :
    let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
    ∃ α : MulAut T, ∀ f, a f (a • i) = α (f i) := by
  intro
  change ∃ α : MulAut T, ∀ f, a f (coordinateSource hnc a⁻¹ i) = α (f i)
  have h : coordinateSource hnc a (coordinateSource hnc a⁻¹ i) = i := by
    rw [← coordinateSource_mul, inv_mul_cancel, coordinateSource_one]
  simpa only [h] using coordinateSource_spec hnc a (coordinateSource hnc a⁻¹ i)

end CoordinateAction

section SocleAction

variable {ι T : Type*} [Group T]

private def supportedOn (S : Set ι) : Subgroup (ι → T) where
  carrier := {f | ∀ i, i ∉ S → f i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg i hi
    change f i * g i = 1
    rw [hf i hi, hg i hi, one_mul]
  inv_mem' := by
    intro f hf i hi
    change (f i)⁻¹ = 1
    rw [hf i hi, inv_one]

private lemma isPretransitive_of_least_normal_power {Q : Type*} [Group Q]
    [Nontrivial T] (N : Subgroup Q) [N.Normal]
    (hN : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    [MulAction Q ι]
    (hφ : ∀ (g : Q) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i)) :
    MulAction.IsPretransitive Q ι := by
  classical
  constructor
  intro i j
  let S := MulAction.orbit Q i
  let f := N.subtype.comp e.symm.toMonoidHom
  let M := (supportedOn (T := T) S).map f
  have hfinj : Function.Injective f := N.subtype_injective.comp e.symm.injective
  have hf (g : Q) (x : ι → T) : f (conjugationOnPower N e g x) = g * f x * g⁻¹ := by
    change (e.symm (e (MulAut.conjNormal g (e.symm x)))).val = _
    rw [e.symm_apply_apply]
    rfl
  have hm : M.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨conjugationOnPower N e g x, ?_, hf g x⟩
    intro k hk
    let b := g⁻¹ • k
    have hb : g • b = k := smul_inv_smul _ _
    have hnb : b ∉ S := by
      rintro ⟨y, hy⟩
      change y • i = b at hy
      apply hk
      refine ⟨g * y, ?_⟩
      change (g * y) • i = k
      rw [mul_smul, hy, hb]
    obtain ⟨α, hα⟩ := hφ g b
    rw [← hb, hα, hx b hnb, map_one]
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hsingle : Pi.mulSingle (M := fun _ : ι => T) i t ∈ supportedOn S := by
    intro k hk
    have hki : k ≠ i := fun h => hk (h.symm ▸ MulAction.mem_orbit_self i)
    exact Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hki t
  have hmb : M ≠ ⊥ := by
    intro he
    have hmem : f (Pi.mulSingle (M := fun _ : ι => T) i t) ∈ M := ⟨_, hsingle, rfl⟩
    rw [he, Subgroup.mem_bot, ← map_one f] at hmem
    have hi := congrFun (hfinj hmem) i
    exact ht (by simpa using hi)
  have hj : f (Pi.mulSingle (M := fun _ : ι => T) j t) ∈ M :=
    hN M hm hmb (e.symm (Pi.mulSingle (M := fun _ : ι => T) j t)).property
  have hj' := (Subgroup.mem_map_iff_mem hfinj).mp hj
  by_contra h
  have hnt := hj' j (show j ∉ S from h)
  exact ht (by simpa using hnt)

private lemma normal_mem_fixes_coordinate {Q : Type*} [Group Q] [Nontrivial T]
    (N : Subgroup Q) [N.Normal] (e : N ≃* (ι → T))
    [MulAction Q ι] (hφ : ∀ (g : Q) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i))
    (n : N) (i : ι) : n.val • i = i := by
  classical
  by_contra hn
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨α, hα⟩ := hφ n.val i
  let f : ι → T := Pi.mulSingle i t
  have hfi : f i = t := Pi.mulSingle_eq_same _ _
  have hfn : f (n.val • i) = 1 := Pi.mulSingle_eq_of_ne hn _
  have he := hα f
  change e (MulAut.conjNormal n.val (e.symm f)) (n.val • i) = α (f i) at he
  rw [MulAut.conjNormal_val, MulAut.conj_apply, map_mul, map_mul, map_inv, e.apply_symm_apply] at he
  change e n (n.val • i) * f (n.val • i) * (e n (n.val • i))⁻¹ = α (f i) at he
  rw [hfn, hfi, mul_one, mul_inv_cancel, ← α.map_one] at he
  exact ht (α.injective he.symm)

private lemma isPretransitive_of_normal_supplement {Q : Type*} [Group Q]
    {K N : Subgroup Q} [N.Normal] (hKN : K ⊔ N = ⊤)
    [MulAction Q ι] [MulAction.IsPretransitive Q ι]
    (hfix : ∀ (n : N) (i : ι), n.val • i = i) : MulAction.IsPretransitive K ι := by
    constructor
    intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Q a b
    have hmem : g ∈ (K : Set Q) * (N : Set Q) := by
      rw [← Subgroup.mul_normal K N, hKN]
      exact Subgroup.mem_top g
    obtain ⟨k, hk, n, hn, rfl⟩ := hmem
    refine ⟨⟨k, hk⟩, ?_⟩
    change k • a = b
    rwa [mul_smul, hfix ⟨n, hn⟩ a] at hg

universe u

/-- Surjectivity onto one simple factor of a least nontrivial normal subgroup
forces a smaller realization of the square interval. -/
theorem exists_smaller_square_of_surjective_socle_projection {Q : Type u} [Group Q] [Finite Q]
    {K : Subgroup Q} (sq : Set.Icc K (⊤ : Subgroup Q) ≃o P4)
    [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (N : Subgroup Q) [N.Normal] (hKN : K ⊔ N = ⊤)
    (hN : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    (hs : ∃ i : ι, Function.Surjective
      (fun d : e.mapSubgroup (K.subgroupOf N) => d.val i)) :
    ∃ (Q' : Type u) (_ : Group Q') (_ : Finite Q') (K' : Subgroup Q'),
      Nat.card Q' < Nat.card Q ∧ Nonempty (Set.Icc K' (⊤ : Subgroup Q') ≃o P4) := by
  obtain ⟨i, hi⟩ := hs
  have : Nonempty ι := ⟨i⟩
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction Q ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : Q) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive Q ι := isPretransitive_of_least_normal_power N hN e hφ
  have hpre := isPretransitive_of_normal_supplement hKN (normal_mem_fixes_coordinate N e hφ)
  apply exists_smaller_square_of_subdirect_model sq hnc N hKN e (fun a i => hφ a.val i)
  intro j t
  obtain ⟨a, ha⟩ := hpre.exists_smul_eq i j
  obtain ⟨α, hα⟩ := hφ a.val i
  obtain ⟨d, hd⟩ := hi (α.symm t)
  change d.val i = α.symm t at hd
  refine ⟨⟨conjugationOnPower N e a.val d.val,
    invariant_subgroupOf_normalPower N e a d.property⟩, ?_⟩
  change a.val • i = j at ha
  have h := hα d.val
  rw [ha, hd, α.apply_symm_apply] at h
  exact h

end SocleAction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H2.R1.H2.lean
namespace MinimalNormalPower

open Subgroup

private theorem map_minimal_normal {A : Type*} [Group A] {K : Subgroup A}
    (hK : Minimal (fun L : Subgroup A => L.Normal ∧ L ≠ ⊥) K) (e : MulAut A) :
    Minimal (fun L : Subgroup A => L.Normal ∧ L ≠ ⊥) (K.map e.toMonoidHom) := by
  have he_inj : Function.Injective e.toMonoidHom := e.injective
  have he_surj : Function.Surjective e.toMonoidHom := e.surjective
  refine ⟨⟨MulEquiv.normal_map_iff.mpr hK.1.1, ?_⟩, ?_⟩
  · exact fun h => hK.1.2 ((map_eq_bot_iff_of_injective K he_inj).mp h)
  · intro L hL hLK
    have hc : (L.comap e.toMonoidHom).Normal := hL.1.comap _
    have hn : L.comap e.toMonoidHom ≠ ⊥ := by
      intro hz
      apply hL.2
      rw [← map_comap_eq_self_of_surjective he_surj L, hz, Subgroup.map_bot]
    have hl : L.comap e.toMonoidHom ≤ K := by
      simpa only [comap_map_eq_self_of_injective he_inj] using
        (comap_mono (f := e.toMonoidHom) hLK)
    exact (map_le_iff_le_comap).mpr (hK.2 ⟨hc, hn⟩ hl)

private theorem characteristic_eq_top {G : Type*} [Group G] {M : Subgroup G}
    (hM : Minimal (fun N : Subgroup G => N.Normal ∧ N ≠ ⊥) M)
    (L : Subgroup M) [L.Characteristic] (hne : L ≠ ⊥) : L = ⊤ := by
  let _ : M.Normal := hM.1.1
  have hn : L.map M.subtype ≠ ⊥ :=
    fun h => hne ((map_eq_bot_iff_of_injective L M.subtype_injective).mp h)
  have hEq := hM.eq_of_le ⟨inferInstance, hn⟩ (map_subtype_le L)
  apply map_injective M.subtype_injective
  rw [hEq, ← MonoidHom.range_eq_map, range_subtype]

private theorem inf_centralizer_eq_bot {A : Type*} [Group A] (H : Subgroup A)
    [IsSimpleGroup H] (hnab : ¬ IsMulCommutative H) :
    H ⊓ centralizer (H : Set A) = ⊥ := by
  have hcenter : center H = ⊥ := by
    rcases (inferInstance : (center H).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact False.elim (hnab (center_eq_top_iff.mp h))
  apply le_bot_iff.mp
  intro x hx
  have hz : (⟨x, hx.1⟩ : H) ∈ center H := by
    apply mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact mem_centralizer_iff.mp hx.2 y y.2
  rw [hcenter, mem_bot] at hz
  exact mem_bot.mpr (congrArg Subtype.val hz)

universe u

open Subgroup in
/-- The automorphism orbit of one minimal normal subgroup gives all factors. -/
theorem exists_simple_power {G : Type u} [Group G] [Finite G] {M : Subgroup G}
    (hM : Minimal (fun N : Subgroup G => N.Normal ∧ N ≠ ⊥) M)
    (hMcomm' : ¬ IsMulCommutative M) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S) (n : ℕ),
      ¬ IsMulCommutative S ∧ Nonempty (M ≃* (Fin n → S)) := by
  classical
  let _ : Nontrivial M := M.nontrivial_iff_ne_bot.mpr hM.1.2
  obtain ⟨K, hK⟩ := exists_minimal_of_wellFoundedLT
    (fun L : Subgroup M => L.Normal ∧ L ≠ ⊥) ⟨⊤, inferInstance, top_ne_bot⟩
  let ι := Set.range (fun e : MulAut M => K.map e.toMonoidHom)
  let F : ι → Subgroup M := Subtype.val
  have hrep : ∀ i : ι, ∃ e : MulAut M, K.map e.toMonoidHom = F i := fun i => i.2
  obtain ⟨e, he⟩ := Classical.skolem.mp hrep
  have facIso (i : ι) : F i ≃* K :=
    (((e i).subgroupMap K).trans (MulEquiv.subgroupCongr (he i))).symm
  have hminimal (i : ι) : Minimal (fun L : Subgroup M => L.Normal ∧ L ≠ ⊥) (F i) :=
    he i ▸ map_minimal_normal hK (e i)
  let base : ι := ⟨K, ⟨MulEquiv.refl M, by simp⟩⟩
  have base_eq : F base = K := rfl
  let L := ⨆ i, F i
  let _ : L.Characteristic := by
    apply characteristic_iff_map_le.mpr
    intro a
    change (⨆ i, F i).map a.toMonoidHom ≤ L
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro i
    let j : ι := ⟨K.map ((e i).trans a).toMonoidHom, ⟨(e i).trans a, rfl⟩⟩
    rw [← he i, map_map]
    exact le_iSup F j
  have hKL : K ≤ L := base_eq ▸ le_iSup F base
  have htop : L = ⊤ := characteristic_eq_top hM L
    (fun hz => hK.1.2 (le_bot_iff.mp (hz ▸ hKL)))
  have hdis : Pairwise (fun i j : ι => Disjoint (F i) (F j)) := by
    intro i j hij
    by_contra hd
    have hn : F i ⊓ F j ≠ ⊥ := fun h => hd (disjoint_iff.mpr h)
    let _ : (F i).Normal := (hminimal i).1.1
    let _ : (F j).Normal := (hminimal j).1.1
    exact hij (Subtype.ext (((hminimal i).eq_of_le ⟨inferInstance, hn⟩ inf_le_left).symm.trans
      ((hminimal j).eq_of_le ⟨inferInstance, hn⟩ inf_le_right)))
  have hcomm : Pairwise (fun i j : ι => ∀ x y : M, x ∈ F i → y ∈ F j → Commute x y) :=
    fun i j hij => commute_of_normal_of_disjoint (F i) (F j) (hminimal i).1.1
      (hminimal j).1.1 (hdis hij)
  have hcentral {i j : ι} (hij : i ≠ j) : F i ≤ centralizer (F j : Set M) := by
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy => (hcomm hij x y hx hy).eq.symm
  have hsimple : IsSimpleGroup K := by
    apply K.isSimpleGroup_iff.mpr
    refine ⟨hK.1.2, fun J hJK hJ => ?_⟩
    by_cases hJbot : J = ⊥
    · exact Or.inl hJbot
    · apply Or.inr
      have hnorm : L ≤ normalizer (J : Set M) := by
        apply iSup_le
        intro i
        by_cases hi : i = base
        · subst i
          rw [base_eq]
          exact (normal_subgroupOf_iff_le_normalizer hJK).mp hJ
        · exact (hcentral hi).trans ((centralizer_le hJK).trans (centralizer_le_normalizer _))
      have hJnorm : J.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp (htop ▸ hnorm))
      exact hK.eq_of_le ⟨hJnorm, hJbot⟩ hJK
  have hnab : ¬ IsMulCommutative K := by
    intro hab
    have hall (i j : ι) : F i ≤ centralizer (F j : Set M) := by
      by_cases hij : i = j
      · subst j
        apply le_centralizer_iff_isMulCommutative.mpr
        rw [isMulCommutative_iff] at hab ⊢
        exact fun x y => (facIso i).injective (by
          simpa only [map_mul] using (hab (facIso i x) (facIso i y)))
      · exact hcentral hij
    have hLC : L ≤ centralizer (L : Set M) := iSup_le fun i =>
      le_centralizer_iff.mp (iSup_le fun j => hall j i)
    have hMcomm : ∀ x y : M, x * y = y * x := by
      intro x y
      have hxm : x ∈ L := by rw [htop]; exact mem_top x
      have hym : y ∈ L := by rw [htop]; exact mem_top y
      exact (mem_centralizer_iff.mp (hLC hxm) y hym).symm
    exact hMcomm' (IsMulCommutative.of_comm hMcomm)
  have hind : iSupIndep F := by
    rw [iSupIndep_def]
    intro i
    let _ : IsSimpleGroup K := hsimple
    let _ : IsSimpleGroup (F i) := (facIso i).isSimpleGroup
    have hi : ¬ IsMulCommutative (F i) := by
      intro hi
      apply hnab
      rw [isMulCommutative_iff] at hi ⊢
      exact fun x y => (facIso i).symm.injective (by
        simpa only [map_mul] using (hi ((facIso i).symm x) ((facIso i).symm y)))
    have hc : (⨆ (j : ι) (_ : j ≠ i), F j) ≤ centralizer (F i : Set M) :=
      iSup_le fun j => iSup_le (fun hj => hcentral hj)
    exact (disjoint_iff.mpr (inf_centralizer_eq_bot (F i) hi)).mono_right hc
  let _ : Fintype ι := Fintype.ofFinite ι
  let product : (∀ i, F i) ≃* M := MulEquiv.ofBijective (Subgroup.noncommPiCoprod hcomm)
    ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep hind,
      MonoidHom.range_eq_top.mp (Subgroup.noncommPiCoprod_range.trans htop)⟩
  let reindex : (ι → K) ≃* (Fin (Fintype.card ι) → K) :=
    { Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl K) with map_mul' := fun _ _ => rfl }
  exact ⟨K, inferInstance, inferInstance, hsimple, Fintype.card ι, hnab,
    ⟨product.symm.trans ((MulEquiv.piCongrRight facIso).trans reindex)⟩⟩

end MinimalNormalPower

section CoordinateProduct

variable {A ι T : Type*} [Group T]

/-- The product of the coordinate projections of a subgroup of a direct power. -/
def coordinateProduct (E : Subgroup (ι → T)) : Subgroup (ι → T) :=
  Subgroup.pi Set.univ (fun i => E.map (Pi.evalMonoidHom (fun _ : ι => T) i))

private lemma mem_coordinateProduct {E : Subgroup (ι → T)} {f : ι → T} :
    f ∈ coordinateProduct E ↔ ∀ i : ι, ∃ d : E, d.val i = f i := by
  change (∀ i ∈ (Set.univ : Set ι), ∃ x ∈ E, x i = f i) ↔ _
  constructor
  · intro h i
    obtain ⟨x, hx, he⟩ := h i (Set.mem_univ _)
    exact ⟨⟨x, hx⟩, he⟩
  · intro h i _
    obtain ⟨x, hx⟩ := h i
    exact ⟨x.val, x.property, hx⟩

theorem le_coordinateProduct (E : Subgroup (ι → T)) : E ≤ coordinateProduct E :=
  fun f hf => mem_coordinateProduct.mpr fun _ => ⟨⟨f, hf⟩, rfl⟩

theorem coordinateProduct_mono {D E : Subgroup (ι → T)} (h : D ≤ E) :
    coordinateProduct D ≤ coordinateProduct E := by
  intro f hf
  refine mem_coordinateProduct.mpr fun i => ?_
  obtain ⟨d, hd⟩ := mem_coordinateProduct.mp hf i
  exact ⟨⟨d.val, h d.property⟩, hd⟩

private lemma coordinateProduct_inf_of_fixed {D E : Subgroup (ι → T)}
    (hD : coordinateProduct D = D) (hE : coordinateProduct E = E) :
    coordinateProduct (D ⊓ E) = D ⊓ E := by
  refine le_antisymm (le_inf ?_ ?_) (le_coordinateProduct _)
  · exact (coordinateProduct_mono (inf_le_left : D ⊓ E ≤ D)).trans hD.le
  · exact (coordinateProduct_mono (inf_le_right : D ⊓ E ≤ E)).trans hE.le

private lemma coordinateProduct_eq_top_iff (E : Subgroup (ι → T)) :
    coordinateProduct E = ⊤ ↔ ∀ i : ι, Function.Surjective (fun d : E => d.val i) := by
  constructor
  · intro h i t
    exact mem_coordinateProduct.mp (show (fun _ => t) ∈ coordinateProduct E from
      h.symm ▸ Subgroup.mem_top _) i
  · exact fun h => top_unique fun f _ => mem_coordinateProduct.mpr fun i => h i (f i)

private lemma coordinateSetoid_product_inf [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {D E : Subgroup (ι → T)} (hDE : D ≤ E)
    (hD : ∀ i, ∃ d : D, d.val i ≠ 1)
    (hE : ∀ i, Function.Surjective (coordEval E i)) :
    coordinateSetoid (coordinateProduct D ⊓ E) = coordinateSetoid E := by
  have hle : refineCoords D (coordinateSetoid E) ≤ coordinateProduct D ⊓ E := by
    refine le_inf (fun f hf => mem_coordinateProduct.mpr fun i => ?_) (fun f hf => ?_)
    · obtain ⟨d, hd, _⟩ := hf i i ((coordinateSetoid E).iseqv.refl i)
      exact ⟨d, hd⟩
    · exact mem_of_coord_witnesses hnc hE f fun i j hij => by
        obtain ⟨d, hi, hj⟩ := hf i j hij
        exact ⟨⟨d.val, hDE d.property⟩, hi, hj⟩
  refine le_antisymm ?_ (coordSetoid_antitone inf_le_right)
  simpa only [coordSetoid_refineCoords_of_nontrivial_projections hD
    (coordSetoid_antitone hDE)] using coordSetoid_antitone hle

private lemma invariant_coordinateProduct [Group A] [MulAction A ι]
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {E : Subgroup (ι → T)} (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) :
    ∀ (a : A) ⦃f⦄, f ∈ coordinateProduct E → φ a f ∈ coordinateProduct E := by
  intro a f hf
  refine mem_coordinateProduct.mpr fun i => ?_
  let j := a⁻¹ • i
  have hj : a • j = i := smul_inv_smul _ _
  obtain ⟨d, hd⟩ := mem_coordinateProduct.mp hf j
  obtain ⟨α, hα⟩ := hφ a j
  refine ⟨⟨φ a d.val, hE a d.property⟩, ?_⟩
  change φ a d.val i = φ a f i
  rw [← hj, hα, hα, hd]

private lemma exists_nontrivial_projection [Group A] [MulAction A ι]
    [MulAction.IsPretransitive A ι] {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D : Subgroup (ι → T)} (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D)
    (hne : D ≠ ⊥) (i : ι) : ∃ d : D, d.val i ≠ 1 := by
  obtain ⟨d, hd⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨j, hj⟩ : ∃ j, d.val j ≠ 1 := by
    by_contra! h
    exact hd (Subtype.ext (funext h))
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A j i
  obtain ⟨α, hα⟩ := hφ a j
  refine ⟨⟨φ a d.val, hD a d.property⟩, ?_⟩
  change φ a d.val i ≠ 1
  rw [← ha, hα, ← map_one α]
  exact fun h => hj (α.injective h)

/-- With a transitive coordinate action, a proper invariant subdirect subgroup
contains no nontrivial subgroup that is a product of its coordinate projections. -/
theorem eq_bot_of_coordinateProduct_le_proper_subdirect [Group A] [MulAction A ι]
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D E : Subgroup (ι → T)} (hDE : coordinateProduct D ≤ E) (hne : E ≠ ⊤)
    (hs : ∀ i : ι, Function.Surjective (fun d : E => d.val i))
    (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) : D = ⊥ := by
  classical
  obtain ⟨i, j, hne', hij⟩ := exists_distinct_related_coordinates hnc hne hs
  refine eq_bot_iff.mpr fun f hf => Subgroup.mem_bot.mpr (funext fun k => ?_)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A i k
  have htk : a • j ≠ k := fun he => hne' (MulAction.injective a (ha.trans he.symm))
  have hrel := invariant_coordinateSetoid φ hφ E hE a hij
  rw [ha] at hrel
  let x : ι → T := Pi.mulSingle k (f k)
  have hx : x ∈ coordinateProduct D := by
    refine mem_coordinateProduct.mpr fun b => ?_
    by_cases hbk : b = k
    · subst b
      exact ⟨⟨f, hf⟩, (Pi.mulSingle_eq_same (M := fun _ : ι => T) k (f k)).symm⟩
    · exact ⟨1, (Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hbk _).symm⟩
  have hxk : x k = 1 := ((coordSetoid_iff E k (a • j)).mp hrel ⟨x, hDE hx⟩).mpr
    (Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) htk _)
  exact (Pi.mulSingle_eq_same (M := fun _ : ι => T) k (f k)).symm.trans hxk

private theorem sup_inf_eq_of_le_normalizer (N P : Subgroup G) (hPN : P ≤ N)
    (h : H ⊓ N ≤ P) (hn : H ≤ Subgroup.normalizer (P : Set G)) :
    (H ⊔ P) ⊓ N = P := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf (H ⊔ P) N, Subgroup.coe_mul_of_left_le_normalizer_right H P hn,
    Set.inter_comm, ← Subgroup.inf_mul_assoc N H P hPN, inf_comm N H,
    ← Subgroup.coe_mul_of_left_le_normalizer_right (H ⊓ N) P (inf_le_left.trans hn),
    sup_eq_right.mpr h]

/-- Each coatom cuts out either a subdirect subgroup of the normal power or the
product of its coordinate projections. -/
theorem coatom_is_subdirect_or_coordinateProduct (N : Subgroup G) [N.Normal]
    (hHN : H ⊔ N = ⊤) (e : N ≃* (ι → T)) [MulAction H ι]
    (hφ : ∀ (a : H) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i))
    {M : Subgroup G} (hHM : H ≤ M) (hM : IsCoatom M) :
    let E := e.mapSubgroup (M.subgroupOf N)
    (∀ i : ι, Function.Surjective (fun d : E => d.val i)) ∨ E = coordinateProduct E := by
  let E := e.mapSubgroup (M.subgroupOf N)
  by_cases hs : ∀ i : ι, Function.Surjective (fun d : E => d.val i)
  · exact Or.inl hs
  right
  let f := N.subtype.comp e.symm.toMonoidHom
  let P := (coordinateProduct E).map f
  have hf : Function.Injective f := N.subtype_injective.comp e.symm.injective
  have hP : P ≤ N := fun _ ⟨x, _, he⟩ => he ▸ (e.symm x).property
  have hP' : M ⊓ N ≤ P := by
    rintro g ⟨hgM, hgN⟩
    let x : N := ⟨g, hgN⟩
    have hx : e x ∈ E := (Subgroup.mem_map_iff_mem e.injective).mpr hgM
    exact ⟨e x, le_coordinateProduct E hx, congrArg N.subtype (e.symm_apply_apply x)⟩
  have hE (a : H) ⦃x⦄ (hx : x ∈ E) : conjugationOnPower N e a.val x ∈ E :=
    invariant_subgroupOf_normalPower (H := M) N e ⟨a.val, hHM a.property⟩ hx
  have hn : H ≤ Subgroup.normalizer (P : Set G) := by
    apply Subgroup.le_normalizer_iff.mpr
    rintro g hg _ ⟨x, hx, rfl⟩
    have hy := invariant_coordinateProduct (φ := (conjugationOnPower N e).comp H.subtype)
      hφ hE ⟨g, hg⟩ hx
    refine ⟨conjugationOnPower N e g x, hy, ?_⟩
    change (e.symm (e (MulAut.conjNormal g (e.symm x)))).val = _
    rw [e.symm_apply_apply]
    rfl
  have hle : H ⊓ N ≤ P := (inf_le_inf_right N hHM).trans hP'
  have hneq : H ⊔ P ≠ ⊤ := by
    intro he
    have hPN : N = P := by
      simpa only [he, top_inf_eq] using sup_inf_eq_of_le_normalizer N P hP hle hn
    apply hs ((coordinateProduct_eq_top_iff E).mp ?_)
    refine top_unique fun x _ => ?_
    exact (Subgroup.mem_map_iff_mem hf).mp (hPN ▸ (e.symm x).property : f x ∈ P)
  have hMle : M ≤ H ⊔ P := by
    have he := inf_sup_dedekind N H M Subgroup.le_normalizer_of_normal hHM
    rw [hHN, top_inf_eq, inf_comm N M] at he
    exact he.le.trans (sup_le_sup_left hP' H)
  have hPM := (le_sup_right : P ≤ H ⊔ P).trans
    ((isCoatom_iff_ge_of_le.mp hM).2 _ hneq hMle)
  refine le_antisymm (le_coordinateProduct E) (fun x hx => ?_)
  exact Subgroup.mem_map_equiv.mpr (hPM (show f x ∈ P from ⟨x, hx, rfl⟩))

end CoordinateProduct

section ProductProjection

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

/-- Invariance of a coordinate subgroup under the elements fixing that coordinate. -/
def PreservesCoordinateSubgroup (φ : A →* MulAut (ι → T)) (i : ι) (J : Subgroup T) : Prop :=
  ∀ (a : A), a • i = i → ∀ f : ι → T, f i ∈ J → φ a f i ∈ J

private def productFromCoordinate (φ : A →* MulAut (ι → T)) (i : ι) (J : Subgroup T) :
    Subgroup (ι → T) :=
  ⨅ a : A, J.comap ((Pi.evalMonoidHom (fun _ : ι => T) i).comp (φ a).toMonoidHom)

omit [MulAction A ι] in
private lemma mem_productFromCoordinate {φ : A →* MulAut (ι → T)} {i : ι}
    {J : Subgroup T} {f : ι → T} :
    f ∈ productFromCoordinate φ i J ↔ ∀ a : A, φ a f i ∈ J := Subgroup.mem_iInf

omit [MulAction A ι] in
private lemma productFromCoordinate_invariant {φ : A →* MulAut (ι → T)} {i : ι}
    {J : Subgroup T} (a : A) {f : ι → T} (hf : f ∈ productFromCoordinate φ i J) :
    φ a f ∈ productFromCoordinate φ i J := by
  refine mem_productFromCoordinate.mpr fun b => ?_
  have h := mem_productFromCoordinate.mp hf (b * a)
  rwa [map_mul, MulAut.mul_apply] at h

private lemma coordinateProduct_productFromCoordinate {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) (J : Subgroup T) :
    coordinateProduct (productFromCoordinate φ i J) = productFromCoordinate φ i J := by
  refine le_antisymm (fun f hf => mem_productFromCoordinate.mpr fun a => ?_) (le_coordinateProduct _)
  let j := a⁻¹ • i
  have hj : a • j = i := smul_inv_smul _ _
  obtain ⟨d, hd⟩ := mem_coordinateProduct.mp hf j
  obtain ⟨α, hα⟩ := hφ a j
  have he : φ a f i = φ a d.val i := by
    calc
      φ a f i = φ a f (a • j) := congrArg (φ a f) hj.symm
      _ = φ a d.val (a • j) := by rw [hα, hα, hd]
      _ = φ a d.val i := congrArg (φ a d.val) hj
  rw [he]
  exact mem_productFromCoordinate.mp d.property a

private lemma map_eval_productFromCoordinate {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) {J : Subgroup T} (hJ : PreservesCoordinateSubgroup φ i J) :
    (productFromCoordinate φ i J).map (Pi.evalMonoidHom (fun _ : ι => T) i) = J := by
  classical
  refine le_antisymm ?_ (fun t ht => ?_)
  · rintro _ ⟨f, hf, rfl⟩
    change f i ∈ J
    simpa only [map_one, MulAut.one_apply] using mem_productFromCoordinate.mp hf 1
  let f : ι → T := Pi.mulSingle i t
  have hfi : f i = t := Pi.mulSingle_eq_same _ _
  refine ⟨f, mem_productFromCoordinate.mpr fun a => ?_, hfi⟩
  by_cases ha : a • i = i
  · exact hJ a ha f (hfi.symm ▸ ht)
  let j := a⁻¹ • i
  have hj : a • j = i := smul_inv_smul _ _
  have hji : j ≠ i := fun h => ha (h ▸ hj)
  obtain ⟨α, hα⟩ := hφ a j
  have hfj : f j = 1 := Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hji _
  rw [← hj, hα, hfj, map_one]
  exact J.one_mem

private lemma preservesCoordinateSubgroup_map {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) {E : Subgroup (ι → T)} (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) :
    PreservesCoordinateSubgroup φ i (E.map (Pi.evalMonoidHom (fun _ : ι => T) i)) := by
  rintro a ha f ⟨x, hx, hxf⟩
  obtain ⟨α, hα⟩ := hφ a i
  change x i = f i at hxf
  refine ⟨φ a x, hE a hx, ?_⟩
  change φ a x i = φ a f i
  rw [← ha, hα, hα, hxf]

private lemma productFromCoordinate_map_eval [MulAction.IsPretransitive A ι]
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) {E : Subgroup (ι → T)} (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E)
    (he : coordinateProduct E = E) :
    productFromCoordinate φ i (E.map (Pi.evalMonoidHom (fun _ : ι => T) i)) = E := by
  refine le_antisymm (fun f hf => ?_) (fun f hf => ?_)
  · have hm : f ∈ coordinateProduct E := by
      refine mem_coordinateProduct.mpr fun j => ?_
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A j i
      have h := mem_productFromCoordinate.mp hf a
      obtain ⟨x, hx, hxf⟩ := h
      change x i = φ a f i at hxf
      let y := φ a⁻¹ x
      have hy : φ a y = x := by
        change (φ a * φ a⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      obtain ⟨α, hα⟩ := hφ a j
      have hαy := hα y
      have hαf := hα f
      rw [ha, hy] at hαy
      rw [ha] at hαf
      exact ⟨⟨y, hE a⁻¹ hx⟩, α.injective (hαy.symm.trans (hxf.trans hαf))⟩
    exact he ▸ hm
  · refine mem_productFromCoordinate.mpr fun a => ?_
    exact ⟨φ a f, hE a hf, rfl⟩

/-- Invariant subgroups that are products of their projections are determined by
the invariant subgroup at a single coordinate. -/
def invariantCoordinateProductOrderIso [MulAction.IsPretransitive A ι]
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) (D : Subgroup (ι → T)) (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D) :
    {E : Subgroup (ι → T) // D ≤ E ∧
      (∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) ∧ coordinateProduct E = E} ≃o
      {J : Subgroup T // D.map (Pi.evalMonoidHom (fun _ : ι => T) i) ≤ J ∧
        PreservesCoordinateSubgroup φ i J} where
  toFun E := ⟨E.val.map (Pi.evalMonoidHom (fun _ : ι => T) i),
    Subgroup.map_mono E.property.1, preservesCoordinateSubgroup_map hφ i E.property.2.1⟩
  invFun J := ⟨productFromCoordinate φ i J.val,
    fun f hf => mem_productFromCoordinate.mpr fun a => J.property.1 ⟨φ a f, hD a hf, rfl⟩,
    productFromCoordinate_invariant, coordinateProduct_productFromCoordinate hφ i J.val⟩
  left_inv E := Subtype.ext (productFromCoordinate_map_eval hφ i E.property.2.1 E.property.2.2)
  right_inv J := Subtype.ext (map_eval_productFromCoordinate hφ i J.property.2)
  map_rel_iff' {E F} := by
    change E.val.map _ ≤ F.val.map _ ↔ E.val ≤ F.val
    refine ⟨fun h => ?_, Subgroup.map_mono⟩
    rw [← productFromCoordinate_map_eval hφ i E.property.2.1 E.property.2.2,
      ← productFromCoordinate_map_eval hφ i F.property.2.1 F.property.2.2]
    exact fun f hf => mem_productFromCoordinate.mpr fun a => h (mem_productFromCoordinate.mp hf a)

end ProductProjection

private def upperIntervalOrderIso {P : Type*} [PartialOrder P] {R : Type*} [PartialOrder R]
    [OrderTop P] {x : P} (v : Set.Icc x (⊤ : P) ≃o R) (s : R) :
    Set.Icc (v.symm s).val ⊤ ≃o Set.Ici s where
  toFun p := ⟨v ⟨p.val, (v.symm s).property.1.trans p.property.1, p.property.2⟩, by
    calc
      s = v (v.symm s) := (v.apply_symm_apply s).symm
      _ ≤ _ := v.monotone p.property.1⟩
  invFun r := ⟨(v.symm r.val).val, v.symm.monotone r.property, le_top⟩
  left_inv p := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Icc x (⊤ : P) => z.val) (v.symm_apply_apply _)
  right_inv r := Subtype.ext (v.apply_symm_apply r.val)
  map_rel_iff' := fun {p q} => v.le_iff_le
    (x := ⟨p.val, (v.symm s).property.1.trans p.property.1, le_top⟩)
    (y := ⟨q.val, (v.symm s).property.1.trans q.property.1, le_top⟩)

section ProductDescent

universe u

variable {ι T : Type*} [Group T]

/-- If all overgroups cut out products in a normal power, a coordinate stabilizer
realizes the same interval. -/
theorem exists_smaller_square_of_product_overgroups {Q : Type u} [Group Q] [Finite Q]
    {K : Subgroup Q} (sq : Set.Icc K (⊤ : Subgroup Q) ≃o P4)
    (N : Subgroup Q) [N.Normal] (hKN : K ⊔ N = ⊤) (e : N ≃* (ι → T))
    [MulAction Q ι] [MulAction.IsPretransitive K ι] [Nontrivial ι]
    (hfix : ∀ (n : N) (i : ι), n.val • i = i)
    (hφ : ∀ (a : K) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i))
    (hprod : ∀ E : Subgroup (ι → T), e.mapSubgroup (K.subgroupOf N) ≤ E →
      (∀ (a : K) ⦃f⦄, f ∈ E → conjugationOnPower N e a.val f ∈ E) →
      coordinateProduct E = E) (i : ι) :
    ∃ (Q' : Type u) (_ : Group Q') (_ : Finite Q') (K' : Subgroup Q'),
      Nat.card Q' < Nat.card Q ∧ Nonempty (Set.Icc K' (⊤ : Subgroup Q') ≃o P4) := by
  let D := e.mapSubgroup (K.subgroupOf N)
  let φ := (conjugationOnPower N e).comp K.subtype
  let π := Pi.evalMonoidHom (fun _ : ι => T) i
  let J₀ := D.map π
  have hD : ∀ (a : K) ⦃f⦄, f ∈ D → φ a f ∈ D := invariant_subgroupOf_normalPower N e
  have hπ : Function.Surjective π := fun t => ⟨fun _ => t, rfl⟩
  let JType := {J : Subgroup T // J₀ ≤ J ∧ PreservesCoordinateSubgroup φ i J}
  obtain ⟨v⟩ := invariantNormalPowerOrderIso N hKN e
  let v' : Set.Icc K ⊤ ≃o JType := v.trans (({
    toFun E := ⟨E.val, E.property.1, E.property.2, hprod E.val E.property.1 E.property.2⟩
    invFun E := ⟨E.val, E.property.1, E.property.2.1⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl } : _ ≃o _).trans (invariantCoordinateProductOrderIso φ hφ i D hD))
  let L := MulAction.stabilizer Q i
  let X := K.subgroupOf L
  let N' := N.subgroupOf L
  have hNL : N ≤ L := fun n hn => hfix ⟨n, hn⟩ i
  let _ : N'.Normal := Subgroup.Normal.comap inferInstance L.subtype
  let e' := (Subgroup.subgroupOfEquivOfLe hNL).trans e
  have hXN : X ⊔ N' = ⊤ := by
    apply top_unique
    intro g _
    have hg : g.val ∈ (K : Set Q) * (N : Set Q) := by
      rw [← Subgroup.mul_normal K N, hKN]
      exact Subgroup.mem_top g.val
    obtain ⟨k, hk, n, hn, hkn⟩ := hg
    have hg' : g.val • i = i := g.property
    rw [← hkn, mul_smul, hfix ⟨n, hn⟩ i] at hg'
    have hk' : (⟨k, hg'⟩ : L) ∈ X := hk
    have hn' : (⟨n, hNL hn⟩ : L) ∈ N' := hn
    have hmul := (X ⊔ N').mul_mem ((le_sup_left : X ≤ X ⊔ N') hk')
      ((le_sup_right : N' ≤ X ⊔ N') hn')
    exact (Subtype.ext hkn : (⟨k, hg'⟩ : L) * ⟨n, hNL hn⟩ = g) ▸ hmul
  obtain ⟨vL⟩ := invariantNormalPowerOrderIso N' hXN e'
  have hbase : e'.mapSubgroup (X.subgroupOf N') = D := by
    ext f
    change f ∈ (X.subgroupOf N').map e'.toMonoidHom ↔ f ∈ (K.subgroupOf N).map e.toMonoidHom
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    rfl
  have hconj (a : X) (f : ι → T) :
      conjugationOnPower N' e' a.val f = φ ⟨a.val.val, a.property⟩ f := rfl
  let U := {E : Subgroup (ι → T) // e'.mapSubgroup (X.subgroupOf N') ≤ E ∧
    ∀ (a : X) ⦃f⦄, f ∈ E → conjugationOnPower N' e' a.val f ∈ E}
  let liftLocal (J : JType) : U :=
    ⟨J.val.comap π, by
      rw [hbase, ← Subgroup.map_le_iff_le_comap]
      exact J.property.1, by
      intro a f hf
      rw [hconj]
      exact J.property.2 ⟨a.val.val, a.property⟩ a.val.property f hf⟩
  let J₀' : JType := ⟨J₀, le_rfl, preservesCoordinateSubgroup_map hφ i hD⟩
  let base : U := liftLocal J₀'
  have hker : π.ker ≤ base.val := fun f hf => by
    change π f ∈ J₀
    rw [MonoidHom.mem_ker.mp hf]
    exact J₀.one_mem
  let localIso : JType ≃o Set.Ici base := {
    toFun J := ⟨liftLocal J, Subgroup.comap_mono J.property.1⟩
    invFun E := by
      let E' := E.val.val
      have hE (a : K) (ha : a • i = i) {f} (hf : f ∈ E') : φ a f ∈ E' := by
        let b : X := ⟨⟨a.val, ha⟩, a.property⟩
        have he := E.val.property.2 b hf
        rw [hconj] at he
        exact he
      refine ⟨E'.map π, ?_, ?_⟩
      · exact Subgroup.map_mono (hbase ▸ E.val.property.1 : D ≤ E')
      · intro a ha f hf
        obtain ⟨x, hx, hxf⟩ := hf
        change x i = f i at hxf
        obtain ⟨α, hα⟩ := hφ a i
        change ∀ x, φ a x (a • i) = α (x i) at hα
        refine ⟨φ a x, hE a ha hx, ?_⟩
        change φ a x i = φ a f i
        rw [← ha, hα, hα, hxf]
    left_inv J := Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hπ J.val)
    right_inv E := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.comap_map_eq_self (hker.trans E.property)
    map_rel_iff' {J J'} := by
      change J.val.comap π ≤ J'.val.comap π ↔ J.val ≤ J'.val
      exact Subgroup.comap_le_comap_of_surjective hπ }
  have hLt : Nat.card L < Nat.card Q := by
    let := Fintype.ofFinite L
    let := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective L.subtype L.subtype_injective
    intro h
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq K i j
    obtain ⟨b, hb⟩ := h a.val
    change b.val = a.val at hb
    change a.val • i = j at ha
    have hbi : a.val • i = i := hb ▸ (show b.val • i = i from b.property)
    exact hji (ha.symm.trans hbi)
  exact ⟨L, inferInstance, inferInstance, (vL.symm base).val, hLt,
    ⟨(upperIntervalOrderIso vL base).trans (localIso.symm.trans (v'.symm.trans sq))⟩⟩

end ProductDescent

private def isFaceCoatom (p : P4) : Prop :=
  p ≠ fullFace ∧ ∀ q : P4, p ≤ q → q = p ∨ q = fullFace

local instance (p : P4) : Decidable (isFaceCoatom p) := by
  unfold isFaceCoatom
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem face_is_intersection_of_coatoms :
    ∀ p : P4, p ≠ fullFace → ∃ a b : P4, isFaceCoatom a ∧ isFaceCoatom b ∧
      p ≤ a ∧ p ≤ b ∧ ∀ q : P4, q ≤ a → q ≤ b → q ≤ p := by
  decide

private def faceCoatomsMeetAt (s b x : P4) : Prop :=
  x ≠ emptyFace ∧ x ≤ s ∧ x ≤ b ∧ ¬ s ≤ b ∧
    ∀ p : P4, isFaceCoatom p → x ≤ p → p = s ∨ p = b

local instance (s b x : P4) : Decidable (faceCoatomsMeetAt s b x) := by
  unfold faceCoatomsMeetAt
  infer_instance

private lemma isFaceCoatom_iff_eq_edge : ∀ m : P4, isFaceCoatom m ↔ ∃ i, m = edgeFace i := by
  decide

set_option maxRecDepth 4096 in
private theorem face_coatom_configuration : ∀ i : ZMod 4,
    let m := edgeFace i
    let s := edgeFace (i + 2)
    let b := edgeFace (i + 1)
    let c := edgeFace (i + 3)
    isFaceCoatom s ∧ isFaceCoatom b ∧ isFaceCoatom c ∧
      (∀ p : P4, p ≤ m → p ≤ s → p ≤ emptyFace) ∧
      (∀ p : P4, p ≤ b → p ≤ c → p ≤ emptyFace) ∧
      faceCoatomsMeetAt s b (vertexFace (i + 2)) ∧
      faceCoatomsMeetAt s c (vertexFace (i + 3)) := by
  decide

private def faceCoatomsAreOpposite (m r : P4) : Prop :=
  ∀ x : P4, x ≤ m → x ≤ r → x ≤ emptyFace

local instance (m r : P4) : Decidable (faceCoatomsAreOpposite m r) := by
  unfold faceCoatomsAreOpposite
  infer_instance

set_option maxRecDepth 4096 in
private theorem face_coatom_unique_opposite : ∀ m : P4, isFaceCoatom m →
    ∃ r : P4, isFaceCoatom r ∧ faceCoatomsAreOpposite m r ∧
      ∀ p : P4, isFaceCoatom p → faceCoatomsAreOpposite m p → p = r := by
  decide

private lemma face_coatom_ne_empty : ∀ r : P4, isFaceCoatom r → r ≠ emptyFace := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem face_coatoms_opposite_or_adjacent : ∀ a b : P4,
    isFaceCoatom a → isFaceCoatom b → a ≠ b →
    faceCoatomsAreOpposite a b ∨ ∃ x, faceCoatomsMeetAt a b x := by
  decide

private def vertexIsIntersection (i : ZMod 4) : Prop :=
  vertexFace i ≤ edgeFace (i - 1) ∧ vertexFace i ≤ edgeFace i ∧
    ∀ p : P4, p ≤ edgeFace (i - 1) → p ≤ edgeFace i → p ≤ vertexFace i

local instance (i : ZMod 4) : Decidable (vertexIsIntersection i) := by
  unfold vertexIsIntersection
  infer_instance

set_option maxRecDepth 4096 in
private theorem vertex_is_intersection : ∀ i : ZMod 4, vertexIsIntersection i := by
  decide

set_option maxRecDepth 4096 in
private theorem face_cases : ∀ p : P4,
    p = emptyFace ∨ p = fullFace ∨ (∃ i, p = edgeFace i) ∨ ∃ i, p = vertexFace i := by
  decide

private lemma edge_is_coatom (i : ZMod 4) : isFaceCoatom (edgeFace i) :=
  (isFaceCoatom_iff_eq_edge _).mpr ⟨i, rfl⟩

private lemma edgeFace_injective : Function.Injective edgeFace := by
  have h : ∀ i j : ZMod 4, edgeFace i = edgeFace j → i = j := by decide
  exact fun _ _ => h _ _

private lemma vertex_ne_empty : ∀ i : ZMod 4, vertexFace i ≠ emptyFace := by decide

private def coatomVertices (m u v : P4) : Prop :=
  u ≠ emptyFace ∧ v ≠ emptyFace ∧ u ≠ m ∧ v ≠ m ∧ ¬ u ≤ v ∧ ¬ v ≤ u ∧
    u ≤ m ∧ v ≤ m ∧ ∀ p : P4, p ≤ m → p = emptyFace ∨ p = u ∨ p = v ∨ p = m

local instance (m u v : P4) : Decidable (coatomVertices m u v) := by
  unfold coatomVertices
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem exists_coatom_vertices : ∀ i : ZMod 4,
    coatomVertices (edgeFace i) (vertexFace i) (vertexFace (i + 1)) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem no_face_chain_below_coatom : ∀ m u v : P4, isFaceCoatom m →
    u ≠ emptyFace → u ≤ v → u ≠ v → v ≤ m → v ≠ m → False := by
  decide

private def facesBelow (m : P4) : Finset P4 := Finset.univ.filter (· ≤ m)

set_option maxRecDepth 4096 in
private theorem card_facesBelow_of_coatom : ∀ m : P4, isFaceCoatom m → (facesBelow m).card = 4 := by
  decide

/-- The bottom, top, selected edges, and vertices shared by two selected edges. -/
def squareProductFaces (C : Finset (ZMod 4)) : Finset P4 :=
  Finset.univ.filter fun p => p = emptyFace ∨ p = fullFace ∨
    (∃ i ∈ C, p = edgeFace i) ∨ ∃ i, i - 1 ∈ C ∧ i ∈ C ∧ p = vertexFace i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem card_squareProductFaces : ∀ C : Finset (ZMod 4), C ≠ Finset.univ →
    (squareProductFaces C).card ∈ ({2, 3, 4, 5, 7} : Finset ℕ) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem card_squareProductFaces_of_opposite : ∀ (C : Finset (ZMod 4)) (i : ZMod 4), i ∉ C →
    (∀ j : ZMod 4, j ∉ C → i ≠ j → faceCoatomsAreOpposite (edgeFace i) (edgeFace j)) →
    (squareProductFaces C).card ∈ ({4, 7} : Finset ℕ) := by
  decide

private def productFaceSupport (m : P4) : Finset P4 :=
  Finset.univ.filter (fun p => p = emptyFace ∨ ¬ p ≤ m)

private theorem card_productFaceSupport : ∀ m : P4, isFaceCoatom m →
    (productFaceSupport m).card = 7 := by
  decide

private theorem face_orderIso_fixes_opposite (w : P4 ≃o P4)
    {m : P4} (hm : isFaceCoatom m) (hwm : w m = m) :
    ∃ r : P4, isFaceCoatom r ∧ faceCoatomsAreOpposite m r ∧ w r = r := by
  have h0 : w emptyFace = emptyFace := by
    refine le_antisymm ?_ (Finset.empty_subset _)
    simpa only [w.apply_symm_apply] using
      w.monotone (show emptyFace ≤ w.symm emptyFace from Finset.empty_subset _)
  have h1 : w fullFace = fullFace := by
    refine le_antisymm (Finset.subset_univ _) ?_
    simpa only [w.apply_symm_apply] using
      w.monotone (show w.symm fullFace ≤ fullFace from Finset.subset_univ _)
  obtain ⟨r, hr, hop, hunique⟩ := face_coatom_unique_opposite m hm
  refine ⟨r, hr, hop, hunique (w r) ?_ ?_⟩
  · refine ⟨fun h => hr.1 (w.injective (h.trans h1.symm)), fun p hp => ?_⟩
    have h : r ≤ w.symm p := w.le_iff_le.mp (by simpa only [w.apply_symm_apply] using hp)
    rcases hr.2 (w.symm p) h with he | he
    · exact Or.inl ((w.apply_symm_apply p).symm.trans (congrArg w he))
    · exact Or.inr ((w.apply_symm_apply p).symm.trans ((congrArg w he).trans h1))
  · intro x hxm hxr
    have hxM : w.symm x ≤ m := w.le_iff_le.mp (by simpa only [w.apply_symm_apply, hwm] using hxm)
    have hxR : w.symm x ≤ r := w.le_iff_le.mp (by simpa only [w.apply_symm_apply] using hxr)
    simpa only [w.apply_symm_apply, h0] using w.monotone (hop (w.symm x) hxM hxR)

private lemma top_face (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4) :
    sq (inInterval H ⊤ le_top) = fullFace := by
  refine le_antisymm (show sq (inInterval H ⊤ le_top) ≤ fullFace from Finset.subset_univ _) ?_
  have h : sq.symm fullFace ≤ inInterval H ⊤ le_top := show (sq.symm fullFace).val ≤ ⊤ from le_top
  simpa only [sq.apply_symm_apply] using sq.monotone h

private lemma coatom_of_face (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    {a : P4} (ha : isFaceCoatom a) : IsCoatom (sq.symm a).val := by
  have htop : (sq.symm a).val ≠ ⊤ := by
    intro h
    have he : sq.symm a = inInterval H ⊤ le_top := Subtype.ext h
    exact ha.1 ((sq.apply_symm_apply a).symm.trans ((congrArg sq he).trans (top_face sq)))
  refine isCoatom_iff_ge_of_le.mpr ⟨htop, fun L hL hAL => ?_⟩
  let l := inInterval H L ((sq.symm a).property.1.trans hAL)
  have hal : a ≤ sq l := by
    have h : sq.symm a ≤ l := hAL
    simpa only [sq.apply_symm_apply] using sq.monotone h
  rcases ha.2 (sq l) hal with he | he
  · have hl : l = sq.symm a := sq.injective (he.trans (sq.apply_symm_apply a).symm)
    exact (congrArg (fun z : Set.Icc H (⊤ : Subgroup G) => z.val) hl).le
  · exact (hL (eq_top_of_face sq l he)).elim

private theorem square_eq_inf_coatoms (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    {M : Subgroup G} (hHM : H ≤ M) (hM : M ≠ ⊤) :
    ∃ B C : Subgroup G, H ≤ B ∧ H ≤ C ∧ IsCoatom B ∧ IsCoatom C ∧ M = B ⊓ C := by
  let m := inInterval H M hHM
  have hm : sq m ≠ fullFace := fun h => hM (eq_top_of_face sq m h)
  obtain ⟨a, b, ha, hb, hma, hmb, h⟩ := face_is_intersection_of_coatoms (sq m) hm
  let B := sq.symm a
  let C := sq.symm b
  have hMB : m ≤ B := sq.le_iff_le.mp (by simpa only [B, sq.apply_symm_apply] using hma)
  have hMC : m ≤ C := sq.le_iff_le.mp (by simpa only [C, sq.apply_symm_apply] using hmb)
  refine ⟨B.val, C.val, B.property.1, C.property.1, coatom_of_face sq ha, coatom_of_face sq hb,
    le_antisymm (le_inf hMB hMC) ?_⟩
  let d := inInterval H (B.val ⊓ C.val) (le_inf B.property.1 C.property.1)
  have hda : sq d ≤ a := by
    simpa only [B, sq.apply_symm_apply] using sq.monotone (show d ≤ B from inf_le_left)
  have hdb : sq d ≤ b := by
    simpa only [C, sq.apply_symm_apply] using sq.monotone (show d ≤ C from inf_le_right)
  exact sq.le_iff_le.mp (h (sq d) hda hdb)

private abbrev InvariantAbove {A X : Type*} [Group A] [Group X]
    (φ : A →* MulAut X) (D : Subgroup X) :=
  {J : Subgroup X // D ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J}

namespace InvariantFaces

variable {A X : Type*} [Group A] [Group X] {φ : A →* MulAut X} {D : Subgroup X}
variable (sq : InvariantAbove φ D ≃o P4)

private abbrev sub (p : P4) : Subgroup X := (sq.symm p).val

private lemma le_iff {p q : P4} : sub sq p ≤ sub sq q ↔ p ≤ q := sq.symm.le_iff_le

private lemma sub_injective : Function.Injective (sub sq) :=
  fun _ _ h => sq.symm.injective (Subtype.ext h)

private lemma inv (p : P4) (a : A) ⦃x⦄ (hx : x ∈ sub sq p) : φ a x ∈ sub sq p :=
  (sq.symm p).property.2 a hx

private lemma exists_face (J : Subgroup X) (hDJ : D ≤ J)
    (hJ : ∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J) : ∃ p, sub sq p = J :=
  ⟨sq ⟨J, hDJ, hJ⟩, congrArg Subtype.val (sq.symm_apply_apply ⟨J, hDJ, hJ⟩)⟩

private lemma sub_empty (hD : ∀ (a : A) ⦃x⦄, x ∈ D → φ a x ∈ D) : sub sq emptyFace = D := by
  obtain ⟨p, hp⟩ := exists_face sq D le_rfl hD
  exact le_antisymm ((le_iff sq).mpr (show emptyFace ≤ p from Finset.empty_subset _) |>.trans hp.le)
    (sq.symm emptyFace).property.1

private lemma sub_full : sub sq fullFace = ⊤ := by
  obtain ⟨p, hp⟩ := exists_face sq ⊤ le_top (fun _ _ _ => Subgroup.mem_top _)
  exact top_unique (hp ▸ (le_iff sq).mpr (show p ≤ fullFace from Finset.subset_univ _))

private lemma sub_coatom_ne_top {p : P4} (hp : isFaceCoatom p) : sub sq p ≠ ⊤ :=
  fun h => hp.1 (sub_injective sq (h.trans (sub_full sq).symm))

private lemma le_coatom (J : Subgroup X) (hDJ : D ≤ J)
    (hJ : ∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J) (hJne : J ≠ ⊤) :
    ∃ p, isFaceCoatom p ∧ J ≤ sub sq p := by
  obtain ⟨q, hq⟩ := exists_face sq J hDJ hJ
  obtain ⟨p, _, hp, _, hqp, _, _⟩ := face_is_intersection_of_coatoms q
    (fun h => hJne (hq.symm.trans (h ▸ sub_full sq)))
  exact ⟨p, hp, hq ▸ (le_iff sq).mpr hqp⟩

private lemma inf_eq {a b x : P4} (hxa : x ≤ a) (hxb : x ≤ b)
    (h : ∀ p : P4, p ≤ a → p ≤ b → p ≤ x) : sub sq a ⊓ sub sq b = sub sq x := by
  obtain ⟨p, hp⟩ := exists_face sq (sub sq a ⊓ sub sq b)
    (le_inf (sq.symm a).property.1 (sq.symm b).property.1)
    (fun g y hy => ⟨inv sq a g hy.1, inv sq b g hy.2⟩)
  exact le_antisymm (hp ▸ (le_iff sq).mpr (h p ((le_iff sq).mp (hp.symm ▸ inf_le_left))
    ((le_iff sq).mp (hp.symm ▸ inf_le_right)))) (le_inf ((le_iff sq).mpr hxa) ((le_iff sq).mpr hxb))

end InvariantFaces

section InvariantSquare

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

private lemma coordinateProduct_of_coatom_of_not_subdirect
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D : Subgroup (ι → T)} (sq : InvariantAbove φ D ≃o P4)
    {p : P4} (hp : isFaceCoatom p)
    (hns : ¬ ∀ i, Function.Surjective (coordEval (InvariantFaces.sub sq p) i)) :
    coordinateProduct (InvariantFaces.sub sq p) = InvariantFaces.sub sq p := by
  let J := InvariantFaces.sub sq p
  have h := le_coordinateProduct J
  obtain ⟨q, hq⟩ := InvariantFaces.exists_face sq _ ((sq.symm p).property.1.trans h)
    (invariant_coordinateProduct hφ (InvariantFaces.inv sq p))
  rcases hp.2 q ((InvariantFaces.le_iff sq).mp (hq.symm ▸ h)) with he | he
  · exact hq.symm.trans (congrArg (InvariantFaces.sub sq) he)
  · exact (hns ((coordinateProduct_eq_top_iff _).mp
      (hq.symm.trans (he ▸ InvariantFaces.sub_full sq)))).elim

private theorem subdirect_inf_of_adjacent_subdirect_coatoms
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D : Subgroup (ι → T)} (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D)
    (sq : InvariantAbove φ D ≃o P4) {s b x : P4}
    (hs : isFaceCoatom s) (hb : isFaceCoatom b) (hx : faceCoatomsMeetAt s b x)
    (hSs : ∀ i, Function.Surjective (coordEval (InvariantFaces.sub sq s) i))
    (hBs : ∀ i, Function.Surjective (coordEval (InvariantFaces.sub sq b) i)) :
    ∀ i, Function.Surjective (coordEval (InvariantFaces.sub sq s ⊓ InvariantFaces.sub sq b) i) := by
  let S := InvariantFaces.sub sq s
  let B := InvariantFaces.sub sq b
  let J := S ⊓ B
  have hxJ : InvariantFaces.sub sq x ≤ J :=
    le_inf ((InvariantFaces.le_iff sq).mpr hx.2.1) ((InvariantFaces.le_iff sq).mpr hx.2.2.1)
  have hJbot : J ≠ ⊥ := by
    intro hJ
    have h : InvariantFaces.sub sq x ≤ InvariantFaces.sub sq emptyFace := by
      rw [InvariantFaces.sub_empty sq hD]
      exact hxJ.trans (hJ ▸ bot_le)
    exact hx.1 (le_antisymm ((InvariantFaces.le_iff sq).mp h) (Finset.empty_subset _))
  by_contra hns
  have hJne : coordinateProduct J ≠ ⊤ := fun h => hns ((coordinateProduct_eq_top_iff _).mp h)
  have hJinv (a : A) ⦃f⦄ (hf : f ∈ J) : φ a f ∈ J :=
    ⟨InvariantFaces.inv sq s a hf.1, InvariantFaces.inv sq b a hf.2⟩
  have hDJ : D ≤ J := le_inf (sq.symm s).property.1 (sq.symm b).property.1
  obtain ⟨q, hq, hJq⟩ := InvariantFaces.le_coatom sq _ (hDJ.trans (le_coordinateProduct J))
    (invariant_coordinateProduct hφ hJinv) hJne
  have hxq : x ≤ q := (InvariantFaces.le_iff sq).mp (hxJ.trans ((le_coordinateProduct J).trans hJq))
  rcases hx.2.2.2.2 q hq hxq with he | he
  · rw [he] at hJq
    exact hJbot (eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ hJq
      (InvariantFaces.sub_coatom_ne_top sq hs) hSs (InvariantFaces.inv sq s))
  · rw [he] at hJq
    exact hJbot (eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ hJq
      (InvariantFaces.sub_coatom_ne_top sq hb) hBs (InvariantFaces.inv sq b))

private lemma coordinateProduct_bot : coordinateProduct (⊥ : Subgroup (ι → T)) = ⊥ := by
  refine bot_unique fun f hf => Subgroup.mem_bot.mpr (funext fun i => ?_)
  obtain ⟨d, hd⟩ := mem_coordinateProduct.mp hf i
  rw [← hd, Subgroup.mem_bot.mp d.property]

private lemma coordinateProduct_top : coordinateProduct (⊤ : Subgroup (ι → T)) = ⊤ :=
  top_unique (le_coordinateProduct _)

private theorem mem_squareProductFaces_iff
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : InvariantAbove φ (⊥ : Subgroup (ι → T)) ≃o P4)
    (C : Finset (ZMod 4))
    (hC : ∀ i, i ∈ C ↔ coordinateProduct (InvariantFaces.sub sq (edgeFace i)) =
      InvariantFaces.sub sq (edgeFace i)) (p : P4) :
    p ∈ squareProductFaces C ↔ coordinateProduct (InvariantFaces.sub sq p) = InvariantFaces.sub sq p := by
  have h0 : InvariantFaces.sub sq emptyFace = ⊥ := InvariantFaces.sub_empty sq
    (fun a f hf => by simpa only [Subgroup.mem_bot.mp hf, map_one] using hf)
  have meet (i : ZMod 4) : InvariantFaces.sub sq (edgeFace (i - 1)) ⊓
      InvariantFaces.sub sq (edgeFace i) = InvariantFaces.sub sq (vertexFace i) := by
    obtain ⟨ha, hb, h⟩ := vertex_is_intersection i
    exact InvariantFaces.inf_eq sq ha hb h
  have edge (i j : ZMod 4) (hij : vertexFace i ≤ edgeFace j)
      (hp : coordinateProduct (InvariantFaces.sub sq (vertexFace i)) =
        InvariantFaces.sub sq (vertexFace i)) : j ∈ C := by
    apply (hC j).mpr
    apply coordinateProduct_of_coatom_of_not_subdirect hφ sq (edge_is_coatom j)
    intro hs
    have hle : coordinateProduct (InvariantFaces.sub sq (vertexFace i)) ≤
        InvariantFaces.sub sq (edgeFace j) := hp.le.trans ((InvariantFaces.le_iff sq).mpr hij)
    have h := eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ hle
      (InvariantFaces.sub_coatom_ne_top sq (edge_is_coatom j)) hs (InvariantFaces.inv sq _)
    exact vertex_ne_empty i (InvariantFaces.sub_injective sq (h.trans h0.symm))
  have mem (q : P4) : q ∈ squareProductFaces C ↔ q = emptyFace ∨ q = fullFace ∨
      (∃ i ∈ C, q = edgeFace i) ∨ ∃ i, i - 1 ∈ C ∧ i ∈ C ∧ q = vertexFace i := by
    simp only [squareProductFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem]
  constructor
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hleft, hright, rfl⟩)
    · simpa only [h0] using (coordinateProduct_bot (ι := ι) (T := T))
    · simpa only [InvariantFaces.sub_full sq] using (coordinateProduct_top (ι := ι) (T := T))
    · exact (hC i).mp hi
    · rw [← meet i]
      exact coordinateProduct_inf_of_fixed ((hC _).mp hleft) ((hC _).mp hright)
  · intro hp
    rcases face_cases p with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨i, (hC i).mpr hp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, edge i (i - 1) (vertex_is_intersection i).1 hp,
        edge i i (vertex_is_intersection i).2.1 hp, rfl⟩))

private theorem coordinate_subgroup_product_faces
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    (i : ι) : ∃ C : Finset (ZMod 4),
      (∀ j, j ∈ C ↔ coordinateProduct (InvariantFaces.sub sq (edgeFace j)) =
        InvariantFaces.sub sq (edgeFace j)) ∧
      Nonempty ({J : Subgroup T // PreservesCoordinateSubgroup φ i J} ≃o ↥(squareProductFaces C)) := by
  classical
  let C := Finset.univ.filter fun j : ZMod 4 =>
    coordinateProduct (InvariantFaces.sub sq (edgeFace j)) = InvariantFaces.sub sq (edgeFace j)
  have hC (j : ZMod 4) : j ∈ C ↔ coordinateProduct (InvariantFaces.sub sq (edgeFace j)) =
      InvariantFaces.sub sq (edgeFace j) := by simp [C]
  let v := invariantCoordinateProductOrderIso φ hφ i ⊥
    (fun a f hf => by simpa only [Subgroup.mem_bot.mp hf, map_one] using hf)
  let localIso : {J : Subgroup T // PreservesCoordinateSubgroup φ i J} ≃o
      {J : Subgroup T // (⊥ : Subgroup (ι → T)).map (Pi.evalMonoidHom (fun _ : ι => T) i) ≤ J ∧
        PreservesCoordinateSubgroup φ i J} :=
    { toFun := fun J => ⟨J.val, by rw [Subgroup.map_bot]; exact bot_le, J.property⟩
      invFun := fun J => ⟨J.val, J.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hmem := mem_squareProductFaces_iff hnc hφ sq C hC
  let shapeIso : {J : Subgroup (ι → T) // ⊥ ≤ J ∧
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) ∧ coordinateProduct J = J} ≃o ↥(squareProductFaces C) :=
    { toFun := fun J => ⟨sq ⟨J.val, J.property.1, J.property.2.1⟩,
        (hmem _).mpr (by simpa only [InvariantFaces.sub, sq.symm_apply_apply] using J.property.2.2)⟩
      invFun := fun p => ⟨InvariantFaces.sub sq p.val, (sq.symm p.val).property.1,
        (sq.symm p.val).property.2, (hmem p.val).mp p.property⟩
      left_inv := fun J => Subtype.ext (congrArg (fun z : InvariantAbove φ ⊥ => z.val)
        (sq.symm_apply_apply ⟨J.val, J.property.1, J.property.2.1⟩))
      right_inv := fun p => Subtype.ext (sq.apply_symm_apply p.val)
      map_rel_iff' := sq.le_iff_le }
  exact ⟨C, hC, ⟨localIso.trans (v.symm.trans shapeIso)⟩⟩

/-- In a square above the trivial subgroup, the local invariant subgroup poset
is the poset of selected edges and their common vertices, with bottom and top adjoined. -/
theorem invariant_coordinate_subgroup_square_shapes
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S) (hSproper : S ≠ ⊤)
    (hSs : ∀ i, Function.Surjective (fun d : S => d.val i)) (i : ι) :
    ∃ C : Finset (ZMod 4), (squareProductFaces C).card ∈ ({2, 3, 4, 5, 7} : Finset ℕ) ∧
      Nonempty ({J : Subgroup T // PreservesCoordinateSubgroup φ i J} ≃o ↥(squareProductFaces C)) := by
  obtain ⟨C, hC, v⟩ := coordinate_subgroup_product_faces hnc φ hφ sq i
  obtain ⟨p, hp, hSp⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  obtain ⟨j, rfl⟩ := (isFaceCoatom_iff_eq_edge p).mp hp
  have hCproper : C ≠ Finset.univ := by
    intro he
    have h := (hC j).mp (he.symm ▸ Finset.mem_univ j : j ∈ C)
    have hs (k : ι) (x : T) : ∃ d : InvariantFaces.sub sq (edgeFace j), d.val k = x := by
      obtain ⟨d, hd⟩ := hSs k x
      exact ⟨⟨d.val, hSp d.property⟩, hd⟩
    exact InvariantFaces.sub_coatom_ne_top sq hp
      (h.symm.trans ((coordinateProduct_eq_top_iff _).mpr hs))
  exact ⟨C, card_squareProductFaces C hCproper, v⟩

/-- With a full diagonal coatom, any other subdirect coatom is opposite to it.
The local invariant subgroup poset therefore has four or seven elements. -/
theorem invariant_coordinate_subgroup_square_shapes_of_full_diagonal
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S) (hSproper : S ≠ ⊤)
    (hSs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (k : ι) (hk : Function.Injective (fun d : S => d.val k)) (i : ι) :
    ∃ C : Finset (ZMod 4), (squareProductFaces C).card ∈ ({4, 7} : Finset ℕ) ∧
      Nonempty ({J : Subgroup T // PreservesCoordinateSubgroup φ i J} ≃o ↥(squareProductFaces C)) := by
  classical
  obtain ⟨C, hC, v⟩ := coordinate_subgroup_product_faces hnc φ hφ sq i
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  subst S
  obtain ⟨j, rfl⟩ := (isFaceCoatom_iff_eq_edge m).mp hm
  have hj : j ∉ C := fun h => InvariantFaces.sub_coatom_ne_top sq hm
    (((hC j).mp h).symm.trans ((coordinateProduct_eq_top_iff _).mpr hSs))
  have hopposite (l : ZMod 4) (hl : l ∉ C) (hjl : j ≠ l) :
      faceCoatomsAreOpposite (edgeFace j) (edgeFace l) := by
    rcases face_coatoms_opposite_or_adjacent _ _ hm (edge_is_coatom l)
      (fun he => hjl (edgeFace_injective he)) with hop | ⟨x, hx⟩
    · exact hop
    exfalso
    have hsL : ∀ k, Function.Surjective (coordEval (InvariantFaces.sub sq (edgeFace l)) k) := by
      by_contra h
      exact hl ((hC l).mpr (coordinateProduct_of_coatom_of_not_subdirect hφ sq (edge_is_coatom l) h))
    have hsJ := subdirect_inf_of_adjacent_subdirect_coatoms hnc hφ
      (fun a f hf => by simpa only [Subgroup.mem_bot.mp hf, map_one] using hf)
      sq hm (edge_is_coatom l) hx hSs hsL k
    apply hx.2.2.2.1
    apply (InvariantFaces.le_iff sq).mp
    intro f hf
    obtain ⟨d, hd⟩ := hsJ (f k)
    have hd' : (⟨d.val, d.property.1⟩ : InvariantFaces.sub sq (edgeFace j)) = ⟨f, hf⟩ := hk hd
    have he : d.val = f := congrArg Subtype.val hd'
    exact he ▸ d.property.2
  exact ⟨C, card_squareProductFaces_of_opposite C j hj hopposite, v⟩

/-- A proper subdirect overgroup leaves at most seven choices for the invariant
coordinate subgroup defining a product overgroup of the base. -/
theorem card_invariant_coordinate_subgroups_le_seven
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D S : Subgroup (ι → T)} (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D)
    (sq : {J : Subgroup (ι → T) // D ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    (hDS : D ≤ S) (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S) (hSproper : S ≠ ⊤)
    (hSs : ∀ i, Function.Surjective (fun d : S => d.val i)) (i : ι) :
    Nat.card {J : Subgroup T // D.map (Pi.evalMonoidHom (fun _ : ι => T) i) ≤ J ∧
      PreservesCoordinateSubgroup φ i J} ≤ 7 := by
  let F (p : P4) : Subgroup (ι → T) := (sq.symm p).val
  have hle {p q : P4} : F p ≤ F q ↔ p ≤ q := sq.symm.le_iff_le
  let b := sq ⟨D, le_rfl, hD⟩
  have hb : F b = D := congrArg Subtype.val (sq.symm_apply_apply _)
  have hBottom : F emptyFace = D :=
    le_antisymm ((hle.mpr (show emptyFace ≤ b from Finset.empty_subset _)).trans hb.le)
      (sq.symm emptyFace).property.1
  let t := sq ⟨⊤, le_top, fun _ _ _ => Subgroup.mem_top _⟩
  have ht : F t = ⊤ := congrArg Subtype.val (sq.symm_apply_apply _)
  have hTop : F fullFace = ⊤ :=
    top_unique (ht ▸ hle.mpr (show t ≤ fullFace from Finset.subset_univ _))
  let s := sq ⟨S, hDS, hS⟩
  have hs : F s = S := congrArg Subtype.val (sq.symm_apply_apply _)
  have hsp : s ≠ fullFace := fun he => hSproper (hs.symm.trans (he ▸ hTop))
  obtain ⟨m, _, hm, _, hsm, _, _⟩ := face_is_intersection_of_coatoms s hsp
  have hproper : F m ≠ ⊤ := fun h => hm.1 (sq.symm.injective (Subtype.ext (h.trans hTop.symm)))
  have hsub : S ≤ F m := hs ▸ hle.mpr hsm
  have hms (j) (x) : ∃ d : F m, d.val j = x := by
    obtain ⟨d, hd⟩ := hSs j x
    exact ⟨⟨d.val, hsub d.property⟩, hd⟩
  let v := invariantCoordinateProductOrderIso φ hφ i D hD
  let f (J : {J : Subgroup T // D.map (Pi.evalMonoidHom (fun _ : ι => T) i) ≤ J ∧
      PreservesCoordinateSubgroup φ i J}) : ↥(productFaceSupport m) := by
    let E := v.symm J
    let p := sq ⟨E.val, E.property.1, E.property.2.1⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_cases hp : p ≤ m
    · left
      have hFp : F p = E.val := congrArg Subtype.val (sq.symm_apply_apply _)
      have hEm : coordinateProduct E.val ≤ F m := by rwa [E.property.2.2, ← hFp, hle]
      have hE := eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ hEm hproper hms
        (sq.symm m).property.2
      have hED : E.val = D := le_antisymm (hE ▸ bot_le) E.property.1
      exact sq.symm.injective (Subtype.ext (hFp.trans (hED.trans hBottom.symm)))
    · exact Or.inr hp
  have hf : Function.Injective f := by
    intro J K h
    apply v.symm.injective
    apply Subtype.ext
    exact congrArg (fun E : {J : Subgroup (ι → T) //
      D ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} => E.val)
      (sq.injective (congrArg Subtype.val h))
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_productFaceSupport m hm]

/-- In a square of invariant subgroups of a simple power, a base with proper
coordinate projections is trivial if a proper overgroup projects onto every factor. -/
theorem eq_bot_of_invariant_square_with_subdirect_overgroup
    [MulAction.IsPretransitive A ι] [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {D E : Subgroup (ι → T)} (hD : ∀ (a : A) ⦃f⦄, f ∈ D → φ a f ∈ D)
    (sq : {J : Subgroup (ι → T) // D ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    (hDs : ¬ (∀ i, Function.Surjective (fun d : D => d.val i)))
    (hDE : D ≤ E) (hE : ∀ (a : A) ⦃f⦄, f ∈ E → φ a f ∈ E) (hEne : E ≠ ⊤)
    (hEs : ∀ i, Function.Surjective (fun d : E => d.val i)) : D = ⊥ := by
  classical
  by_contra hDne
  let IsSubdirect (J : Subgroup (ι → T)) := ∀ i, Function.Surjective (coordEval J i)
  let F (p : P4) : Subgroup (ι → T) := (sq.symm p).val
  have hle {p q : P4} : F p ≤ F q ↔ p ≤ q := sq.symm.le_iff_le
  have hmin (p : P4) : D ≤ F p := (sq.symm p).property.1
  have hInv (p : P4) (a : A) ⦃f⦄ (hf : f ∈ F p) : φ a f ∈ F p :=
    (sq.symm p).property.2 a hf
  have byFace (J : Subgroup (ι → T)) (hDJ : D ≤ J)
      (hJ : ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) : ∃ p, F p = J :=
    ⟨sq ⟨J, hDJ, hJ⟩, congrArg Subtype.val (sq.symm_apply_apply ⟨J, hDJ, hJ⟩)⟩
  have hBottom : F emptyFace = D := by
    obtain ⟨p, hp⟩ := byFace D le_rfl hD
    exact le_antisymm ((hle.mpr (show emptyFace ≤ p from Finset.empty_subset _)).trans hp.le)
      (hmin _)
  have hTop : F fullFace = ⊤ := by
    obtain ⟨p, hp⟩ := byFace ⊤ le_top (fun _ _ _ => Subgroup.mem_top _)
    exact top_unique (hp ▸ hle.mpr (show p ≤ fullFace from Finset.subset_univ _))
  have hProper {p : P4} (hp : isFaceCoatom p) : F p ≠ ⊤ :=
    fun h => hp.1 (sq.symm.injective (Subtype.ext (h.trans hTop.symm)))
  have locateCoatom (J : Subgroup (ι → T)) (hDJ : D ≤ J)
      (hJ : ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) (hJne : J ≠ ⊤) :
      ∃ p, isFaceCoatom p ∧ J ≤ F p := by
    obtain ⟨q, hq⟩ := byFace J hDJ hJ
    obtain ⟨p, _, hp, _, hqp, _, _⟩ := face_is_intersection_of_coatoms q
      (fun h => hJne (hq.symm.trans (h ▸ hTop)))
    exact ⟨p, hp, hq ▸ hle.mpr hqp⟩
  have hdisjoint {a b : P4} (hab : ∀ p : P4, p ≤ a → p ≤ b → p ≤ emptyFace) :
      F a ⊓ F b = D := by
    obtain ⟨p, hp⟩ := byFace (F a ⊓ F b) (le_inf (hmin a) (hmin b))
      (fun g h hh => ⟨hInv a g hh.1, hInv b g hh.2⟩)
    have hpa : p ≤ a := hle.mp (hp.symm ▸ inf_le_left)
    have hpb : p ≤ b := hle.mp (hp.symm ▸ inf_le_right)
    exact le_antisymm (hp ▸ hBottom ▸ hle.mpr (hab p hpa hpb)) (le_inf (hmin a) (hmin b))
  have hprod {p : P4} (hp : isFaceCoatom p) (hns : ¬ IsSubdirect (F p)) :
      coordinateProduct (F p) = F p := coordinateProduct_of_coatom_of_not_subdirect hφ sq hp hns
  have opposite {a b : P4} (ha : isFaceCoatom a) (hb : isFaceCoatom b)
      (hab : ∀ p : P4, p ≤ a → p ≤ b → p ≤ emptyFace) :
      IsSubdirect (F a) ∨ IsSubdirect (F b) := by
    by_cases hsa : IsSubdirect (F a)
    · exact Or.inl hsa
    right
    by_contra hsb
    have hfix := coordinateProduct_inf_of_fixed (hprod ha hsa) (hprod hb hsb)
    rw [hdisjoint hab] at hfix
    exact hDne (eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ
      (show coordinateProduct D ≤ E by rwa [hfix]) hEne hEs hE)
  have hP : coordinateProduct D ≠ ⊤ := fun h => hDs ((coordinateProduct_eq_top_iff _).mp h)
  obtain ⟨m, hm, hPm⟩ := locateCoatom _ (le_coordinateProduct D) (invariant_coordinateProduct hφ hD) hP
  obtain ⟨i, rfl⟩ := (isFaceCoatom_iff_eq_edge m).mp hm
  let s := edgeFace (i + 2)
  let b := edgeFace (i + 1)
  let c := edgeFace (i + 3)
  obtain ⟨hs, hb, hc, hms, hbc, hsb, hsc⟩ := face_coatom_configuration i
  have hs' : IsSubdirect (F s) := (opposite hm hs hms).resolve_left fun h =>
    hDne (eq_bot_of_coordinateProduct_le_proper_subdirect hnc hφ hPm (hProper hm) h (hInv _))
  have hMeet : coordinateProduct D ⊓ F s = D := by
    refine le_antisymm ((inf_le_inf_right _ hPm).trans (hdisjoint hms).le) ?_
    exact le_inf (le_coordinateProduct D) (hmin s)
  have hSetoid : coordinateSetoid D = coordinateSetoid (F s) := by
    simpa only [hMeet] using coordinateSetoid_product_inf hnc (hmin s)
      (exists_nontrivial_projection hφ hD hDne) hs'
  have adjacent {p x : P4} (hp : isFaceCoatom p) (hsp : faceCoatomsMeetAt s p x)
      (hp' : IsSubdirect (F p)) : False := by
    let J := F s ⊓ F p
    have hJs : IsSubdirect J := subdirect_inf_of_adjacent_subdirect_coatoms hnc hφ hD sq hs hp hsp hs' hp'
    have horder : coordinateSetoid (F p) ≤ coordinateSetoid (F s) :=
      hSetoid ▸ coordSetoid_antitone (hmin p)
    have hle' := refineCoords_antitone J horder
    rw [refineCoords_coordSetoid hnc (show J ≤ F s from inf_le_left) hJs,
      refineCoords_coordSetoid hnc (show J ≤ F p from inf_le_right) hJs] at hle'
    exact hsp.2.2.2.1 (hle.mp hle')
  exact (opposite hb hc hbc).elim (adjacent hb hsb) (adjacent hc hsc)

end InvariantSquare

section InnerAutomorphisms

variable {A X : Type*} [Group A] [Group X]

private def restrictInvariantAction (φ : A →* MulAut X) (S : Subgroup X)
    (hS : ∀ (a : A) ⦃x⦄, x ∈ S → φ a x ∈ S) : A →* MulAut S where
  toFun a :=
    { toFun := fun x => ⟨φ a x.val, hS a x.property⟩
      invFun := fun x => ⟨φ a⁻¹ x.val, hS a⁻¹ x.property⟩
      left_inv := fun x => Subtype.ext (by
        change φ a⁻¹ (φ a x.val) = x.val
        rw [map_inv, MulAut.inv_apply_self])
      right_inv := fun x => Subtype.ext (by
        change φ a (φ a⁻¹ x.val) = x.val
        rw [map_inv, MulAut.apply_inv_self])
      map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.val y.val) }
  map_one' := MulEquiv.ext fun x => Subtype.ext (by simp)
  map_mul' a b := MulEquiv.ext fun x => Subtype.ext (by
    change φ (a * b) x.val = φ a (φ b x.val)
    rw [map_mul, MulAut.mul_apply])

private theorem no_invariant_chain_in_coatom
    (φ : A →* MulAut X) (sq : InvariantAbove φ (⊥ : Subgroup X) ≃o P4)
    {m : P4} (hm : isFaceCoatom m) {U V : Subgroup (InvariantFaces.sub sq m)}
    (hU₀ : ⊥ < U) (hUV : U < V) (hV₁ : V < ⊤)
    (hU : ∀ (a : A) ⦃x⦄, x ∈ U → restrictInvariantAction φ _ (InvariantFaces.inv sq m) a x ∈ U)
    (hV : ∀ (a : A) ⦃x⦄, x ∈ V → restrictInvariantAction φ _ (InvariantFaces.inv sq m) a x ∈ V) : False := by
  let S := InvariantFaces.sub sq m
  let ψ := restrictInvariantAction φ S (InvariantFaces.inv sq m)
  have hInv (J : Subgroup S) (hJ : ∀ (a : A) ⦃x⦄, x ∈ J → ψ a x ∈ J)
      (a : A) ⦃x⦄ (hx : x ∈ J.map S.subtype) : φ a x ∈ J.map S.subtype := by
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨ψ a x, hJ a hx, rfl⟩
  obtain ⟨u, hu⟩ := InvariantFaces.exists_face sq (U.map S.subtype) bot_le (hInv U hU)
  obtain ⟨v, hv⟩ := InvariantFaces.exists_face sq (V.map S.subtype) bot_le (hInv V hV)
  have hbot : InvariantFaces.sub sq emptyFace = ⊥ := InvariantFaces.sub_empty sq
    (fun a x hx => by simpa only [Subgroup.mem_bot.mp hx, map_one] using hx)
  have htop : (⊤ : Subgroup S).map S.subtype = S := by
    rw [← MonoidHom.range_eq_map, S.range_subtype]
  refine no_face_chain_below_coatom m u v hm ?_
    ((InvariantFaces.le_iff sq).mp (hu.symm ▸ hv.symm ▸ Subgroup.map_mono hUV.le)) ?_
    ((InvariantFaces.le_iff sq).mp (hv.symm ▸ Subgroup.map_subtype_le V)) ?_
  · intro he
    have h : U.map S.subtype = ⊥ := hu.symm.trans ((congrArg (InvariantFaces.sub sq) he).trans hbot)
    exact hU₀.ne (Subgroup.map_subtype_inj.mp (h.trans (Subgroup.map_bot _).symm)).symm
  · intro he
    exact hUV.ne (Subgroup.map_subtype_inj.mp (hu.symm.trans ((congrArg (InvariantFaces.sub sq) he).trans hv)))
  · intro he
    exact hV₁.ne (Subgroup.map_subtype_inj.mp (hv.symm.trans ((congrArg (InvariantFaces.sub sq) he).trans htop.symm)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-332037.lean#L162
private instance innerAutNormal (X : Type*) [Group X] : (MulAut.conj (G := X)).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ e
    refine ⟨e x, ?_⟩
    ext y
    change e x * y * (e x)⁻¹ = e (x * e⁻¹ y * x⁻¹)
    simp

/-- The quotient of the automorphism group by its inner automorphisms. -/
abbrev OuterAutomorphisms (X : Type*) [Group X] := MulAut X ⧸ (MulAut.conj (G := X)).range

private theorem eq_one_of_inner_on_invariant_coatom
    (φ : A →* MulAut X)
    (sq : InvariantAbove φ (⊥ : Subgroup X) ≃o P4) {m : P4} (hm : isFaceCoatom m)
    (hNormal : ∀ J : Subgroup X, J ≤ InvariantFaces.sub sq m →
      (∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J) →
      (J.subgroupOf (InvariantFaces.sub sq m)).Normal → J = ⊥ ∨ J = InvariantFaces.sub sq m)
    (a : A) (s : InvariantFaces.sub sq m)
    (ha : ∀ t : InvariantFaces.sub sq m, φ a t.val = s.val * t.val * s.val⁻¹) : s = 1 := by
  obtain ⟨i, rfl⟩ := (isFaceCoatom_iff_eq_edge m).mp hm
  let m := edgeFace i
  let u := vertexFace i
  let v := vertexFace (i + 1)
  obtain ⟨hu₀, hv₀, hum, hvm, huv, hvu, hu, hv, hfaces⟩ := exists_coatom_vertices i
  let F := InvariantFaces.sub sq
  let S := F m
  let U := F u
  let V := F v
  let ψ := restrictInvariantAction φ S (InvariantFaces.inv sq m)
  let K := ψ.range.comap (MulAut.conj : S →* MulAut S)
  let J := K.map S.subtype
  have hU : U ≤ S := (InvariantFaces.le_iff sq).mpr hu
  have hV : V ≤ S := (InvariantFaces.le_iff sq).mpr hv
  have hJ : J ≤ S := fun _ ⟨t, _, e⟩ => e ▸ t.property
  have h0 : F emptyFace = ⊥ := InvariantFaces.sub_empty sq
    (fun a x hx => by simpa only [Subgroup.mem_bot.mp hx, map_one] using hx)
  have hJs (b : A) ⦃x⦄ (hx : x ∈ J) : φ b x ∈ J := by
    obtain ⟨t, ⟨c, hc⟩, rfl⟩ := hx
    refine ⟨ψ b t, ?_, rfl⟩
    change MulAut.conj (ψ b t) ∈ ψ.range
    refine ⟨b * c * b⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hc]
    ext y
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
      MulAut.apply_inv_self]
    rfl
  have hNorm (p : P4) (hp : p ≤ m) : J ≤ Subgroup.normalizer (F p : Set X) := by
    rintro x ⟨t, ⟨b, hb⟩, rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    change y ∈ F p ↔ t.val * y * t.val⁻¹ ∈ F p
    by_cases hy : y ∈ S
    · have he := congrArg (fun z : MulAut S => (z ⟨y, hy⟩).val) hb
      change φ b y = t.val * y * t.val⁻¹ at he
      rw [← he]
      refine ⟨fun h => InvariantFaces.inv sq p b h, fun h => ?_⟩
      have h' := InvariantFaces.inv sq p b⁻¹ h
      simpa only [map_inv, MulAut.inv_apply_self] using h'
    · have hn : t.val * y * t.val⁻¹ ∉ S := by
        intro h
        apply hy
        simpa [mul_assoc] using S.mul_mem (S.mul_mem (S.inv_mem t.property) h) t.property
      exact ⟨fun h => (hy ((InvariantFaces.le_iff sq).mpr hp h)).elim,
        fun h => (hn ((InvariantFaces.le_iff sq).mpr hp h)).elim⟩
  have hUVinv (b : A) ⦃x⦄ (hx : x ∈ U ⊔ V) : φ b x ∈ U ⊔ V := by
    have hle : U ⊔ V ≤ (U ⊔ V).comap (φ b).toMonoidHom :=
      sup_le (fun _ hx => SetLike.le_def.mp le_sup_left (InvariantFaces.inv sq u b hx))
        (fun _ hx => SetLike.le_def.mp le_sup_right (InvariantFaces.inv sq v b hx))
    exact hle hx
  have hUV : U ⊔ V = S := by
    obtain ⟨p, hp⟩ := InvariantFaces.exists_face sq (U ⊔ V) bot_le hUVinv
    have hup : u ≤ p := (InvariantFaces.le_iff sq).mp (hp.symm ▸ le_sup_left)
    have hvp : v ≤ p := (InvariantFaces.le_iff sq).mp (hp.symm ▸ le_sup_right)
    rcases hfaces p ((InvariantFaces.le_iff sq).mp (hp.symm ▸ sup_le hU hV)) with h | h | h | h
    · exact (hu₀ (le_antisymm (h ▸ hup) (Finset.empty_subset _))).elim
    · exact (hvu (h ▸ hvp)).elim
    · exact (huv (h ▸ hup)).elim
    · exact hp.symm.trans (congrArg F h)
  have no_normal (p : P4) (hp : p ≤ m) (hp₀ : p ≠ emptyFace) (hpm : p ≠ m)
      (hn : S ≤ Subgroup.normalizer (F p : Set X)) : False := by
    rcases hNormal (F p) ((InvariantFaces.le_iff sq).mpr hp) (InvariantFaces.inv sq p)
      ((Subgroup.normal_subgroupOf_iff_le_normalizer ((InvariantFaces.le_iff sq).mpr hp)).mpr hn)
      with he | he
    · exact hp₀ (InvariantFaces.sub_injective sq (he.trans h0.symm))
    · exact hpm (InvariantFaces.sub_injective sq he)
  have hJ0 : J = ⊥ := by
    obtain ⟨p, hp⟩ := InvariantFaces.exists_face sq J bot_le hJs
    rcases hfaces p ((InvariantFaces.le_iff sq).mp (hp.symm ▸ hJ)) with h | h | h | h
    · exact hp.symm.trans ((congrArg F h).trans h0)
    · apply (no_normal v hv hv₀ hvm ?_).elim
      rw [← hUV]
      have he : J = U := hp.symm.trans (congrArg F h)
      exact sup_le (he ▸ hNorm v hv) V.le_normalizer
    · apply (no_normal u hu hu₀ hum ?_).elim
      rw [← hUV]
      have he : J = V := hp.symm.trans (congrArg F h)
      exact sup_le U.le_normalizer (he ▸ hNorm u hu)
    · have he : J = S := hp.symm.trans (congrArg F h)
      exact (no_normal u hu hu₀ hum (he ▸ hNorm u hu)).elim
  have hs : s.val ∈ J := by
    refine ⟨s, ⟨a, MulEquiv.ext fun t => Subtype.ext (ha t)⟩, rfl⟩
  rw [hJ0] at hs
  exact Subtype.ext (Subgroup.mem_bot.mp hs)

end InnerAutomorphisms

section SubdirectCoatomAction

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

private theorem not_isPGroup_of_nonabelian_simple [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (p : ℕ) [Fact p.Prime] (h : IsPGroup p T) : False := by
  have hn := (Subgroup.nontrivial_iff_ne_bot (Subgroup.center T)).mp h.center_nontrivial
  have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) inferInstance).resolve_left hn
  exact hnc (Subgroup.center_eq_top_iff.mp ht)

private theorem sylow_ne_top_of_nonabelian_simple [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {p : ℕ} [Fact p.Prime] (P : Sylow p T) : (P : Subgroup T) ≠ ⊤ := by
  intro h
  have he := P.isPGroup'
  rw [h] at he
  exact not_isPGroup_of_nonabelian_simple hnc p
    (he.of_injective (Subgroup.topEquiv (G := T)).symm.toMonoidHom
      (Subgroup.topEquiv (G := T)).symm.injective)

/-- A Sylow subgroup fixed by an automorphism action on a finite nonabelian simple
group yields a chain of two proper nontrivial invariant subgroups. -/
theorem exists_invariant_chain_of_fixed_sylow [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut T)
    {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card T) (P : Sylow p T)
    (hP : ∀ (a : A), (P : Subgroup T).map (φ a).toMonoidHom = P) :
    ∃ U V : Subgroup T, ⊥ < U ∧ U < V ∧ V < ⊤ ∧
      (∀ (a : A) ⦃x⦄, x ∈ U → φ a x ∈ U) ∧ (∀ (a : A) ⦃x⦄, x ∈ V → φ a x ∈ V) := by
  classical
  let Q : Subgroup T := P
  have hQ₀ : Q ≠ ⊥ := P.ne_bot_of_dvd_card hp
  have hQ₁ : Q ≠ ⊤ := sylow_ne_top_of_nonabelian_simple hnc P
  have hQinv (a : A) ⦃x⦄ (hx : x ∈ Q) : φ a x ∈ Q := by
    have hm := Subgroup.mem_map_of_mem (φ a).toMonoidHom hx
    change φ a x ∈ (P : Subgroup T).map (φ a).toMonoidHom at hm
    rwa [hP a] at hm
  by_cases hcomm : IsMulCommutative Q
  · let N := Subgroup.normalizer (Q : Set T)
    have hN₁ : N ≠ ⊤ := fun he => hQ₁ ((IsSimpleGroup.eq_bot_or_eq_top_of_normal Q
      (Subgroup.normalizer_eq_top_iff.mp he)).resolve_left hQ₀)
    have hQN : Q < N := by
      refine lt_of_le_of_ne Q.le_normalizer fun he => ?_
      have hc : N ≤ Subgroup.centralizer (Q : Set T) := by
        rw [← he]
        intro x hx
        exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
          congrArg (fun w : Q => w.val) (hcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
      let f := MonoidHom.transferSylow P hc
      have h := MonoidHom.ker_transferSylow_isComplement' P hc
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with h₀ | h₁
      · have ht := h.sup_eq_top
        change f.ker ⊔ Q = ⊤ at ht
        exact hQ₁ (by simpa [h₀] using ht)
      · have h' : Subgroup.IsComplement' f.ker Q := h
        rw [h₁, Subgroup.isComplement'_top_left] at h'
        exact hQ₀ h'
    refine ⟨Q, N, bot_lt_iff_ne_bot.mpr hQ₀, hQN, lt_top_iff_ne_top.mpr hN₁, hQinv, ?_⟩
    intro a x hx
    have hm := Subgroup.mem_map_of_mem (φ a).toMonoidHom hx
    rwa [Subgroup.map_equiv_normalizer_eq, hP a] at hm
  · let Z := Subgroup.center Q
    let U := Z.map Q.subtype
    have hnon : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ₀
    let := hnon
    have hZ₀ : Z ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot Z).mp P.isPGroup'.center_nontrivial
    have hZ₁ : Z ≠ ⊤ := fun he => hcomm (Subgroup.center_eq_top_iff.mp he)
    have hU₀ : U ≠ ⊥ := fun he => hZ₀ (Subgroup.map_subtype_inj.mp (he.trans (Subgroup.map_bot _).symm))
    have hUQ : U < Q := by
      refine lt_of_le_of_ne (fun _ ⟨x, _, hx⟩ => hx ▸ x.property) fun he => ?_
      have ht : (⊤ : Subgroup Q).map Q.subtype = Q := by
        rw [← MonoidHom.range_eq_map, Q.range_subtype]
      exact hZ₁ (Subgroup.map_subtype_inj.mp (he.trans ht.symm))
    refine ⟨U, Q, bot_lt_iff_ne_bot.mpr hU₀, hUQ, lt_top_iff_ne_top.mpr hQ₁, ?_, hQinv⟩
    rintro a _ ⟨x, hx, rfl⟩
    let ψ := restrictInvariantAction φ Q hQinv
    exact ⟨ψ a x, (Subgroup.characteristic_iff_le_comap.mp inferInstance (ψ a)) hx, rfl⟩

/-- An automorphism action of a finite p-group on a nonabelian finite simple group
always has two comparable proper nontrivial invariant subgroups. -/
theorem exists_invariant_chain_of_pGroup_action [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut T) {p : ℕ} [Fact p.Prime] (hA : IsPGroup p A) :
    ∃ U V : Subgroup T, ⊥ < U ∧ U < V ∧ V < ⊤ ∧
      (∀ (a : A) ⦃x⦄, x ∈ U → φ a x ∈ U) ∧ (∀ (a : A) ⦃x⦄, x ∈ V → φ a x ∈ V) := by
  obtain ⟨r, hr, hrd, hcd⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card T ∧ ¬ p ∣ Nat.card (Sylow r T) := by
    by_cases hp : p ∣ Nat.card T
    · exact ⟨p, Fact.out, hp, not_dvd_card_sylow p T⟩
    · obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (n := Nat.card T) Finite.one_lt_card.ne'
      let _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨P⟩ := Sylow.nonempty (p := r) (G := T)
      exact ⟨r, hr, hrd, fun h => hp (h.trans (P.card_dvd_index.trans P.index_dvd_card))⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : MulDistribMulAction (MulAut T) T := MulAut.applyMulDistribMulAction
  let _ : MulAction A (Sylow r T) := MulAction.compHom (Sylow r T) φ
  obtain ⟨P, hP⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r T) hcd
  apply exists_invariant_chain_of_fixed_sylow hnc φ hrd P
  intro a
  exact congrArg Sylow.toSubgroup (MulAction.mem_fixedPoints.mp hP a)

private theorem eq_bot_or_eq_of_normal_invariant_subdirect
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    {φ : A →* MulAut (ι → T)}
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    {S : Subgroup (ι → T)} (hSs : ∀ i, Function.Surjective (coordEval S i))
    (J : Subgroup (ι → T)) (hJS : J ≤ S)
    (hJ : ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) (hJn : (J.subgroupOf S).Normal) : J = ⊥ ∨ J = S := by
  by_cases hJ₀ : J = ⊥
  · exact Or.inl hJ₀
  right
  have hJs (i : ι) : Function.Surjective (coordEval J i) := by
    let M := (J.subgroupOf S).map (coordEval S i)
    have hMn : M.Normal := hJn.map (coordEval S i) (hSs i)
    obtain ⟨d, hd⟩ := exists_nontrivial_projection hφ hJ hJ₀ i
    have hdm : d.val i ∈ M := ⟨⟨d.val, hJS d.property⟩, d.property, rfl⟩
    have hM : M = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M hMn).resolve_left fun he =>
      hd (Subgroup.mem_bot.mp (show d.val i ∈ (⊥ : Subgroup T) by rwa [← he]))
    intro t
    obtain ⟨s, hs, he⟩ : t ∈ M := hM.symm ▸ Subgroup.mem_top t
    exact ⟨⟨s.val, hs⟩, he⟩
  have hSetoid : coordinateSetoid J = coordinateSetoid S := by
    refine le_antisymm ?_ (coordSetoid_antitone hJS)
    intro i j hij
    by_contra h
    apply hnc
    refine ⟨⟨fun x y => ?_⟩⟩
    have hker := map_ker_eq_top_of_not_coordSetoid hSs h
    obtain ⟨s, hsj, hsi⟩ : x ∈ (coordEval S j).ker.map (coordEval S i) :=
      hker.symm ▸ Subgroup.mem_top x
    obtain ⟨d, hdi⟩ := hJs i y
    have hconj := hJn.conj_mem ⟨d.val, hJS d.property⟩ d.property s
    let c : J := ⟨(s.val * d.val * s.val⁻¹) * d.val⁻¹, J.mul_mem hconj (J.inv_mem d.property)⟩
    have hcj : c.val j = 1 := by
      change s.val j = 1 at hsj
      change s.val j * d.val j * (s.val j)⁻¹ * (d.val j)⁻¹ = 1
      simp [hsj]
    have hci := ((coordSetoid_iff J i j).mp hij c).mpr hcj
    change s.val i * d.val i * (s.val i)⁻¹ * (d.val i)⁻¹ = 1 at hci
    change s.val i = x at hsi
    change d.val i = y at hdi
    rw [hsi, hdi] at hci
    exact commutatorElement_eq_one_iff_mul_comm.mp hci
  rw [← refineCoords_coordSetoid hnc (le_rfl : J ≤ J) hJs, hSetoid,
    refineCoords_coordSetoid hnc hJS hJs]

/-- In a square above the trivial subgroup, the induced action on a subdirect
coatom contains no nonidentity inner automorphism of that coatom. -/
theorem eq_one_of_inner_on_subdirect_square_coatom
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hSs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (a : A) (s : S) (ha : ∀ t : S, φ a t.val = s.val * t.val * s.val⁻¹) : s = 1 := by
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  subst S
  exact eq_one_of_inner_on_invariant_coatom φ sq hm
    (eq_bot_or_eq_of_normal_invariant_subdirect hnc hφ hSs) a s ha

private theorem eight_le_card_subgroups_of_nonabelian_simple
    [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T) : 8 ≤ Nat.card (Subgroup T) := by
  have hPrimePow : ¬ IsPrimePow (Nat.card T) := by
    intro h
    obtain ⟨p, _, hp', _, hp⟩ := (isPrimePow_nat_iff _).mp h
    let _ : Fact p.Prime := ⟨hp'⟩
    exact not_isPGroup_of_nonabelian_simple hnc p (IsPGroup.of_card hp.symm)
  obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le Finite.one_lt_card).mp hPrimePow
  have hp' : p.Prime ∧ p ∣ Nat.card T := ⟨Nat.prime_of_mem_primeFactors hp,
    Nat.dvd_of_mem_primeFactors hp⟩
  have hq' : q.Prime ∧ q ∣ Nat.card T := ⟨Nat.prime_of_mem_primeFactors hq,
    Nat.dvd_of_mem_primeFactors hq⟩
  have nSylow (r : ℕ) [Fact r.Prime] (hr : r ∣ Nat.card T) : r + 1 ≤ Nat.card (Sylow r T) := by
    have hnon : Nontrivial (Sylow r T) := by
      by_contra h
      let _ : Subsingleton (Sylow r T) := not_nontrivial_iff_subsingleton.mp h
      obtain ⟨P⟩ := Sylow.nonempty (p := r) (G := T)
      have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup T) P.normal_of_subsingleton)
        |>.resolve_left (P.ne_bot_of_dvd_card hr)
      exact sylow_ne_top_of_nonabelian_simple hnc P ht
    let := hnon
    have hm : 1 < Nat.card (Sylow r T) := Finite.one_lt_card
    have hd := (Nat.modEq_iff_dvd' hm.le).mp (card_sylow_modEq_one r T).symm
    have := Nat.le_of_dvd (show 0 < Nat.card (Sylow r T) - 1 by omega) hd
    omega
  let _ : Fact p.Prime := ⟨hp'.1⟩
  let _ : Fact q.Prime := ⟨hq'.1⟩
  have hnonEq (P : Sylow p T) (Q : Sylow q T) : (P : Subgroup T) ≠ Q := by
    intro h
    obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    have hd := Q.dvd_card_of_dvd_card hq'.2
    change q ∣ Nat.card (Q : Subgroup T) at hd
    rw [← h] at hd
    change Nat.card (P : Subgroup T) = p ^ n at hn
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq'.1 hp'.1).mp (hq'.1.dvd_of_dvd_pow (hn ▸ hd))).symm
  let F : Option (Sylow p T ⊕ Sylow q T) → Subgroup T
    | none => ⊥
    | some (.inl P) => P
    | some (.inr Q) => Q
  have hF : Function.Injective F := by
    rintro (_ | (P | Q)) (_ | (P' | Q')) h
    · rfl
    · exact (P'.ne_bot_of_dvd_card hp'.2 h.symm).elim
    · exact (Q'.ne_bot_of_dvd_card hq'.2 h.symm).elim
    · exact (P.ne_bot_of_dvd_card hp'.2 h).elim
    · exact congrArg (fun R => some (Sum.inl R)) (Sylow.ext h)
    · exact (hnonEq P Q' h).elim
    · exact (Q.ne_bot_of_dvd_card hq'.2 h).elim
    · exact (hnonEq P' Q h.symm).elim
    · exact congrArg (fun R => some (Sum.inr R)) (Sylow.ext h)
  have hc := Nat.card_le_card_of_injective F hF
  let _ := Fintype.ofFinite (Sylow p T)
  let _ := Fintype.ofFinite (Sylow q T)
  have hc' : Nat.card (Sylow p T) + Nat.card (Sylow q T) + 1 ≤ Nat.card (Subgroup T) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum] using hc
  have hp₂ := hp'.1.two_le
  have hq₂ := hq'.1.two_le
  have hpS := nSylow p hp'.2
  have hqS := nSylow q hq'.2
  omega

/-- An inner action on an injective coordinate projection of a subdirect coatom
is trivial on that coordinate. -/
theorem eq_one_of_inner_coordinate_action_of_full_diagonal
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hSs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (i : ι) (hi : Function.Injective (fun d : S => d.val i))
    (a : A) {x : T} (hx : ∀ f : ι → T, φ a f i = x * f i * x⁻¹) : x = 1 := by
  obtain ⟨s, hs⟩ := hSs i x
  change s.val i = x at hs
  have hs₁ : s = 1 := by
    apply eq_one_of_inner_on_subdirect_square_coatom hnc φ hφ sq hS hSproper hSs hmax a
    intro t
    have he : (⟨φ a t.val, hS a t.property⟩ : S) = s * t * s⁻¹ := by
      apply hi
      change φ a t.val i = s.val i * t.val i * (s.val i)⁻¹
      rw [hs, hx]
    exact congrArg (fun d : S => d.val) he
  exact hs.symm.trans (congrArg (fun d : S => d.val i) hs₁)

/-- A subdirect coatom with an injective projection forces some element of the
corresponding coordinate stabilizer to act by an outer automorphism on that factor. -/
theorem no_invariant_square_with_inner_stabilizer_of_full_diagonal
    [Finite ι] [Finite T] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hSs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (i : ι) (hi : Function.Injective (fun d : S => d.val i))
    (hInner : ∀ a : A, a • i = i → ∃ x : T, ∀ f : ι → T, φ a f i = x * f i * x⁻¹) : False := by
  have hfix (a : A) (ha : a • i = i) (f : ι → T) : φ a f i = f i := by
    obtain ⟨x, hx⟩ := hInner a ha
    have hx₁ := eq_one_of_inner_coordinate_action_of_full_diagonal hnc φ hφ sq hS hSproper
      hSs hmax i hi a hx
    simp [hx f, hx₁]
  let f (J : Subgroup T) : {J : Subgroup T // (⊥ : Subgroup (ι → T)).map
      (Pi.evalMonoidHom (fun _ : ι => T) i) ≤ J ∧ PreservesCoordinateSubgroup φ i J} :=
    ⟨J, by rw [Subgroup.map_bot]; exact bot_le, fun a ha g hg => by rwa [hfix a ha g]⟩
  have hcard := Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)
  have hseven := card_invariant_coordinate_subgroups_le_seven hnc φ hφ
    (D := ⊥) (fun a g hg => by simpa only [Subgroup.mem_bot.mp hg, map_one] using hg)
    sq bot_le hS hSproper hSs i
  have height := eight_le_card_subgroups_of_nonabelian_simple hnc
  omega

end SubdirectCoatomAction

/-- A finite nonabelian simple coatom in an invariant square must have an outer
automorphism group whose order has at least two distinct prime divisors. -/
theorem no_invariant_square_with_prime_power_outer_of_simple_coatom
    {A X : Type*} [Group A] [Group X]
    (φ : A →* MulAut X)
    (sq : {J : Subgroup X // ⊥ ≤ J ∧ ∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J} ≃o P4)
    {S : Subgroup X} [Finite S] [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S)
    (hS : ∀ (a : A) ⦃x⦄, x ∈ S → φ a x ∈ S) (hSproper : S ≠ ⊤)
    (hmax : ∀ J : Subgroup X, S ≤ J →
      (∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J) → J = S ∨ J = ⊤)
    (p : ℕ) [Fact p.Prime] (hp : IsPGroup p (OuterAutomorphisms S)) : False := by
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  subst S
  let S := InvariantFaces.sub sq m
  let ψ := restrictInvariantAction φ S (InvariantFaces.inv sq m)
  let q := (QuotientGroup.mk' (MulAut.conj (G := S)).range).comp ψ.range.subtype
  have hq : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    refine eq_bot_iff.mpr fun f hf => ?_
    have hf₁ : (f.val : OuterAutomorphisms S) = 1 := hf
    obtain ⟨s, hs⟩ := (QuotientGroup.eq_one_iff f.val).mp hf₁
    obtain ⟨a, ha⟩ := f.property
    have hass := ha.trans hs.symm
    have hN (J : Subgroup X) (hJS : J ≤ S) (hJn : (J.subgroupOf S).Normal) : J = ⊥ ∨ J = S := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (J.subgroupOf S) hJn with he | he
      · have h := congrArg (Subgroup.map S.subtype) he
        rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hJS, Subgroup.map_bot] at h
        exact Or.inl h
      · have h := congrArg (Subgroup.map S.subtype) he
        rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hJS,
          ← MonoidHom.range_eq_map, S.range_subtype] at h
        exact Or.inr h
    have hs₁ : s = 1 := by
      exact eq_one_of_inner_on_invariant_coatom φ sq hm (fun J hJS _ => hN J hJS) a s
        (fun t => congrArg (fun z : MulAut S => (z t).val) hass)
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    change f.val = 1
    exact hs.symm.trans (by rw [hs₁, map_one])
  have hpψ := hp.of_injective q hq
  obtain ⟨U, V, hU₀, hUV, hV₁, hU, hV⟩ :=
    exists_invariant_chain_of_pGroup_action hnc ψ.range.subtype hpψ
  exact no_invariant_chain_in_coatom φ sq hm hU₀ hUV hV₁
    (fun a x hx => hU (ψ.rangeRestrict a) hx) (fun a x hx => hV (ψ.rangeRestrict a) hx)

section SolvableInvariantSubgroups

variable {A T : Type*} [Group A] [Group T]

private abbrev PreservedSubgroup (φ : A →* MulAut T) (J : Subgroup T) : Prop :=
  ∀ (a : A) ⦃x⦄, x ∈ J → φ a x ∈ J

private theorem map_eq_self_of_preserved (φ : A →* MulAut T) {J : Subgroup T}
    (hJ : PreservedSubgroup φ J) (a : A) : J.map (φ a).toMonoidHom = J := by
  refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hJ a hx) fun x hx => ?_
  refine ⟨φ a⁻¹ x, hJ a⁻¹ hx, ?_⟩
  change φ a (φ a⁻¹ x) = x
  rw [map_inv, MulAut.apply_inv_self]

private theorem preserved_map_of_characteristic (φ : A →* MulAut T) {J : Subgroup T}
    (hJ : PreservedSubgroup φ J) (K : Subgroup J) [K.Characteristic] :
    PreservedSubgroup φ (K.map J.subtype) := by
  rintro a _ ⟨x, hx, rfl⟩
  let ψ := restrictInvariantAction φ J hJ
  exact ⟨ψ a x, (Subgroup.characteristic_iff_le_comap.mp inferInstance (ψ a)) hx, rfl⟩

private theorem normalizer_eq_of_no_invariant_chain [IsSimpleGroup T]
    (φ : A →* MulAut T)
    (hchain : ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
      PreservedSubgroup φ U → PreservedSubgroup φ V → False)
    {J : Subgroup T} (hJ₀ : ⊥ < J) (hJ₁ : J < ⊤) (hJ : PreservedSubgroup φ J) :
    Subgroup.normalizer (J : Set T) = J := by
  let N := Subgroup.normalizer (J : Set T)
  have hN₁ : N < ⊤ := lt_top_iff_ne_top.mpr fun hN =>
    hJ₁.ne ((IsSimpleGroup.eq_bot_or_eq_top_of_normal J
      (Subgroup.normalizer_eq_top_iff.mp hN)).resolve_left hJ₀.ne')
  by_contra hne
  apply hchain J N hJ₀ (lt_of_le_of_ne J.le_normalizer (Ne.symm hne)) hN₁ hJ
  intro a x hx
  have h := Subgroup.mem_map_of_mem (φ a).toMonoidHom hx
  rwa [Subgroup.map_equiv_normalizer_eq, map_eq_self_of_preserved φ hJ] at h

private theorem eq_bot_of_isPGroup_of_no_invariant_chain [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut T)
    (hchain : ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
      PreservedSubgroup φ U → PreservedSubgroup φ V → False)
    {p : ℕ} [Fact p.Prime] {J : Subgroup T} (hp : IsPGroup p J)
    (hJ : PreservedSubgroup φ J) : J = ⊥ := by
  by_contra hJ₀
  obtain ⟨P, hJP⟩ := hp.exists_le_sylow
  have hJ₁ : J < ⊤ := lt_of_le_of_lt hJP (lt_top_iff_ne_top.mpr
    (sylow_ne_top_of_nonabelian_simple hnc P))
  have hN := normalizer_eq_of_no_invariant_chain φ hchain (bot_lt_iff_ne_bot.mpr hJ₀) hJ₁ hJ
  have hlocal : Subgroup.normalizer (J.subgroupOf (P : Subgroup T) : Set P) =
      J.subgroupOf (P : Subgroup T) := by
    rw [← Subgroup.subgroupOf_normalizer_eq hJP, hN]
  let _ := P.isPGroup'.isNilpotent
  have htop := (normalizerCondition_iff_only_full_group_self_normalizing.mp
    (Group.normalizerCondition_of_isNilpotent (G := P))) _ hlocal
  have he : J = (P : Subgroup T) := le_antisymm hJP (Subgroup.subgroupOf_eq_top.mp htop)
  have hd : p ∣ Nat.card T := by
    have hnon : Nontrivial J := (Subgroup.nontrivial_iff_ne_bot J).mpr hJ₀
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
    have hpos : 0 < n := by
      by_contra! hz
      have hc : 1 < Nat.card J := Finite.one_lt_card
      rw [hn, Nat.eq_zero_of_le_zero hz, pow_zero] at hc
      exact (lt_irrefl _ hc)
    exact (show p ∣ Nat.card J by rw [hn]; exact dvd_pow_self p hpos.ne').trans J.card_subgroup_dvd_card
  have hP (a : A) : (P : Subgroup T).map (φ a).toMonoidHom = P := by
    rw [← he]
    exact map_eq_self_of_preserved φ hJ a
  obtain ⟨U, V, hU, hUV, hV, hUi, hVi⟩ := exists_invariant_chain_of_fixed_sylow hnc φ hd P hP
  exact hchain U V hU hUV hV hUi hVi

private theorem eq_bot_of_solvable_of_no_invariant_chain [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut T)
    (hchain : ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
      PreservedSubgroup φ U → PreservedSubgroup φ V → False)
    {J : Subgroup T} (hJ : PreservedSubgroup φ J) [Group.IsSolvable J] : J = ⊥ := by
  by_contra hJ₀
  let _ : Nontrivial J := (Subgroup.nontrivial_iff_ne_bot J).mpr hJ₀
  have hJ₁ : J < ⊤ := lt_top_iff_ne_top.mpr fun he => by
    subst J
    have hsol : Group.IsSolvable T :=
      Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := T)).toMonoidHom)
        (Subgroup.topEquiv (G := T)).surjective
    exact hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩
  have hchar (K : Subgroup J) [K.Characteristic] (hK : K < ⊤) : K = ⊥ := by
    by_contra hK₀
    apply hchain (K.map J.subtype) J _ _ hJ₁ (preserved_map_of_characteristic φ hJ K) hJ
    · rw [← Subgroup.map_bot J.subtype]
      exact (Subgroup.map_subtype_lt_map_subtype).mpr (bot_lt_iff_ne_bot.mpr hK₀)
    · have htop : (⊤ : Subgroup J).map J.subtype = J := by
        rw [← MonoidHom.range_eq_map, J.range_subtype]
      exact ((Subgroup.map_subtype_lt_map_subtype).mpr hK).trans_eq htop
  have hcomm := (commutator_eq_bot_iff J).mp
    (hchar (commutator J) (Group.IsSolvable.commutator_lt_top_of_nontrivial J))
  let _ := hcomm
  obtain ⟨p, hprime, hpdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.card J) Finite.one_lt_card.ne'
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := J)
  let _ := P.characteristic_of_normal (inferInstance : (P : Subgroup J).Normal)
  have hP : (P : Subgroup J) = ⊤ := by
    by_contra hP₁
    exact P.ne_bot_of_dvd_card hpdvd (hchar P (lt_top_iff_ne_top.mpr hP₁))
  have hp := P.isPGroup'
  rw [hP] at hp
  exact hJ₀ (eq_bot_of_isPGroup_of_no_invariant_chain hnc φ hchain
    (hp.of_injective (Subgroup.topEquiv (G := J)).symm.toMonoidHom
      (Subgroup.topEquiv (G := J)).symm.injective) hJ)

private theorem conj_injective_of_nonabelian_simple [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) : Function.Injective (MulAut.conj : T →* MulAut T) := by
  have hz : Subgroup.center T = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) inferInstance).resolve_right
      (fun h => hnc (Subgroup.center_eq_top_iff.mp h))
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine le_antisymm (fun x hx => ?_) bot_le
  have hxz : x ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have he := congrArg (fun α : MulAut T => α y) (MonoidHom.mem_ker.mp hx)
    change x * y * x⁻¹ = y at he
    exact (eq_mul_inv_iff_mul_eq.mp he.symm)
  rwa [hz] at hxz

private theorem eq_one_of_inner_in_normal_solvable_subgroup [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (B : Subgroup (MulAut T))
    (hchain : ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
      PreservedSubgroup B.subtype U → PreservedSubgroup B.subtype V → False)
    (K : Subgroup B) [K.Normal] [Group.IsSolvable K]
    {x : T} (hx : MulAut.conj x ∈ K.map B.subtype) : x = 1 := by
  let J := (K.map B.subtype).comap (MulAut.conj : T →* MulAut T)
  let inclusion := B.subtype.comp K.subtype
  let e := inclusion.ofInjective (B.subtype_injective.comp K.subtype_injective)
  let lift := (MulAut.conj.comp J.subtype).codRestrict inclusion.range fun t => by
    obtain ⟨k, hk, hkt⟩ := t.property
    exact ⟨⟨k, hk⟩, hkt⟩
  let f : J →* K := e.symm.toMonoidHom.comp lift
  have hf : Function.Injective f := e.symm.injective.comp fun x y he =>
    Subtype.ext (conj_injective_of_nonabelian_simple hnc (congrArg Subtype.val he))
  let _ : Group.IsSolvable J := Group.isSolvable_of_isSolvable_injective hf
  have hJ : PreservedSubgroup B.subtype J := by
    intro b t ht
    obtain ⟨k, hk, ht⟩ := ht
    refine ⟨b * k * b⁻¹, Subgroup.Normal.conj_mem inferInstance k hk b, ?_⟩
    change b.val * k.val * b.val⁻¹ = MulAut.conj (b.val t)
    change k.val = MulAut.conj t at ht
    rw [ht]
    ext y
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
      MulAut.apply_inv_self]
    rfl
  have hJ₀ := eq_bot_of_solvable_of_no_invariant_chain hnc B.subtype hchain hJ
  exact Subgroup.mem_bot.mp (hJ₀ ▸ (show x ∈ J from hx))

end SolvableInvariantSubgroups

section CoatomFactorAction

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

/-- Restriction of the action to the subdirect subgroup in its coordinates
indexed by the classes of the original coordinate partition. -/
noncomputable abbrev actionOnSubdirectFactors [Finite ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut (ι → T)) (S : Subgroup (ι → T))
    (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S) : A →* MulAut (Quotient (coordinateSetoid S) → T) :=
  (MulAut.congr (subdirectCoordinateClassMulEquiv hnc S hs)).toMonoidHom.comp
    (restrictInvariantAction φ S hS)

private theorem isPretransitive_on_subdirect_factors
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (S : Subgroup (ι → T)) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S) :
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) :=
      MulAction.compHom _ (actionOnSubdirectFactors hnc φ S hs hS)
    MulAction.IsPretransitive A (Quotient (coordinateSetoid S)) := by
  intro _ _
  let r := coordinateSetoid S
  let e := subdirectCoordinateClassMulEquiv hnc S hs
  let ψ := actionOnSubdirectFactors hnc φ S hs hS
  constructor
  intro u v
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A (Quotient.out u) (Quotient.out v)
  obtain ⟨α, hα⟩ := hφ a (Quotient.out u)
  have hv (f : Quotient r → T) : ψ a f v = α (f u) := by
    change φ a (e.symm f).val (Quotient.out v) = α (f u)
    rw [← ha, hα]
    change α (e (e.symm f) u) = α (f u)
    rw [e.apply_symm_apply]
  obtain ⟨β, hβ⟩ := coordinateSource_spec hnc (ψ a) v
  have he := coordinate_factor_unique hβ hv
  refine ⟨a, ?_⟩
  change coordinateSource hnc (ψ a)⁻¹ u = v
  rw [← he, ← coordinateSource_mul, mul_inv_cancel, coordinateSource_one]

/-- The automorphism induced on one factor by its coordinate stabilizer. -/
noncomputable def actionOfCoordinateStabilizer
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) : MulAction.stabilizer A i →* MulAut T := by
  let α (a : MulAction.stabilizer A i) := (hφ a.val i).choose
  have hα (a : MulAction.stabilizer A i) (f : ι → T) : φ a.val f i = α a (f i) := by
    have ha : a.val • i = i := a.property
    change φ a.val f i = (hφ a.val i).choose (f i)
    simpa only [ha] using (hφ a.val i).choose_spec f
  refine { toFun := α
           map_one' := MulEquiv.ext fun t => ?_
           map_mul' := fun a b => MulEquiv.ext fun t => ?_ }
  · have ht := (hα 1 (fun _ => t)).symm
    change α 1 t = φ 1 (fun _ => t) i at ht
    rw [map_one] at ht
    exact ht
  · calc
      α (a * b) t = φ (a.val * b.val) (fun _ => t) i := (hα (a * b) (fun _ => t)).symm
      _ = α a (α b t) := by rw [map_mul, MulAut.mul_apply, hα, hα]

private lemma actionOfCoordinateStabilizer_spec
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) (a : MulAction.stabilizer A i) (f : ι → T) :
    φ a.val f i = actionOfCoordinateStabilizer φ hφ i a (f i) := by
  have ha : a.val • i = i := a.property
  change φ a.val f i = (hφ a.val i).choose (f i)
  simpa only [ha] using (hφ a.val i).choose_spec f

private theorem no_invariant_chain_on_subdirect_factor
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : InvariantAbove φ (⊥ : Subgroup (ι → T)) ≃o P4)
    {m : P4} (hm : isFaceCoatom m)
    (hs : ∀ i, Function.Surjective (fun d : InvariantFaces.sub sq m => d.val i)) :
    let S := InvariantFaces.sub sq m
    let ψ := actionOnSubdirectFactors hnc φ S hs (InvariantFaces.inv sq m)
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    ∀ i : Quotient (coordinateSetoid S),
      ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
      PreservesCoordinateSubgroup ψ i U → PreservesCoordinateSubgroup ψ i V → False := by
  intro S ψ _ _ i U V hU₀ hUV hV₁ hU hV
  let e := subdirectCoordinateClassMulEquiv hnc S hs
  have hψ (a : A) (i : Quotient (coordinateSetoid S)) : ∃ α : MulAut T,
      ∀ f, ψ a f (a • i) = α (f i) := automorphismCoordinateAction_spec hnc (ψ a) i
  let _ : MulAction.IsPretransitive A (Quotient (coordinateSetoid S)) :=
    isPretransitive_on_subdirect_factors hnc φ hφ S hs (InvariantFaces.inv sq m)
  let P := productFromCoordinate ψ i U
  let Q := productFromCoordinate ψ i V
  have hP : P.map (Pi.evalMonoidHom (fun _ => T) i) = U := map_eval_productFromCoordinate hψ i hU
  have hQ : Q.map (Pi.evalMonoidHom (fun _ => T) i) = V := map_eval_productFromCoordinate hψ i hV
  have hP₀ : ⊥ < P := bot_lt_iff_ne_bot.mpr fun h => hU₀.ne' (by simpa [h] using hP.symm)
  have hPQ : P < Q := by
    refine lt_of_le_of_ne (fun _ hg => mem_productFromCoordinate.mpr fun a => ?_) ?_
    · exact hUV.le (mem_productFromCoordinate.mp hg a)
    · exact fun h => hUV.ne (hP.symm.trans (h.symm ▸ hQ))
  have hQ₁ : Q < ⊤ := lt_top_iff_ne_top.mpr fun h => hV₁.ne (by
    rw [h, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top_of_surjective] at hQ
    · exact hQ.symm
    · exact fun x => ⟨fun _ => x, rfl⟩)
  have transport (J : Subgroup (Quotient (coordinateSetoid S) → T))
      (hJ : ∀ (a : A) ⦃x⦄, x ∈ J → ψ a x ∈ J) (a : A) ⦃x : S⦄
      (hx : x ∈ e.symm.mapSubgroup J) : restrictInvariantAction φ S (InvariantFaces.inv sq m) a x ∈
        e.symm.mapSubgroup J := by
    change x ∈ J.map e.symm.toMonoidHom at hx
    change _ ∈ J.map e.symm.toMonoidHom
    rw [Subgroup.mem_map_equiv] at hx ⊢
    have h := hJ a hx
    change e (restrictInvariantAction φ S (InvariantFaces.inv sq m) a (e.symm (e x))) ∈ J at h
    rwa [e.symm_apply_apply] at h
  exact no_invariant_chain_in_coatom φ sq hm
    (by simpa only [e.symm.mapSubgroup.map_bot] using e.symm.mapSubgroup.strictMono hP₀)
    (e.symm.mapSubgroup.strictMono hPQ)
    (by simpa only [e.symm.mapSubgroup.map_top] using e.symm.mapSubgroup.strictMono hQ₁)
    (transport P productFromCoordinate_invariant) (transport Q productFromCoordinate_invariant)

/-- For each simple factor of a subdirect coatom, the image of the corresponding
factor stabilizer cannot have prime power order. -/
theorem not_isPGroup_of_subdirect_coatom_factor_stabilizer
    [Finite ι] [Finite T] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (p : ℕ) [Fact p.Prime] (i : Quotient (coordinateSetoid S)) :
    let ψ := actionOnSubdirectFactors hnc φ S hs hS
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    ¬ IsPGroup p (actionOfCoordinateStabilizer ψ
      (fun a j => automorphismCoordinateAction_spec hnc (ψ a) j) i).range := by
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  subst S
  intro ψ _ _ h
  have hψ (a : A) (j : Quotient (coordinateSetoid (InvariantFaces.sub sq m))) :
      ∃ α : MulAut T, ∀ f, ψ a f (a • j) = α (f j) :=
    automorphismCoordinateAction_spec hnc (ψ a) j
  let ψi := actionOfCoordinateStabilizer ψ hψ i
  obtain ⟨U, V, hU₀, hUV, hV₁, hU, hV⟩ := exists_invariant_chain_of_pGroup_action hnc ψi.range.subtype h
  apply no_invariant_chain_on_subdirect_factor hnc φ hφ sq hm hs i U V hU₀ hUV hV₁
  · intro a ha f hf
    rw [actionOfCoordinateStabilizer_spec ψ hψ i ⟨a, ha⟩ f]
    exact hU (ψi.rangeRestrict ⟨a, ha⟩) hf
  · intro a ha f hf
    rw [actionOfCoordinateStabilizer_spec ψ hψ i ⟨a, ha⟩ f]
    exact hV (ψi.rangeRestrict ⟨a, ha⟩) hf

/-- At most four subgroups of a simple factor of a subdirect coatom are
preserved by its factor stabilizer. -/
theorem card_invariant_subgroups_of_coatom_factor_stabilizer_le_four
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (i : Quotient (coordinateSetoid S)) :
    let ψ := actionOnSubdirectFactors hnc φ S hs hS
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    Nat.card {J : Subgroup T // PreservesCoordinateSubgroup ψ i J} ≤ 4 := by
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  intro ψ _ _
  let e := subdirectCoordinateClassMulEquiv hnc S hs
  let f := S.subtype.comp e.symm.toMonoidHom
  have hf : Function.Injective f := S.subtype_injective.comp e.symm.injective
  have hψ (a : A) (j : Quotient (coordinateSetoid S)) : ∃ α : MulAut T,
      ∀ g, ψ a g (a • j) = α (g j) := automorphismCoordinateAction_spec hnc (ψ a) j
  let _ : MulAction.IsPretransitive A (Quotient (coordinateSetoid S)) :=
    isPretransitive_on_subdirect_factors hnc φ hφ S hs hS
  let P (J : Subgroup T) := productFromCoordinate ψ i J
  have hInv (J : Subgroup T) (a : A) ⦃x⦄ (hx : x ∈ (P J).map f) : φ a x ∈ (P J).map f := by
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨ψ a g, productFromCoordinate_invariant a hg, ?_⟩
    change (e.symm (e (restrictInvariantAction φ S hS a (e.symm g)))).val = _
    rw [e.symm_apply_apply]
    rfl
  let w (J : {J : Subgroup T // PreservesCoordinateSubgroup ψ i J}) : ↥(facesBelow m) := by
    let x := sq ⟨(P J.val).map f, bot_le, hInv J.val⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (InvariantFaces.le_iff sq).mp ?_⟩⟩
    have hx : InvariantFaces.sub sq x = (P J.val).map f := congrArg Subtype.val (sq.symm_apply_apply _)
    rw [hx, he]
    rintro g ⟨d, _, rfl⟩
    exact (e.symm d).property
  have hw : Function.Injective w := by
    intro J K h
    have he := sq.injective (congrArg Subtype.val h)
    have hP : P J.val = P K.val := (Subgroup.map_injective hf)
      (congrArg (fun E : InvariantAbove φ ⊥ => E.val) he)
    apply Subtype.ext
    calc
      J.val = (P J.val).map (Pi.evalMonoidHom (fun _ => T) i) :=
        (map_eval_productFromCoordinate hψ i J.property).symm
      _ = (P K.val).map (Pi.evalMonoidHom (fun _ => T) i) := congrArg _ hP
      _ = K.val := map_eval_productFromCoordinate hψ i K.property
  simpa only [Nat.card_eq_fintype_card (α := ↥(facesBelow m)), Fintype.card_coe,
    card_facesBelow_of_coatom m hm] using Nat.card_le_card_of_injective w hw

private theorem preservesCoordinateSubgroup_iff_preserved_range
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (i : ι) (U : Subgroup T) : PreservesCoordinateSubgroup φ i U ↔
      PreservedSubgroup (actionOfCoordinateStabilizer φ hφ i).range.subtype U := by
  constructor
  · intro h ⟨b, hb⟩ t ht
    obtain ⟨a, rfl⟩ := hb
    have he := h a.val a.property (fun _ => t) ht
    rwa [actionOfCoordinateStabilizer_spec φ hφ i a (fun _ => t)] at he
  · intro h a ha f hf
    rw [actionOfCoordinateStabilizer_spec φ hφ i ⟨a, ha⟩ f]
    exact h ((actionOfCoordinateStabilizer φ hφ i).rangeRestrict ⟨a, ha⟩) hf

private theorem no_invariant_chain_in_local_image
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : InvariantAbove φ (⊥ : Subgroup (ι → T)) ≃o P4)
    {m : P4} (hm : isFaceCoatom m)
    (hs : ∀ i, Function.Surjective (fun d : InvariantFaces.sub sq m => d.val i)) :
    let S := InvariantFaces.sub sq m
    let ψ := actionOnSubdirectFactors hnc φ S hs (InvariantFaces.inv sq m)
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    ∀ i : Quotient (coordinateSetoid S),
      let B := (actionOfCoordinateStabilizer ψ
        (fun a j => automorphismCoordinateAction_spec hnc (ψ a) j) i).range
      ∀ U V : Subgroup T, ⊥ < U → U < V → V < ⊤ →
        PreservedSubgroup B.subtype U → PreservedSubgroup B.subtype V → False := by
  intro S ψ _ _ i B U V hU hUV hV hUi hVi
  have hψ (a : A) (j : Quotient (coordinateSetoid S)) : ∃ α : MulAut T,
      ∀ f, ψ a f (a • j) = α (f j) := automorphismCoordinateAction_spec hnc (ψ a) j
  exact no_invariant_chain_on_subdirect_factor hnc φ hφ sq hm hs i U V hU hUV hV
    ((preservesCoordinateSubgroup_iff_preserved_range ψ hψ i U).mpr hUi)
    ((preservesCoordinateSubgroup_iff_preserved_range ψ hψ i V).mpr hVi)

/-- A solvable normal subgroup of the local automorphism image of a subdirect
coatom acts faithfully modulo the inner automorphisms of the simple factor. -/
theorem eq_one_of_inner_in_solvable_normal_coatom_factor_action
    [Finite ι] [Finite T] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (i : Quotient (coordinateSetoid S)) :
    let ψ := actionOnSubdirectFactors hnc φ S hs hS
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    let B := (actionOfCoordinateStabilizer ψ
      (fun a j => automorphismCoordinateAction_spec hnc (ψ a) j) i).range
    ∀ (K : Subgroup B) [K.Normal] [Group.IsSolvable K],
      ∀ (x : T), MulAut.conj x ∈ K.map B.subtype → x = 1 := by
  obtain ⟨m, hm, hSm⟩ := InvariantFaces.le_coatom sq S bot_le hS hSproper
  have he : InvariantFaces.sub sq m = S := (hmax _ hSm (InvariantFaces.inv sq m)).resolve_right
    (InvariantFaces.sub_coatom_ne_top sq hm)
  subst S
  intro ψ _ _ B K _ _ x hx
  exact eq_one_of_inner_in_normal_solvable_subgroup hnc B
    (no_invariant_chain_in_local_image hnc φ hφ sq hm hs i) K hx

end CoatomFactorAction

section FactorStabilizerCard

variable {ι T : Type*} [Finite ι] [Group T] [IsSimpleGroup T]

private theorem card_perm_stabilizer (i : ι) :
    Nat.card (MulAction.stabilizer (Equiv.Perm ι) i) = (Nat.card ι - 1).factorial := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  let _ : MulAction.IsPretransitive (Equiv.Perm ι) ι :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  have h := (MulAction.stabilizer (Equiv.Perm ι) i).index_mul_card
  have hpos : 0 < Nat.card ι := Nat.card_pos
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_perm, ← Nat.mul_factorial_pred hpos.ne'] at h
  exact Nat.eq_of_mul_eq_mul_left hpos h

private theorem card_factor_stabilizer_of_inner_free_subgroup
    [Finite T] (hnc : ¬ IsMulCommutative T) (B : Subgroup (MulAut (ι → T)))
    (hB : ∀ b : B, ∀ x : ι → T, b.val = MulAut.conj x → b = 1) (i : ι) :
    let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
    Nat.card (MulAction.stabilizer B i) ∣ Nat.card (OuterAutomorphisms T) ^ Nat.card ι *
      (Nat.card ι - 1).factorial := by
  classical
  intro _
  let _ : Finite (MulAut (ι → T)) := Finite.of_injective
    (fun a : MulAut (ι → T) => (a : (ι → T) → ι → T)) DFunLike.coe_injective
  let L := MulAction.stabilizer B i
  let ρ := (MulAction.toPermHom B ι).comp L.subtype
  let K := ρ.ker
  have hfix (b : K) (j : ι) : b.val.val • j = j := by
    have h : ρ b.val = 1 := b.property
    exact congrArg (fun e : Equiv.Perm ι => e j) h
  let lift (j : ι) : K →* MulAction.stabilizer B j :=
    { toFun := fun b => ⟨b.val.val, hfix b j⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ψ (j : ι) := actionOfCoordinateStabilizer B.subtype
    (fun b j => automorphismCoordinateAction_spec hnc b.val j) j
  let q := QuotientGroup.mk' (MulAut.conj (G := T)).range
  let f : K →* (ι → OuterAutomorphisms T) := MonoidHom.pi fun j => q.comp ((ψ j).comp (lift j))
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    refine eq_bot_iff.mpr fun b hb => ?_
    have hπ : f b = 1 := hb
    have hin (j : ι) : ψ j (lift j b) ∈ (MulAut.conj (G := T)).range :=
      (QuotientGroup.eq_one_iff _).mp (congrFun hπ j)
    choose x hx using hin
    have he : b.val.val.val = MulAut.conj x := by
      apply MulEquiv.ext
      intro g
      funext j
      have h := actionOfCoordinateStabilizer_spec B.subtype
        (fun b j => automorphismCoordinateAction_spec hnc b.val j) j (lift j b) g
      change b.val.val.val g j = ψ j (lift j b) (g j) at h
      rw [← hx j] at h
      exact h
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subtype.ext (hB b.val.val x he)))
  have hdK := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_fun] at hdK
  have hle : ρ.range ≤ MulAction.stabilizer (Equiv.Perm ι) i := by
    rintro g ⟨b, rfl⟩
    exact b.property
  have hdρ := Subgroup.card_dvd_of_le hle
  rw [card_perm_stabilizer i] at hdρ
  have he := K.card_mul_index
  change Nat.card K * ρ.ker.index = Nat.card L at he
  rw [Subgroup.index_ker] at he
  exact he ▸ Nat.mul_dvd_mul hdK hdρ

/-- If the action image contains no nonidentity inner automorphism, the order
of its induced coordinate-stabilizer image divides the outer and permutation bound. -/
theorem card_coordinate_stabilizer_action_dvd
    {A : Type*} [Group A] [Finite T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T)) (i : ι)
    (hInner : ∀ (a : A) (x : ι → T), φ a = MulAut.conj x → φ a = 1) :
    let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
    let _ : MulAction A ι := MulAction.compHom ι φ
    Nat.card (actionOfCoordinateStabilizer φ (fun a j => automorphismCoordinateAction_spec hnc (φ a) j) i).range ∣
      Nat.card (OuterAutomorphisms T) ^ Nat.card ι * (Nat.card ι - 1).factorial := by
  intro _ _
  let B := φ.range
  let q : MulAction.stabilizer A i →* MulAction.stabilizer B i :=
    { toFun := fun a => ⟨φ.rangeRestrict a.val, a.property⟩
      map_one' := Subtype.ext (map_one φ.rangeRestrict)
      map_mul' := fun a b => Subtype.ext (map_mul φ.rangeRestrict a.val b.val) }
  let u := actionOfCoordinateStabilizer φ (fun a j => automorphismCoordinateAction_spec hnc (φ a) j) i
  let v := actionOfCoordinateStabilizer B.subtype
    (fun b j => automorphismCoordinateAction_spec hnc b.val j) i
  have huv : u = v.comp q := by
    apply MonoidHom.ext
    intro a
    apply MulEquiv.ext
    intro t
    have h₁ := actionOfCoordinateStabilizer_spec φ
      (fun a j => automorphismCoordinateAction_spec hnc (φ a) j) i a (fun _ => t)
    have h₂ := actionOfCoordinateStabilizer_spec B.subtype
      (fun b j => automorphismCoordinateAction_spec hnc b.val j) i (q a) (fun _ => t)
    exact h₁.symm.trans h₂
  have hr : u.range ≤ v.range := by
    rintro g ⟨a, rfl⟩
    exact ⟨q a, (DFunLike.congr_fun huv a).symm⟩
  refine (Subgroup.card_dvd_of_le hr).trans ((Subgroup.card_range_dvd v).trans ?_)
  apply card_factor_stabilizer_of_inner_free_subgroup hnc B _ i
  rintro ⟨b, a, rfl⟩ x hx
  exact Subtype.ext (hInner a x hx)

end FactorStabilizerCard

section CoatomFactorOrder

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

private theorem subdirectFactorAction_eq_one_of_inner
    [Finite ι] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : InvariantAbove φ (⊥ : Subgroup (ι → T)) ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (a : A) (x : Quotient (coordinateSetoid S) → T)
    (hx : actionOnSubdirectFactors hnc φ S hs hS a = MulAut.conj x) :
    actionOnSubdirectFactors hnc φ S hs hS a = 1 := by
  let e := subdirectCoordinateClassMulEquiv hnc S hs
  let s := e.symm x
  have h := eq_one_of_inner_on_subdirect_square_coatom hnc φ hφ sq hS hSproper hs hmax a s
  have hs₁ : s = 1 := h (fun t => by
    have he := congrArg (fun γ : MulAut (Quotient (coordinateSetoid S) → T) => γ (e t)) hx
    change e (restrictInvariantAction φ S hS a (e.symm (e t))) = x * e t * x⁻¹ at he
    have he' : e (restrictInvariantAction φ S hS a t) = e (s * t * s⁻¹) := by
      simpa only [e.symm_apply_apply, s, map_mul, map_inv, e.apply_symm_apply] using he
    exact congrArg Subtype.val (e.injective he'))
  have hx₁ : x = 1 := (e.apply_symm_apply x).symm.trans (congrArg e hs₁ |>.trans e.map_one)
  rw [hx, hx₁, map_one]

/-- With `k` factors in a subdirect coatom, each factor-stabilizer image has
order dividing `|Out(T)|^k * (k-1)!`. -/
theorem card_subdirect_coatom_factor_stabilizer_dvd
    [Finite ι] [Finite T] [MulAction.IsPretransitive A ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (i : Quotient (coordinateSetoid S)) :
    let ψ := actionOnSubdirectFactors hnc φ S hs hS
    let _ : MulAction (MulAut (Quotient (coordinateSetoid S) → T)) (Quotient (coordinateSetoid S)) :=
      automorphismCoordinateAction hnc
    let _ : MulAction A (Quotient (coordinateSetoid S)) := MulAction.compHom _ ψ
    Nat.card (actionOfCoordinateStabilizer ψ
      (fun a j => automorphismCoordinateAction_spec hnc (ψ a) j) i).range ∣
      Nat.card (OuterAutomorphisms T) ^ Nat.card (Quotient (coordinateSetoid S)) *
        (Nat.card (Quotient (coordinateSetoid S)) - 1).factorial :=
  card_coordinate_stabilizer_action_dvd hnc _ i
    (subdirectFactorAction_eq_one_of_inner hnc φ hφ sq hS hSproper hs hmax)

/-- A subdirect coatom is impossible when the order bound for its factor
stabilizer images is a power of a single prime. -/
theorem no_subdirect_coatom_with_prime_power_stabilizer_bound
    [Finite ι] [Nonempty ι] [Finite T] [MulAction.IsPretransitive A ι] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {S : Subgroup (ι → T)} (hS : ∀ (a : A) ⦃f⦄, f ∈ S → φ a f ∈ S)
    (hSproper : S ≠ ⊤) (hs : ∀ i, Function.Surjective (fun d : S => d.val i))
    (hmax : ∀ J : Subgroup (ι → T), S ≤ J →
      (∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) → J = S ∨ J = ⊤)
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp : Nat.card (OuterAutomorphisms T) ^ Nat.card (Quotient (coordinateSetoid S)) *
      (Nat.card (Quotient (coordinateSetoid S)) - 1).factorial = p ^ n) : False := by
  let i := Quotient.mk (coordinateSetoid S) (Classical.choice (inferInstance : Nonempty ι))
  have hd := card_subdirect_coatom_factor_stabilizer_dvd hnc φ hφ sq hS hSproper hs hmax i
  rw [hp] at hd
  exact not_isPGroup_of_subdirect_coatom_factor_stabilizer hnc φ hφ sq hS hSproper hs hmax p i
    (IsPGroup.of_card_dvd_pow hd)

end CoatomFactorOrder

section InvariantInvolution

variable {A ι T : Type*} [Group A] [Group T] [MulAction A ι]

private theorem no_invariant_square_of_commuting_involution
    [Finite ι] [Nonempty ι] [Finite T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (σ : MulAut (ι → T)) (hσ₂ : Function.Involutive σ)
    (hσcomm : ∀ a f, σ (φ a f) = φ a (σ f))
    (τ : ι → ι) (hτ₂ : Function.Involutive τ) (hτ : ∀ i, τ i ≠ i)
    (hσ : ∀ i, ∃ α : MulAut T, ∀ f, σ f (τ i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {m : P4} (hm : isFaceCoatom m)
    (hS : ∀ f, f ∈ (sq.symm m).val ↔ σ f = f) : False := by
  classical
  let C := {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J}
  let F (p : P4) : Subgroup (ι → T) := (sq.symm p).val
  have hle {p q : P4} : F p ≤ F q ↔ p ≤ q := sq.symm.le_iff_le
  have hFi : Function.Injective F := fun _ _ h => sq.symm.injective (Subtype.ext h)
  have hInv (p : P4) (a : A) ⦃f⦄ (hf : f ∈ F p) : φ a f ∈ F p :=
    (sq.symm p).property.2 a hf
  have byFace (J : Subgroup (ι → T))
      (hJ : ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J) : ∃ p, F p = J :=
    ⟨sq ⟨J, bot_le, hJ⟩, congrArg Subtype.val (sq.symm_apply_apply ⟨J, bot_le, hJ⟩)⟩
  have hBottom : F emptyFace = ⊥ := by
    obtain ⟨p, hp⟩ := byFace ⊥ (fun a f hf => by simpa only [Subgroup.mem_bot.mp hf, map_one] using hf)
    exact bot_unique ((hle.mpr (show emptyFace ≤ p from Finset.empty_subset _)).trans hp.le)
  have hTop : F fullFace = ⊤ := by
    obtain ⟨p, hp⟩ := byFace ⊤ (fun _ _ _ => Subgroup.mem_top _)
    exact top_unique (hp ▸ hle.mpr (show p ≤ fullFace from Finset.subset_univ _))
  have hσsymm (f : ι → T) : σ.symm f = σ f := σ.injective ((σ.apply_symm_apply f).trans (hσ₂ f).symm)
  have hσmem {J : Subgroup (ι → T)} {f : ι → T} :
      f ∈ σ.mapSubgroup J ↔ σ f ∈ J := by
    change f ∈ J.map σ.toMonoidHom ↔ σ f ∈ J
    rw [Subgroup.mem_map_equiv, hσsymm]
  let wInv (J : C) : C := ⟨σ.mapSubgroup J.val, bot_le, fun a f hf => by
    apply hσmem.mpr
    rw [hσcomm]
    exact J.property.2 a (hσmem.mp hf)⟩
  have hwinv (J : C) : wInv (wInv J) = J := by
    apply Subtype.ext
    ext f
    change f ∈ σ.mapSubgroup (σ.mapSubgroup J.val) ↔ f ∈ J.val
    simp only [hσmem]
    rw [show σ (σ f) = f from hσ₂ f]
  let wI : C ≃o C :=
    { toFun := wInv, invFun := wInv, left_inv := hwinv, right_inv := hwinv
      map_rel_iff' := σ.mapSubgroup.le_iff_le }
  let w : P4 ≃o P4 := sq.symm.trans (wI.trans sq)
  have hw (p : P4) : F (w p) = σ.mapSubgroup (F p) :=
    congrArg Subtype.val (sq.symm_apply_apply (wInv (sq.symm p)))
  have hwm : w m = m := by
    apply hFi
    rw [hw]
    ext f
    rw [hσmem, hS, hS, hσ₂, eq_comm]
  obtain ⟨r, hr, hop, hwr⟩ := face_orderIso_fixes_opposite w hm hwm
  have hRswap : σ.mapSubgroup (F r) = F r := (hw r).symm.trans (congrArg F hwr)
  have hRs {f} (hf : f ∈ F r) : σ f ∈ F r :=
    hσmem.mp (hRswap.symm ▸ hf : f ∈ σ.mapSubgroup (F r))
  have hRbot : F r ≠ ⊥ := fun h => face_coatom_ne_empty r hr (hFi (h.trans hBottom.symm))
  have hMeet : F m ⊓ F r = ⊥ := by
    obtain ⟨p, hp⟩ := byFace (F m ⊓ F r) (fun a f hf => ⟨hInv m a hf.1, hInv r a hf.2⟩)
    have hpm : p ≤ m := hle.mp (hp.symm ▸ inf_le_left)
    have hpr : p ≤ r := hle.mp (hp.symm ▸ inf_le_right)
    exact bot_unique (hp ▸ hBottom ▸ hle.mpr (hop p hpm hpr))
  have hTrivial {f : ι → T} (hfS : σ f = f) (hfR : f ∈ F r) : f = 1 := by
    have hf : f ∈ F m ⊓ F r := ⟨(hS f).mpr hfS, hfR⟩
    rwa [hMeet, Subgroup.mem_bot] at hf
  by_cases hSub : ∀ i : ι, Function.Surjective (coordEval (F r) i)
  · let γ : F r →* F r :=
      { toFun := fun x => ⟨σ x.val, hRs x.property⟩
        map_one' := Subtype.ext (map_one σ)
        map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val) }
    have hγ₂ : Function.Involutive γ := fun x => Subtype.ext (hσ₂ x.val)
    have hγfix : MonoidHom.FixedPointFree γ := fun x hx =>
      Subtype.ext (hTrivial (congrArg Subtype.val hx) x.property)
    let i := Classical.choice (inferInstance : Nonempty ι)
    apply hnc
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨a, ha⟩ := hSub i x
    obtain ⟨b, hb⟩ := hSub i y
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    exact congrArg (coordEval (F r) i) (hγfix.commute_all_of_involutive hγ₂ a b).eq
  · have hRprod : coordinateProduct (F r) = F r := by
      obtain ⟨p, hp⟩ := byFace _ (invariant_coordinateProduct hφ (hInv r))
      rcases hr.2 p (hle.mp (hp.symm ▸ le_coordinateProduct (F r))) with he | he
      · exact hp.symm.trans (congrArg F he)
      · exact (hSub ((coordinateProduct_eq_top_iff _).mp (hp.symm.trans (he ▸ hTop)))).elim
    obtain ⟨d, hd⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hRbot
    obtain ⟨i, hi⟩ : ∃ i, d.val i ≠ 1 := by
      by_contra! h
      exact hd (Subtype.ext (funext h))
    let x : ι → T := Pi.mulSingle i (d.val i)
    have hx : x ∈ F r := by
      rw [← hRprod]
      refine mem_coordinateProduct.mpr fun j => ?_
      by_cases hji : j = i
      · subst j
        exact ⟨d, (Pi.mulSingle_eq_same (M := fun _ : ι => T) i _).symm⟩
      · exact ⟨1, (Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hji _).symm⟩
    have hσx {j : ι} (hj : j ≠ τ i) : σ x j = 1 := by
      obtain ⟨k, rfl⟩ := hτ₂.surjective j
      obtain ⟨α, hα⟩ := hσ k
      have hk : k ≠ i := fun h => hj (congrArg τ h)
      rw [hα, show x k = 1 from Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hk _, map_one]
    have hcomm : Commute x (σ x) := by
      show x * σ x = σ x * x
      funext j
      change x j * σ x j = σ x j * x j
      by_cases hj : j = i
      · subst j
        rw [hσx (hτ i).symm, mul_one, one_mul]
      · rw [show x j = 1 from Pi.mulSingle_eq_of_ne (M := fun _ : ι => T) hj _, mul_one, one_mul]
    have hfix : σ (x * σ x) = x * σ x := by rw [map_mul, hσ₂, hcomm.eq]
    have he := congrFun (hTrivial hfix ((F r).mul_mem hx (hRs hx))) i
    change x i * σ x i = 1 at he
    rw [hσx (hτ i).symm, mul_one, show x i = d.val i from Pi.mulSingle_eq_same (M := fun _ : ι => T) i _] at he
    exact hi he

/-- A subdirect coatom of a square above the trivial subgroup cannot have a
coordinate partition consisting of pairs. -/
private theorem no_invariant_square_with_two_element_coordinate_classes
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (φ : A →* MulAut (ι → T))
    (hφ : ∀ (a : A) (i : ι), ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i))
    (sq : {J : Subgroup (ι → T) // ⊥ ≤ J ∧ ∀ (a : A) ⦃f⦄, f ∈ J → φ a f ∈ J} ≃o P4)
    {m : P4} (hm : isFaceCoatom m)
    (hs : ∀ i, Function.Surjective (fun d : (sq.symm m).val => d.val i))
    (hpair : ∀ i, ∃! j, j ≠ i ∧ coordinateSetoid (sq.symm m).val i j) : False := by
  classical
  let S := (sq.symm m).val
  have hSinv (a : A) ⦃f⦄ (hf : f ∈ S) : φ a f ∈ S := (sq.symm m).property.2 a hf
  let τ (i : ι) := (hpair i).choose
  have hτ (i : ι) : τ i ≠ i ∧ coordinateSetoid S i (τ i) := (hpair i).choose_spec.1
  have hunique (i j : ι) (hj : j ≠ i ∧ coordinateSetoid S i j) : j = τ i :=
    (hpair i).choose_spec.2 j hj
  have hτ₂ : Function.Involutive τ := fun i =>
    (hunique (τ i) i ⟨(hτ i).1.symm, (coordinateSetoid S).iseqv.symm (hτ i).2⟩).symm
  have hτsmul (a : A) (i : ι) : τ (a • i) = a • τ i :=
    (hunique (a • i) (a • τ i) ⟨fun he => (hτ i).1 (MulAction.injective a he),
      invariant_coordinateSetoid φ hφ S hSinv a (hτ i).2⟩).symm
  have hex (i : ι) := exists_mulAut_of_coordinateSetoid (hτ i).2 (hs i) (hs (τ i))
  let α (i : ι) := (hex i).choose
  have hα (i : ι) (d : S) : α i (d.val i) = d.val (τ i) := (hex i).choose_spec d
  have hα₂ (i : ι) (x : T) : α (τ i) (α i x) = x := by
    obtain ⟨d, hd⟩ := hs i x
    rw [← hd, hα i d, hα (τ i) d, hτ₂]
  let ρ (f : ι → T) (i : ι) := α (τ i) (f (τ i))
  have hρ : Function.Involutive ρ := by
    intro f
    funext i
    change α (τ i) (α (τ (τ i)) (f (τ (τ i)))) = f i
    rw [hτ₂, hα₂]
  let σ : MulAut (ι → T) :=
    { toFun := ρ, invFun := ρ, left_inv := hρ, right_inv := hρ
      map_mul' := fun f g => funext fun i => map_mul (α (τ i)) (f (τ i)) (g (τ i)) }
  have hσ (f : ι → T) (i : ι) : σ f (τ i) = α i (f i) := by
    change α (τ (τ i)) (f (τ (τ i))) = α i (f i)
    rw [hτ₂]
  have hfixed (f : ι → T) : f ∈ S ↔ σ f = f := by
    constructor
    · intro hf
      funext i
      change α (τ i) (f (τ i)) = f i
      have h := hα (τ i) ⟨f, hf⟩
      simpa only [hτ₂ i] using h
    · intro hf
      apply mem_of_coord_witnesses hnc hs f
      intro i j hij
      obtain ⟨d, hd⟩ := hs i (f i)
      by_cases hji : j = i
      · subst j
        exact ⟨d, hd, hd⟩
      · have he : j = τ i := hunique i j ⟨hji, hij⟩
        subst j
        have h := congrFun hf (τ i)
        rw [hσ] at h
        exact ⟨d, hd, (hα i d).symm.trans ((congrArg (α i) hd).trans h)⟩
  have hcomm (a : A) (f : ι → T) : σ (φ a f) = φ a (σ f) := by
    funext k
    obtain ⟨i, hi⟩ := (MulAction.surjective a).comp hτ₂.surjective k
    change a • τ i = k at hi
    rw [← hi]
    obtain ⟨b, hb⟩ := hφ a i
    obtain ⟨c, hc⟩ := hφ a (τ i)
    have htrans (x : T) : α (a • i) (b x) = c (α i x) := by
      obtain ⟨d, hd⟩ := hs i x
      change d.val i = x at hd
      have h := hα (a • i) ⟨φ a d.val, hSinv a d.property⟩
      change α (a • i) (φ a d.val (a • i)) = φ a d.val (τ (a • i)) at h
      rwa [hτsmul, hb, hc, ← hα i d, hd] at h
    calc
      σ (φ a f) (a • τ i) = σ (φ a f) (τ (a • i)) := by rw [hτsmul]
      _ = φ a (σ f) (a • τ i) := by rw [hσ, hb, hc, hσ, htrans]
  exact no_invariant_square_of_commuting_involution hnc φ hφ σ hρ hcomm τ hτ₂
    (fun i => (hτ i).1) (fun i => ⟨α i, fun f => hσ f i⟩) sq hm hfixed

end InvariantInvolution

section TwoFactors

variable {T : Type*} [Group T] [IsSimpleGroup T]

private theorem coordinates_related_of_proper_subdirect_on_two
    (hnc : ¬ IsMulCommutative T) {E : Subgroup (Fin 2 → T)} (hE : E ≠ ⊤)
    (hs : ∀ i, Function.Surjective (coordEval E i)) : ∀ i j, coordinateSetoid E i j := by
  have hrel : coordinateSetoid E 0 1 := by
    obtain ⟨i, j, hne, hij⟩ := exists_distinct_related_coordinates hnc hE hs
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hij
    · exact (coordinateSetoid E).iseqv.symm hij
    · exact (hne rfl).elim
  intro i j
  fin_cases i <;> fin_cases j
  · exact (coordinateSetoid E).iseqv.refl _
  · exact hrel
  · exact (coordinateSetoid E).iseqv.symm hrel
  · exact (coordinateSetoid E).iseqv.refl _

private theorem fin_two_coordinate_classes_of_proper_subdirect
    (hnc : ¬ IsMulCommutative T) {E : Subgroup (Fin 2 → T)} (hE : E ≠ ⊤)
    (hs : ∀ i, Function.Surjective (coordEval E i)) :
    ∀ i, ∃! j, j ≠ i ∧ coordinateSetoid E i j := by
  have hrel := coordinates_related_of_proper_subdirect_on_two hnc hE hs
  intro i
  fin_cases i
  · refine ⟨1, ⟨by decide, hrel _ _⟩, ?_⟩
    intro j hj
    fin_cases j
    · exact (hj.1 rfl).elim
    · rfl
  · refine ⟨0, ⟨by decide, hrel _ _⟩, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exact (hj.1 rfl).elim

end TwoFactors

section SquareCoatoms

variable {ι T : Type*} [Group T]

private theorem exists_overgroup_of_invariant_coordinate_subgroup (N : Subgroup G) [N.Normal]
    (e : N ≃* (ι → T)) (E : Subgroup (ι → T))
    (hD : e.mapSubgroup (H.subgroupOf N) ≤ E)
    (hE : ∀ (a : H) ⦃f⦄, f ∈ E → conjugationOnPower N e a.val f ∈ E) :
    ∃ M : Subgroup G, H ≤ M ∧ e.mapSubgroup (M.subgroupOf N) = E := by
  let f := N.subtype.comp e.symm.toMonoidHom
  let P := E.map f
  have hi : Function.Injective f := N.subtype_injective.comp e.symm.injective
  have hPN : P ≤ N := fun _ ⟨x, _, he⟩ => he ▸ (e.symm x).property
  have hHP : H ⊓ N ≤ P := by
    rintro g ⟨hgH, hgN⟩
    let x : N := ⟨g, hgN⟩
    exact ⟨e x, hD ((Subgroup.mem_map_iff_mem e.injective).mpr hgH),
      congrArg N.subtype (e.symm_apply_apply x)⟩
  have hn : H ≤ Subgroup.normalizer (P : Set G) := by
    apply Subgroup.le_normalizer_iff.mpr
    rintro g hg _ ⟨x, hx, rfl⟩
    refine ⟨conjugationOnPower N e g x, hE ⟨g, hg⟩ hx, ?_⟩
    change (e.symm (e (MulAut.conjNormal g (e.symm x)))).val = _
    rw [e.symm_apply_apply]
    rfl
  have he := sup_inf_eq_of_le_normalizer N P hPN hHP hn
  refine ⟨H ⊔ P, le_sup_left, ?_⟩
  ext x
  change x ∈ ((H ⊔ P).subgroupOf N).map e.toMonoidHom ↔ x ∈ E
  rw [Subgroup.mem_map_equiv]
  change f x ∈ H ⊔ P ↔ x ∈ E
  have hx : f x ∈ N := (e.symm x).property
  refine (show f x ∈ H ⊔ P ↔ f x ∈ (H ⊔ P) ⊓ N from ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩).trans ?_
  rw [he]
  exact Subgroup.mem_map_iff_mem hi

private theorem maximal_invariant_of_socle_coatom (N : Subgroup G) [N.Normal]
    (hHN : H ⊔ N = ⊤) (e : N ≃* (ι → T)) {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S) :
    let E := e.mapSubgroup (S.subgroupOf N)
    E ≠ ⊤ ∧ ∀ J : Subgroup (ι → T), E ≤ J →
      (∀ (a : H) ⦃f⦄, f ∈ J → conjugationOnPower N e a.val f ∈ J) → J = E ∨ J = ⊤ := by
  intro E
  refine ⟨?_, fun J hEJ hJ => ?_⟩
  · intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    exact hS.1 (top_unique (hHN ▸ sup_le hHS (Subgroup.subgroupOf_eq_top.mp ht)))
  obtain ⟨M, hHM, hM⟩ := exists_overgroup_of_invariant_coordinate_subgroup N e J
    ((e.mapSubgroup.monotone (Subgroup.subgroupOf_mono N hHS)).trans hEJ) hJ
  have hSM' : S.subgroupOf N ≤ M.subgroupOf N := e.mapSubgroup.le_iff_le.mp (hM.symm ▸ hEJ)
  have hSM : S ≤ M := by
    have he := inf_sup_dedekind N H S Subgroup.le_normalizer_of_normal hHS
    rw [hHN, top_inf_eq, inf_comm N S] at he
    refine he.le.trans (sup_le hHM fun x hx => ?_)
    exact hSM' (show (⟨x, hx.2⟩ : N) ∈ S.subgroupOf N from hx.1)
  by_cases hMt : M = ⊤
  · right
    rw [← hM, hMt, Subgroup.top_subgroupOf, OrderIso.map_top]
  left
  have he : M = S := le_antisymm ((isCoatom_iff_ge_of_le.mp hS).2 _ hMt hSM) hSM
  exact hM.symm.trans (congrArg (fun J : Subgroup G => e.mapSubgroup (J.subgroupOf N)) he)

private theorem socle_invariant_square_of_complement
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥) (e : N ≃* (ι → T)) :
    Nonempty (InvariantAbove ((conjugationOnPower N e).comp H.subtype) ⊥ ≃o P4) := by
  obtain ⟨v⟩ := invariantNormalPowerOrderIso N hHN e
  have hD : e.mapSubgroup (H.subgroupOf N) = ⊥ := by
    rw [Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr hbot), OrderIso.map_bot]
  have sq' := v.symm.trans sq
  rw [hD] at sq'
  exact ⟨sq'⟩

/-- In the square interval it suffices to check the four coatoms to force all
overgroups to cut out products in a normal power. -/
theorem square_product_overgroups_of_no_subdirect_coatoms
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4) (N : Subgroup G) [N.Normal]
    (hHN : H ⊔ N = ⊤) (e : N ≃* (ι → T)) [MulAction H ι]
    (hφ : ∀ (a : H) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i))
    (hC : ∀ M : Subgroup G, H ≤ M → IsCoatom M →
      ¬ (∀ i : ι, Function.Surjective (fun d : e.mapSubgroup (M.subgroupOf N) => d.val i)))
    (E : Subgroup (ι → T)) (hD : e.mapSubgroup (H.subgroupOf N) ≤ E)
    (hE : ∀ (a : H) ⦃f⦄, f ∈ E → conjugationOnPower N e a.val f ∈ E) :
    coordinateProduct E = E := by
  obtain ⟨M, hHM, hM⟩ := exists_overgroup_of_invariant_coordinate_subgroup N e E hD hE
  by_cases hm : M = ⊤
  · have ht : E = ⊤ := by
      rw [← hM, hm, Subgroup.top_subgroupOf, OrderIso.map_top]
    rw [ht]
    exact top_unique (le_coordinateProduct _)
  obtain ⟨B, C, hHB, hHC, hB, hC', he⟩ := square_eq_inf_coatoms sq hHM hm
  have hb := (coatom_is_subdirect_or_coordinateProduct N hHN e hφ hHB hB).resolve_left (hC B hHB hB)
  have hc := (coatom_is_subdirect_or_coordinateProduct N hHN e hφ hHC hC').resolve_left (hC C hHC hC')
  let b := e.mapSubgroup (B.subgroupOf N)
  let c := e.mapSubgroup (C.subgroupOf N)
  have hbc : E = b ⊓ c := by
    rw [← hM, he]
    change e.mapSubgroup ((B ⊓ C).comap N.subtype) =
      e.mapSubgroup (B.comap N.subtype) ⊓ e.mapSubgroup (C.comap N.subtype)
    rw [Subgroup.comap_inf, OrderIso.map_inf]
  rw [hbc]
  exact coordinateProduct_inf_of_fixed hb.symm hc.symm

/-- Two product overgroups meeting at the base, together with a proper subdirect
overgroup, force the base to intersect the normal power trivially. -/
theorem eq_bot_of_product_intersection_and_subdirect_overgroup
    [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (e : N ≃* (ι → T))
    [MulAction H ι] [MulAction.IsPretransitive H ι]
    (hφ : ∀ (a : H) (i : ι), ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i))
    {B C S : Subgroup G} (hBC : B ⊓ C = H) (hHS : H ≤ S) (hS : S ≠ ⊤)
    (hB : coordinateProduct (e.mapSubgroup (B.subgroupOf N)) = e.mapSubgroup (B.subgroupOf N))
    (hC : coordinateProduct (e.mapSubgroup (C.subgroupOf N)) = e.mapSubgroup (C.subgroupOf N))
    (hs : ∀ i : ι, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i)) :
    H ⊓ N = ⊥ := by
  let D := e.mapSubgroup (H.subgroupOf N)
  let E := e.mapSubgroup (S.subgroupOf N)
  have hD : coordinateProduct D = D := by
    have he : D = e.mapSubgroup (B.subgroupOf N) ⊓ e.mapSubgroup (C.subgroupOf N) := by
      change e.mapSubgroup (H.comap N.subtype) = _
      rw [← hBC, Subgroup.comap_inf, OrderIso.map_inf, Subgroup.comap_subtype, Subgroup.comap_subtype]
    rw [he]
    exact coordinateProduct_inf_of_fixed hB hC
  have hDE : coordinateProduct D ≤ E := by
    rw [hD]
    exact e.mapSubgroup.monotone (Subgroup.subgroupOf_mono N hHS)
  have hne : E ≠ ⊤ := by
    intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    have hNS : N ≤ S := fun x hx =>
      (show (⟨x, hx⟩ : N) ∈ S.subgroupOf N from ht.symm ▸ Subgroup.mem_top _)
    exact hS (top_unique (hHN ▸ sup_le hHS hNS))
  have hEi (a : H) ⦃f⦄ (hf : f ∈ E) : conjugationOnPower N e a.val f ∈ E :=
    invariant_subgroupOf_normalPower (H := S) N e ⟨a.val, hHS a.property⟩ hf
  have hbot := eq_bot_of_coordinateProduct_le_proper_subdirect hnc
    (φ := (conjugationOnPower N e).comp H.subtype) hφ hDE hne hs hEi
  have hbot' : H.subgroupOf N = ⊥ :=
    e.mapSubgroup.injective (hbot.trans (e.mapSubgroup.map_bot).symm)
  refine eq_bot_iff.mpr fun x hx => ?_
  have hm : (⟨x, hx.2⟩ : N) ∈ H.subgroupOf N := hx.1
  rw [hbot', Subgroup.mem_bot] at hm
  exact Subgroup.mem_bot.mpr (congrArg N.subtype hm)

/-- A proper subdirect overgroup forces the base to meet the socle trivially
when the base has a proper projection to some factor. -/
theorem inf_eq_bot_of_square_with_subdirect_overgroup
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    [Finite ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤)
    (hN : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    (hD : ∃ i, ¬ Function.Surjective (fun d : e.mapSubgroup (H.subgroupOf N) => d.val i))
    {S : Subgroup G} (hHS : H ≤ S) (hS : S ≠ ⊤)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i)) :
    H ⊓ N = ⊥ := by
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction G ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : G) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive G ι := isPretransitive_of_least_normal_power N hN e hφ
  let _ : MulAction.IsPretransitive H ι :=
    isPretransitive_of_normal_supplement hHN (normal_mem_fixes_coordinate N e hφ)
  let φ := (conjugationOnPower N e).comp H.subtype
  let D := e.mapSubgroup (H.subgroupOf N)
  let E := e.mapSubgroup (S.subgroupOf N)
  have hD' (a : H) ⦃f⦄ (hf : f ∈ D) : φ a f ∈ D :=
    invariant_subgroupOf_normalPower N e a hf
  have hE (a : H) ⦃f⦄ (hf : f ∈ E) : φ a f ∈ E :=
    invariant_subgroupOf_normalPower N e (H := S) ⟨a.val, hHS a.property⟩ hf
  have hEne : E ≠ ⊤ := by
    intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    exact hS (top_unique (hHN ▸ sup_le hHS (Subgroup.subgroupOf_eq_top.mp ht)))
  obtain ⟨v⟩ := invariantNormalPowerOrderIso N hHN e
  have hbot : D = ⊥ := eq_bot_of_invariant_square_with_subdirect_overgroup hnc φ
    (fun a i => hφ a.val i) hD' (v.symm.trans sq) (fun ht => hD.elim fun i hi => hi (ht i))
    (e.mapSubgroup.monotone (Subgroup.subgroupOf_mono N hHS)) hE hEne hs
  have hbot' : H.subgroupOf N = ⊥ := e.mapSubgroup.injective (hbot.trans (e.mapSubgroup.map_bot).symm)
  exact disjoint_iff.mp (Subgroup.subgroupOf_eq_bot.mp hbot')

/-- In a square interval above a complement to a normal simple power, the
coordinate partition of a subdirect coatom cannot consist of pairs. -/
theorem no_square_with_two_element_socle_coordinate_classes
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥) (e : N ≃* (ι → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i))
    (hpair : ∀ i, ∃! j, j ≠ i ∧ coordinateSetoid (e.mapSubgroup (S.subgroupOf N)) i j) : False := by
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let φ := (conjugationOnPower N e).comp H.subtype
  let _ : MulAction H ι := MulAction.compHom ι φ
  have hφ (a : H) (i : ι) : ∃ α : MulAut T, ∀ f, φ a f (a • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (φ a) i
  obtain ⟨v⟩ := invariantNormalPowerOrderIso N hHN e
  have hD : e.mapSubgroup (H.subgroupOf N) = ⊥ := by
    rw [Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr hbot), OrderIso.map_bot]
  have sq' := v.symm.trans sq
  rw [hD] at sq'
  let E := e.mapSubgroup (S.subgroupOf N)
  have hE (a : H) ⦃f⦄ (hf : f ∈ E) : φ a f ∈ E :=
    invariant_subgroupOf_normalPower N e (H := S) ⟨a.val, hHS a.property⟩ hf
  have hEne : E ≠ ⊤ := by
    intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    exact hS.1 (top_unique (hHN ▸ sup_le hHS (Subgroup.subgroupOf_eq_top.mp ht)))
  let m := sq' ⟨E, bot_le, hE⟩
  let F (p : P4) : Subgroup (ι → T) := (sq'.symm p).val
  have hmF : F m = E := congrArg Subtype.val (sq'.symm_apply_apply ⟨E, bot_le, hE⟩)
  have hTop : F fullFace = ⊤ := by
    let q := sq' ⟨⊤, bot_le, fun _ _ _ => Subgroup.mem_top _⟩
    have hq : F q = ⊤ := congrArg Subtype.val (sq'.symm_apply_apply _)
    have hle : F q ≤ F fullFace := sq'.symm.monotone (show q ≤ fullFace from Finset.subset_univ _)
    exact top_unique (hq ▸ hle)
  have hm : isFaceCoatom m := by
    refine ⟨fun h => hEne (hmF.symm.trans (h ▸ hTop)), fun p hmp => ?_⟩
    by_cases hp : F p = ⊤
    · exact Or.inr (sq'.symm.injective (Subtype.ext (hp.trans hTop.symm)))
    have hpinv (a : H) ⦃f⦄ (hf : f ∈ F p) : φ a f ∈ F p := (sq'.symm p).property.2 a hf
    obtain ⟨M, hHM, hM⟩ := exists_overgroup_of_invariant_coordinate_subgroup N e (F p)
      (hD.symm ▸ bot_le) hpinv
    have hsub : E ≤ F p := hmF ▸ sq'.symm.monotone hmp
    have hSM' : S.subgroupOf N ≤ M.subgroupOf N := e.mapSubgroup.le_iff_le.mp (hM.symm ▸ hsub)
    have hSM : S ≤ M := by
      have he := inf_sup_dedekind N H S Subgroup.le_normalizer_of_normal hHS
      rw [hHN, top_inf_eq, inf_comm N S] at he
      refine he.le.trans (sup_le hHM fun x hx => ?_)
      exact hSM' (show (⟨x, hx.2⟩ : N) ∈ S.subgroupOf N from hx.1)
    have hMne : M ≠ ⊤ := by
      intro he
      apply hp
      rw [← hM, he, Subgroup.top_subgroupOf, OrderIso.map_top]
    have he : M = S := le_antisymm ((isCoatom_iff_ge_of_le.mp hS).2 _ hMne hSM) hSM
    rw [he] at hM
    exact Or.inl (sq'.symm.injective (Subtype.ext (hM.symm.trans hmF.symm)))
  have hms : ∀ i, Function.Surjective (fun d : F m => d.val i) := by rwa [hmF]
  apply no_invariant_square_with_two_element_coordinate_classes hnc φ hφ sq' hm hms
  change ∀ i : ι, ∃! j, j ≠ i ∧ coordinateSetoid (F m) i j
  rwa [hmF]

/-- With two simple factors, a square above a complement to the normal power
cannot have a subdirect coatom. -/
theorem no_square_with_two_factors_and_subdirect_coatom {T : Type*} [Group T] [Finite T]
    [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥) (e : N ≃* (Fin 2 → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i)) : False := by
  have hE : e.mapSubgroup (S.subgroupOf N) ≠ ⊤ := by
    intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    exact hS.1 (top_unique (hHN ▸ sup_le hHS (Subgroup.subgroupOf_eq_top.mp ht)))
  exact no_square_with_two_element_socle_coordinate_classes hnc sq N hHN hbot e hHS hS hs
    (fin_two_coordinate_classes_of_proper_subdirect hnc hE hs)

/-- Every coordinate class of a subdirect coatom of a square above a complement
to its least normal subgroup has at least three elements. -/
theorem exists_two_other_related_coordinates_of_square_subdirect_coatom
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥)
    (hN : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i)) :
    let r := coordinateSetoid (e.mapSubgroup (S.subgroupOf N))
    ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ r i j ∧ r i k := by
  classical
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction G ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : G) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive G ι := isPretransitive_of_least_normal_power N hN e hφ
  let _ : MulAction.IsPretransitive H ι :=
    isPretransitive_of_normal_supplement hHN (normal_mem_fixes_coordinate N e hφ)
  let E := e.mapSubgroup (S.subgroupOf N)
  let r := coordinateSetoid E
  change ∀ i : ι, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ r i j ∧ r i k
  have hE : E ≠ ⊤ := by
    intro he
    have ht : S.subgroupOf N = ⊤ := e.mapSubgroup.injective (he.trans (e.mapSubgroup.map_top).symm)
    exact hS.1 (top_unique (hHN ▸ sup_le hHS (Subgroup.subgroupOf_eq_top.mp ht)))
  let φ := (conjugationOnPower N e).comp H.subtype
  have hInv (a : H) ⦃f⦄ (hf : f ∈ E) : φ a f ∈ E :=
    invariant_subgroupOf_normalPower N e (H := S) ⟨a.val, hHS a.property⟩ hf
  have hmove (a : H) {i j : ι} (hij : r i j) : r (a • i) (a • j) :=
    invariant_coordinateSetoid φ (fun a i => hφ a.val i) E hInv a hij
  obtain ⟨i₀, j₀, hne, hrel⟩ := exists_distinct_related_coordinates hnc hE hs
  have hOther (i : ι) : ∃ j, j ≠ i ∧ r i j := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq H i₀ i
    rw [← ha]
    exact ⟨a • j₀, fun h => hne.symm (MulAction.injective a h), hmove a hrel⟩
  have hTriple : ∃ i j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ r i j ∧ r i k := by
    by_contra h
    apply no_square_with_two_element_socle_coordinate_classes hnc sq N hHN hbot e hHS hS hs
    intro i
    obtain ⟨j, hj⟩ := hOther i
    refine ⟨j, hj, fun k hk => ?_⟩
    by_contra hkj
    exact h ⟨i, j, k, hj.1, hk.1, hkj, hj.2, hk.2⟩
  obtain ⟨i₁, j₁, k₁, hji, hki, hkj, hij, hik⟩ := hTriple
  intro i
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq H i₁ i
  rw [← ha]
  exact ⟨a • j₁, a • k₁, fun h => hji (MulAction.injective a h),
    fun h => hki (MulAction.injective a h), fun h => hkj (MulAction.injective a h),
    hmove a hij, hmove a hik⟩

/-- At least three socle coordinates are required for each diagonal factor
of a subdirect coatom of a square above a complement. -/
theorem three_mul_card_coatom_coordinate_classes_le
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥)
    (hN : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i)) :
    3 * Nat.card (Quotient (coordinateSetoid (e.mapSubgroup (S.subgroupOf N)))) ≤ Nat.card ι := by
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction G ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : G) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive G ι := isPretransitive_of_least_normal_power N hN e hφ
  let _ : MulAction.IsPretransitive H ι :=
    isPretransitive_of_normal_supplement hHN (normal_mem_fixes_coordinate N e hφ)
  let E := e.mapSubgroup (S.subgroupOf N)
  let r := coordinateSetoid E
  let i := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨j, k, hji, hki, hkj, hij, hik⟩ :=
    exists_two_other_related_coordinates_of_square_subdirect_coatom hnc sq N hHN hbot hN e hHS hS hs i
  have hr : PreservesSetoid H r := invariant_coordinateSetoid ((conjugationOnPower N e).comp H.subtype)
    (fun a i => hφ a.val i) E
    (fun a _ hf => invariant_subgroupOf_normalPower N e (H := S) ⟨a.val, hHS a.property⟩ hf)
  have hcard : 3 ≤ Nat.card {j : ι // r i j} := by
    let _ := Fintype.ofFinite {j : ι // r i j}
    rw [Nat.card_eq_fintype_card]
    exact Fintype.two_lt_card_iff.mpr ⟨⟨i, r.refl i⟩, ⟨j, hij⟩, ⟨k, hik⟩,
      fun h => hji (congrArg Subtype.val h).symm, fun h => hki (congrArg Subtype.val h).symm,
      fun h => hkj (congrArg Subtype.val h).symm⟩
  change 3 * Nat.card (Quotient r) ≤ Nat.card ι
  rw [card_eq_card_quotient_mul_card_class hr i, mul_comm 3]
  exact Nat.mul_le_mul_left _ hcard

/-- A prime power order bound for each diagonal factor stabilizer rules out its
subdirect coatom in the original subgroup interval. -/
theorem no_square_with_prime_power_coatom_stabilizer_bound
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥)
    (hN : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i))
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp : let k := Nat.card (Quotient (coordinateSetoid (e.mapSubgroup (S.subgroupOf N))))
      Nat.card (OuterAutomorphisms T) ^ k * (k - 1).factorial = p ^ n) : False := by
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction G ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : G) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive G ι := isPretransitive_of_least_normal_power N hN e hφ
  let _ : MulAction.IsPretransitive H ι :=
    isPretransitive_of_normal_supplement hHN (normal_mem_fixes_coordinate N e hφ)
  obtain ⟨sq'⟩ := socle_invariant_square_of_complement sq N hHN hbot e
  obtain ⟨hEproper, hmax⟩ := maximal_invariant_of_socle_coatom N hHN e hHS hS
  exact no_subdirect_coatom_with_prime_power_stabilizer_bound hnc
    ((conjugationOnPower N e).comp H.subtype) (fun a i => hφ a.val i) sq'
    (fun a _ hf => invariant_subgroupOf_normalPower N e (H := S) ⟨a.val, hHS a.property⟩ hf)
    hEproper hs hmax p n hp

/-- When the outer automorphism group of the simple socle factor has 2-power
order, a subdirect coatom requires at least twelve socle coordinates. -/
theorem twelve_le_card_socle_coordinates_of_two_power_outer
    [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (sq : Set.Icc H (⊤ : Subgroup G) ≃o P4)
    (N : Subgroup G) [N.Normal] (hHN : H ⊔ N = ⊤) (hbot : H ⊓ N = ⊥)
    (hN : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    {S : Subgroup G} (hHS : H ≤ S) (hS : IsCoatom S)
    (hs : ∀ i, Function.Surjective (fun d : e.mapSubgroup (S.subgroupOf N) => d.val i))
    (a : ℕ) (ha : Nat.card (OuterAutomorphisms T) = 2 ^ a) : 12 ≤ Nat.card ι := by
  let r := coordinateSetoid (e.mapSubgroup (S.subgroupOf N))
  let k := Nat.card (Quotient r)
  have hthree : 3 * k ≤ Nat.card ι :=
    three_mul_card_coatom_coordinate_classes_le hnc sq N hHN hbot hN e hHS hS hs
  by_contra! h
  let _ : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.choice (inferInstance : Nonempty ι))⟩
  have hpos : 0 < k := Nat.card_pos
  have hf : ∃ t : ℕ, (k - 1).factorial = 2 ^ t := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with he | he | he
    · exact ⟨0, by rw [he]; decide⟩
    · exact ⟨0, by rw [he]; decide⟩
    · exact ⟨1, by rw [he]; decide⟩
  obtain ⟨t, ht⟩ := hf
  have hp : Nat.card (OuterAutomorphisms T) ^ k * (k - 1).factorial = 2 ^ (a * k + t) := by
    rw [ha, ht, pow_add, pow_mul]
  exact no_square_with_prime_power_coatom_stabilizer_bound hnc sq N hHN hbot hN e hHS hS hs 2 _ hp

universe u

/-- In a smallest realization with more than one simple socle factor, some coatom
must cut out a subdirect subgroup of the socle. -/
theorem exists_smaller_square_of_no_subdirect_coatoms {Q : Type u} [Group Q] [Finite Q]
    {K : Subgroup Q} (sq : Set.Icc K (⊤ : Subgroup Q) ≃o P4)
    [Finite ι] [Nontrivial ι] [IsSimpleGroup T] (hnc : ¬ IsMulCommutative T)
    (N : Subgroup Q) [N.Normal] (hKN : K ⊔ N = ⊤)
    (hN : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → N ≤ M) (e : N ≃* (ι → T))
    (hC : ∀ M : Subgroup Q, K ≤ M → IsCoatom M →
      ¬ (∀ i : ι, Function.Surjective (fun d : e.mapSubgroup (M.subgroupOf N) => d.val i))) :
    ∃ (Q' : Type u) (_ : Group Q') (_ : Finite Q') (K' : Subgroup Q'),
      Nat.card Q' < Nat.card Q ∧ Nonempty (Set.Icc K' (⊤ : Subgroup Q') ≃o P4) := by
  let _ : MulAction (MulAut (ι → T)) ι := automorphismCoordinateAction hnc
  let _ : MulAction Q ι := MulAction.compHom ι (conjugationOnPower N e)
  have hφ (g : Q) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e g f (g • i) = α (f i) :=
    automorphismCoordinateAction_spec hnc (conjugationOnPower N e g) i
  let _ : MulAction.IsPretransitive Q ι := isPretransitive_of_least_normal_power N hN e hφ
  have hfix := normal_mem_fixes_coordinate N e hφ
  let _ : MulAction.IsPretransitive K ι := isPretransitive_of_normal_supplement hKN hfix
  have hφK (a : K) (i : ι) : ∃ α : MulAut T, ∀ f,
      conjugationOnPower N e a.val f (a • i) = α (f i) := hφ a.val i
  exact exists_smaller_square_of_product_overgroups sq N hKN e hfix hφK
    (square_product_overgroups_of_no_subdirect_coatoms sq N hKN e hφK hC)
    (Classical.choice (inferInstance : Nonempty ι))

end SquareCoatoms

/-- If the square is realizable, a smallest realization is core-free and its intersection
with the socle has proper projection to every simple factor. A socle with several factors
has at least three. The base complements it, some coatom meets it subdirectly, and every
coordinate class of a subdirect coatom has at least three elements. -/
theorem exists_square_with_proper_socle_projections
    (hex : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (K : Subgroup Q),
      Nonempty (Set.Icc K (⊤ : Subgroup Q) ≃o P4)) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (K N : Subgroup Q) (_ : N.Normal)
      (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T) (n : ℕ)
      (e : N ≃* (Fin n → T)),
      Nonempty (Set.Icc K (⊤ : Subgroup Q) ≃o P4) ∧ K.normalCore = ⊥ ∧
      N ≠ ⊥ ∧ Subgroup.centralizer (N : Set Q) = ⊥ ∧
      (∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → N ≤ M) ∧
      ¬ IsMulCommutative T ∧ Nonempty (Fin n) ∧
      (∀ i : Fin n, ¬ Function.Surjective (fun d : e.mapSubgroup (K.subgroupOf N) => d.val i)) ∧
      (Nontrivial (Fin n) → 3 ≤ n ∧ K ⊓ N = ⊥ ∧
        (∃ M : Subgroup Q, K ≤ M ∧ IsCoatom M ∧
          ∀ i : Fin n, Function.Surjective (fun d : e.mapSubgroup (M.subgroupOf N) => d.val i)) ∧
        ∀ M : Subgroup Q, K ≤ M → IsCoatom M →
          (∀ i : Fin n, Function.Surjective (fun d : e.mapSubgroup (M.subgroupOf N) => d.val i)) →
          let r := coordinateSetoid (e.mapSubgroup (M.subgroupOf N))
          ∀ i : Fin n, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ r i j ∧ r i k) := by
  classical
  let Realizable (m : ℕ) : Prop :=
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (K : Subgroup Q),
      Nat.card Q = m ∧ Nonempty (Set.Icc K (⊤ : Subgroup Q) ≃o P4)
  have hr : ∃ m, Realizable m := by
    obtain ⟨Q, hQ, hfin, K, sq⟩ := hex
    exact ⟨Nat.card Q, Q, hQ, hfin, K, rfl, sq⟩
  obtain ⟨Q, _, _, K, hQ, ⟨sq⟩⟩ := Nat.find_spec hr
  have hmin (Q' : Type) [Group Q'] [Finite Q'] (K' : Subgroup Q')
      (sq' : Set.Icc K' (⊤ : Subgroup Q') ≃o P4) : ¬ Nat.card Q' < Nat.card Q := by
    intro hlt
    exact Nat.find_min hr (hQ ▸ hlt) ⟨Q', inferInstance, inferInstance, K', rfl, ⟨sq'⟩⟩
  have hcore : K.normalCore = ⊥ := by
    by_contra hc
    let C := K.normalCore
    obtain ⟨v⟩ := quotientInterval C K.normalCore_le
    apply hmin (Q ⧸ C) (K.map (QuotientGroup.mk' C)) (v.trans sq)
    let := Fintype.ofFinite Q
    let := Fintype.ofFinite (Q ⧸ C)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_surjective_not_injective (QuotientGroup.mk' C)
      (QuotientGroup.mk'_surjective C)
    intro h
    have hker : (QuotientGroup.mk' C).ker = ⊥ := by rwa [MonoidHom.ker_eq_bot_iff]
    exact hc (by simpa only [QuotientGroup.ker_mk'] using hker)
  obtain ⟨N, hNorm, hne, hcent, hN⟩ := exists_least_nontrivial_normal sq hcore
  let := hNorm
  have hNK : ¬ N ≤ K := fun h =>
    hne (le_antisymm (hcore ▸ Subgroup.normal_le_normalCore.mpr h) bot_le)
  have hKN : K ⊔ N = ⊤ := (normal_le_or_sup_eq_top sq N).resolve_left hNK
  have hNc : ¬ IsMulCommutative N := by
    intro h
    let := h
    exact hNK (abelian_normal_le sq N)
  have hminimal : Minimal (fun M : Subgroup Q => M.Normal ∧ M ≠ ⊥) N :=
    ⟨⟨hNorm, hne⟩, fun M hM _ => hN M hM.1 hM.2⟩
  obtain ⟨T, _, _, _, n, hnc, ⟨e⟩⟩ := MinimalNormalPower.exists_simple_power hminimal hNc
  have hn : Nonempty (Fin n) := by
    by_contra h
    let _ : IsEmpty (Fin n) := not_nonempty_iff.mp h
    obtain ⟨a, b, hab⟩ := (Subgroup.nontrivial_iff_ne_bot N).mpr hne
    exact hab (e.injective (Subsingleton.elim _ _))
  have hD (i : Fin n) : ¬ Function.Surjective (fun d : e.mapSubgroup (K.subgroupOf N) => d.val i) := by
    intro hi
    obtain ⟨Q', _, _, K', hlt, ⟨sq'⟩⟩ :=
      exists_smaller_square_of_surjective_socle_projection sq hnc N hKN hN e ⟨i, hi⟩
    exact hmin Q' K' sq' hlt
  refine ⟨Q, inferInstance, inferInstance, K, N, hNorm, T, inferInstance, inferInstance,
    inferInstance, n, e, ⟨sq⟩, hcore, hne, hcent, hN, hnc, hn, hD, ?_⟩
  intro hnontrivial
  let := hnontrivial
  have hsubdirect : ∃ M : Subgroup Q, K ≤ M ∧ IsCoatom M ∧
      ∀ i : Fin n, Function.Surjective (fun d : e.mapSubgroup (M.subgroupOf N) => d.val i) := by
    by_contra h
    obtain ⟨Q', _, _, K', hlt, ⟨sq'⟩⟩ :=
      exists_smaller_square_of_no_subdirect_coatoms sq hnc N hKN hN e
        (fun M hKM hM hs => h ⟨M, hKM, hM, hs⟩)
    exact hmin Q' K' sq' hlt
  obtain ⟨M, hKM, hM, hs⟩ := hsubdirect
  have hbot : K ⊓ N = ⊥ := by
    obtain ⟨i⟩ := hn
    exact inf_eq_bot_of_square_with_subdirect_overgroup sq hnc N hKN hN e ⟨i, hD i⟩ hKM hM.1 hs
  refine ⟨?_, hbot, ⟨M, hKM, hM, hs⟩, ?_⟩
  · have hn2 : n ≠ 2 := by
      intro he
      subst n
      exact no_square_with_two_factors_and_subdirect_coatom hnc sq N hKN hbot e hKM hM hs
    have hn1 : 1 < n := by simpa only [Fintype.card_fin] using Fintype.one_lt_card (α := Fin n)
    omega
  · intro S hKS hS hs'
    let _ : Nonempty (Fin n) := hn
    exact exists_two_other_related_coordinates_of_square_subdirect_coatom hnc sq N hKN hbot hN e hKS hS hs'

section RigidDiamond

variable {A ι : Type*} [Group A] [MulAction A ι]

/-- The action that permutes coordinates and conjugates every entry by the acting element. -/
def diagonalConjugationAction : A →* MulAut (ι → A) where
  toFun a :=
    { toFun := fun f x => MulAut.conj a (f (a⁻¹ • x))
      invFun := fun f x => MulAut.conj a⁻¹ (f (a • x))
      left_inv := fun f => funext fun x => by simp [mul_assoc]
      right_inv := fun f => funext fun x => by simp [mul_assoc]
      map_mul' := fun f g => funext fun x => map_mul (MulAut.conj a) (f (a⁻¹ • x)) (g (a⁻¹ • x)) }
  map_one' := MulEquiv.ext fun f => funext fun x => by simp
  map_mul' a b := MulEquiv.ext fun f => funext fun x => by
    change MulAut.conj (a * b) (f ((a * b)⁻¹ • x)) =
      MulAut.conj a (MulAut.conj b (f (b⁻¹ • (a⁻¹ • x))))
    rw [map_mul, MulAut.mul_apply, mul_inv_rev, mul_smul]

private theorem diagonalConjugationAction_apply (a : A) (f : ι → A) (x : ι) :
    diagonalConjugationAction a f x = MulAut.conj a (f (a⁻¹ • x)) := rfl

private theorem diagonalConjugationAction_coordinate (a : A) (x : ι) :
    ∃ α : MulAut A, ∀ (f : ι → A), diagonalConjugationAction a f (a • x) = α (f x) :=
  ⟨MulAut.conj a, fun f => by rw [diagonalConjugationAction_apply, inv_smul_smul]⟩

private def classStabilizer (r : Setoid ι) (hr : PreservesSetoid A r) (i : ι) : Subgroup A where
  carrier := {a | r i (a • i)}
  one_mem' := by simp only [Set.mem_ofPred_eq, one_smul]; exact r.refl i
  mul_mem' {a b} ha hb := by
    change r i ((a * b) • i)
    rw [mul_smul]
    exact r.trans ha (hr a hb)
  inv_mem' {a} ha := by
    change r i (a⁻¹ • i)
    have he := hr a⁻¹ ha
    rw [inv_smul_smul] at he
    exact r.symm he

private theorem stabilizer_le_classStabilizer (r : Setoid ι) (hr : PreservesSetoid A r) (i : ι) :
    MulAction.stabilizer A i ≤ classStabilizer r hr i := by
  intro a ha
  change a • i = i at ha
  change r i (a • i)
  exact ha.symm ▸ r.refl i

private theorem exists_action_on_root_projection
    (E : Subgroup (ι → A)) (hE : PreservedSubgroup diagonalConjugationAction E) (i : ι) :
    let r := coordinateSetoid E
    let hr := invariant_coordinateSetoid diagonalConjugationAction
      diagonalConjugationAction_coordinate E hE
    let K := classStabilizer r hr i
    let q := (coordEval E i).rangeRestrict
    ∃ χ : K →* MulAut (coordEval E i).range, ∀ (k : K) (d : E),
      χ k (q d) = q (restrictInvariantAction diagonalConjugationAction E hE k.val d) := by
  intro r hr K q
  let ψ := (restrictInvariantAction diagonalConjugationAction E hE).comp K.subtype
  have hker (k : K) : PreservedSubgroup ψ q.ker := by
    intro b d hd
    have hb : r i (b.val • i) := b.property
    have hb' := hr b.val⁻¹ hb
    rw [inv_smul_smul] at hb'
    have hdi : d.val i = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hd)
    have hdj := ((coordSetoid_iff E _ _).mp hb' d).mpr hdi
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change diagonalConjugationAction b.val d.val i = 1
    rw [diagonalConjugationAction_apply, hdj, map_one]
  let e := QuotientGroup.quotientKerEquivOfSurjective q (coordEval E i).rangeRestrict_surjective
  let α (k : K) : MulAut (coordEval E i).range :=
    (e.symm.trans (QuotientGroup.congr q.ker q.ker (ψ k)
      (map_eq_self_of_preserved ψ (hker k) k))).trans e
  have hα (k : K) (d : E) : α k (q d) = q (ψ k d) := by
    change e (QuotientGroup.congr _ _ (ψ k) (map_eq_self_of_preserved ψ (hker k) k)
      (e.symm (e (QuotientGroup.mk d)))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨{ toFun := α
            map_one' := MulEquiv.ext fun y => ?_
            map_mul' := fun k l => MulEquiv.ext fun y => ?_ }, hα⟩
  · obtain ⟨d, rfl⟩ := (coordEval E i).rangeRestrict_surjective y
    rw [hα, map_one, MulAut.one_apply, MulAut.one_apply]
  · obtain ⟨d, rfl⟩ := (coordEval E i).rangeRestrict_surjective y
    change α (k * l) (q d) = α k (α l (q d))
    rw [hα, hα l, hα, map_mul, MulAut.mul_apply]

/-- Rigidity of conjugation on an interval of subgroups. An extension of the
conjugation action of the bottom subgroup on a subgroup `J` can only come
from conjugation by an intermediate subgroup contained in `J`. -/
def ConjugationExtensionsRigid (L : Subgroup A) : Prop :=
  ∀ (J K : Subgroup A) (_ : L ≤ J) (hLK : L ≤ K) (χ : K →* MulAut J),
    (∀ (l : L) (x : J), (χ ⟨l.val, hLK l.property⟩ x).val = MulAut.conj l.val x.val) →
    K ≤ J ∧ ∀ (k : K) (x : J), (χ k x).val = MulAut.conj k.val x.val

private theorem root_projection_bot_or_contains_stabilizer
    (E : Subgroup (ι → A)) (hE : PreservedSubgroup diagonalConjugationAction E) (i : ι)
    (hsimple : ∀ J : Subgroup A, MulAction.stabilizer A i ≤ J → IsSimpleGroup J) :
    let J := (coordEval E i).range
    J = ⊥ ∨ MulAction.stabilizer A i ≤ J := by
  intro J
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  right
  let L := MulAction.stabilizer A i
  let K := L ⊔ J
  have hi (a : A) (ha : a ∈ L) : a⁻¹ • i = i := by
    have he : a • i = i := ha
    simpa only [inv_smul_smul] using (congrArg (fun x => a⁻¹ • x) he).symm
  have hnorm : L ≤ Subgroup.normalizer (J : Set A) := by
    apply Subgroup.le_normalizer_iff.mpr
    rintro a ha _ ⟨d, rfl⟩
    refine ⟨⟨diagonalConjugationAction a d.val, hE a d.property⟩, ?_⟩
    change diagonalConjugationAction a d.val i = a * d.val i * a⁻¹
    rw [diagonalConjugationAction_apply, hi a ha, MulAut.conj_apply]
  have hJK : J ≤ K := le_sup_right
  have hNormal : (J.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hJK).mpr (sup_le hnorm J.le_normalizer)
  let _ : IsSimpleGroup K := hsimple K le_sup_left
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (J.subgroupOf K) hNormal with he | he
  · exact (hJ (by rw [← Subgroup.map_subgroupOf_eq_of_le hJK, he, Subgroup.map_bot])).elim
  · exact le_sup_left.trans (Subgroup.subgroupOf_eq_top.mp he)

private theorem eq_on_coordinate_classes_of_rigidity
    [MulAction.IsPretransitive A ι]
    (E : Subgroup (ι → A)) (hE : PreservedSubgroup diagonalConjugationAction E) (i : ι)
    (hJ : MulAction.stabilizer A i ≤ (coordEval E i).range)
    (hRigid : ConjugationExtensionsRigid (MulAction.stabilizer A i)) :
    let r := coordinateSetoid E
    let hr := invariant_coordinateSetoid diagonalConjugationAction
      diagonalConjugationAction_coordinate E hE
    let K := classStabilizer r hr i
    K ≤ (coordEval E i).range ∧ ∀ (x y : ι), r x y → ∀ d : E, d.val x = d.val y := by
  intro r hr K
  let q := (coordEval E i).rangeRestrict
  obtain ⟨χ, hχ⟩ := exists_action_on_root_projection E hE i
  have hLK := stabilizer_le_classStabilizer r hr i
  have hconj (l : MulAction.stabilizer A i) (t : (coordEval E i).range) :
      (χ ⟨l.val, hLK l.property⟩ t).val = MulAut.conj l.val t.val := by
    obtain ⟨d, rfl⟩ := (coordEval E i).rangeRestrict_surjective t
    rw [hχ]
    change diagonalConjugationAction l.val d.val i = MulAut.conj l.val (d.val i)
    have hl : l.val • i = i := l.property
    have hl' : l.val⁻¹ • i = i := by
      simpa only [inv_smul_smul] using (congrArg (fun x => l.val⁻¹ • x) hl).symm
    rw [diagonalConjugationAction_apply, hl']
  obtain ⟨hKJ, hrig⟩ := hRigid _ K hJ hLK χ hconj
  refine ⟨hKJ, ?_⟩
  have root (y : ι) (hy : r i y) (d : E) : d.val i = d.val y := by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i y
    let a' : K := ⟨a, hy⟩
    have h := congrArg Subtype.val (hχ a'⁻¹ d)
    rw [hrig] at h
    change MulAut.conj a⁻¹ (d.val i) = diagonalConjugationAction a⁻¹ d.val i at h
    rw [diagonalConjugationAction_apply, inv_inv] at h
    exact (MulAut.conj a⁻¹).injective h
  intro x y hxy d
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i x
  have he := hr a⁻¹ hxy
  rw [inv_smul_smul] at he
  have hd := root _ he (restrictInvariantAction diagonalConjugationAction E hE a⁻¹ d)
  change diagonalConjugationAction a⁻¹ d.val i = diagonalConjugationAction a⁻¹ d.val (a⁻¹ • y) at hd
  simp only [diagonalConjugationAction_apply, inv_inv, smul_inv_smul] at hd
  exact (MulAut.conj a⁻¹).injective hd

end RigidDiamond

section RigidDiamondPairs

variable {A ι : Type*} [Group A] [MulAction A ι]

private def subgroupPairPower (i : ι) (J K : Subgroup A) : Subgroup (ι → A) where
  carrier := {f | (∀ a : A, MulAut.conj a⁻¹ (f (a • i)) ∈ J) ∧
    ∀ (a : A) (k : K), f ((a * k.val) • i) = f (a • i)}
  one_mem' := ⟨fun _ => by simp, fun _ _ => rfl⟩
  mul_mem' {f g} hf hg := ⟨fun a => by
    change MulAut.conj a⁻¹ (f (a • i) * g (a • i)) ∈ J
    rw [map_mul]
    exact J.mul_mem (hf.1 a) (hg.1 a),
    fun a k => congrArg₂ (· * ·) (hf.2 a k) (hg.2 a k)⟩
  inv_mem' {f} hf := ⟨fun a => by
    change MulAut.conj a⁻¹ (f (a • i))⁻¹ ∈ J
    rw [map_inv]
    exact J.inv_mem (hf.1 a), fun a k => congrArg Inv.inv (hf.2 a k)⟩

private theorem subgroupPairPower_invariant (i : ι) (J K : Subgroup A) :
    PreservedSubgroup diagonalConjugationAction (subgroupPairPower i J K) := by
  intro a f hf
  constructor
  · intro b
    rw [diagonalConjugationAction_apply, ← mul_smul, ← MulAut.mul_apply, ← map_mul]
    simpa only [mul_inv_rev, inv_inv] using hf.1 (a⁻¹ * b)
  · intro b k
    simp only [diagonalConjugationAction_apply, ← mul_smul, ← mul_assoc, hf.2]

private theorem orbit_smul_mem_iff (i : ι) {K : Subgroup A}
    (hLK : MulAction.stabilizer A i ≤ K) (a : A) :
    (∃ k : K, k.val • i = a • i) ↔ a ∈ K := by
  constructor
  · rintro ⟨k, hk⟩
    have he : k.val⁻¹ * a ∈ MulAction.stabilizer A i := by
      change (k.val⁻¹ * a) • i = i
      rw [mul_smul, ← hk, inv_smul_smul]
    simpa only [mul_inv_cancel_left] using K.mul_mem k.property (hLK he)
  · exact fun ha => ⟨⟨a, ha⟩, rfl⟩

private noncomputable def classIndicator (i : ι) (K : Subgroup A) (t : A) (x : ι) : A := by
  classical
  exact if ∃ k : K, k.val • i = x then t else 1

private theorem indicator_mem_subgroupPairPower (i : ι) {J K : Subgroup A}
    (hLK : MulAction.stabilizer A i ≤ K) (hKJ : K ≤ J) {t : A} (ht : t ∈ J) :
    classIndicator i K t ∈ subgroupPairPower i J K := by
  classical
  change (∀ a : A, MulAut.conj a⁻¹ (if ∃ k : K, k.val • i = a • i then t else 1) ∈ J) ∧ _
  constructor
  · intro a
    rw [orbit_smul_mem_iff i hLK]
    split_ifs with ha
    · rw [MulAut.conj_apply, inv_inv]
      exact J.mul_mem (J.mul_mem (J.inv_mem (hKJ ha)) ht) (hKJ ha)
    · rw [map_one]
      exact J.one_mem
  · intro a k
    simp only [classIndicator, orbit_smul_mem_iff i hLK]
    have he : a * k.val ∈ K ↔ a ∈ K := K.mul_mem_cancel_right k.property
    rw [he]

private theorem root_projection_subgroupPairPower (i : ι) {J K : Subgroup A}
    (hLK : MulAction.stabilizer A i ≤ K) (hKJ : K ≤ J) :
    (coordEval (subgroupPairPower i J K) i).range = J := by
  classical
  apply le_antisymm
  · intro t ht
    obtain ⟨f, rfl⟩ := ht
    change f.val i ∈ J
    simpa only [one_smul, inv_one, map_one, MulAut.one_apply] using f.property.1 (1 : A)
  · intro t ht
    refine ⟨⟨classIndicator i K t, indicator_mem_subgroupPairPower i hLK hKJ ht⟩, ?_⟩
    change (if ∃ k : K, k.val • i = i then t else 1) = t
    exact if_pos ⟨1, one_smul A i⟩

private theorem root_class_subgroupPairPower (i : ι) {J K : Subgroup A}
    (hLK : MulAction.stabilizer A i ≤ K) (hKJ : K ≤ J) [Nontrivial J] (a : A) :
    coordinateSetoid (subgroupPairPower i J K) i (a • i) ↔ a ∈ K := by
  classical
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_ne (1 : J)
    let f : subgroupPairPower i J K :=
      ⟨classIndicator i K t.val, indicator_mem_subgroupPairPower i hLK hKJ t.property⟩
    have hf := (coordSetoid_iff _ _ _).mp h f
    change (if ∃ k : K, k.val • i = i then t.val else 1) = 1 ↔
      (if ∃ k : K, k.val • i = a • i then t.val else 1) = 1 at hf
    rw [if_pos ⟨(1 : K), one_smul A i⟩, orbit_smul_mem_iff i hLK] at hf
    by_contra ha
    exact ht (Subtype.ext (hf.mpr (if_neg ha)))
  · intro ha
    apply (coordSetoid_iff _ _ _).mpr
    intro f
    have he := f.property.2 1 ⟨a, ha⟩
    change f.val ((1 * a) • i) = f.val ((1 : A) • i) at he
    rw [one_mul, one_smul] at he
    rw [he]

private theorem subgroupPairPower_le_iff (i : ι) {J K J' K' : Subgroup A}
    (hLK : MulAction.stabilizer A i ≤ K) (hKJ : K ≤ J)
    (hLK' : MulAction.stabilizer A i ≤ K') (hKJ' : K' ≤ J') [Nontrivial J] [Nontrivial J'] :
    subgroupPairPower i J K ≤ subgroupPairPower i J' K' ↔ J ≤ J' ∧ K' ≤ K := by
  constructor
  · intro h
    constructor
    · rw [← root_projection_subgroupPairPower i hLK hKJ,
        ← root_projection_subgroupPairPower i hLK' hKJ']
      rintro x ⟨f, hf⟩
      exact ⟨⟨f.val, h f.property⟩, hf⟩
    · intro a ha
      have he := coordSetoid_antitone h ((root_class_subgroupPairPower i hLK' hKJ' a).mpr ha)
      exact (root_class_subgroupPairPower i hLK hKJ a).mp he
  · rintro ⟨hJ, hK⟩ f hf
    exact ⟨fun a => hJ (hf.1 a), fun a k => hf.2 a ⟨k.val, hK k.property⟩⟩



private theorem conjugated_mem_root_projection_iff
    (E : Subgroup (ι → A)) (hE : PreservedSubgroup diagonalConjugationAction E)
    (i : ι) (a : A) (t : A) :
    MulAut.conj a⁻¹ t ∈ (coordEval E i).range ↔ ∃ f : E, f.val (a • i) = t := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨diagonalConjugationAction a f.val, hE a f.property⟩, ?_⟩
    change f.val i = MulAut.conj a⁻¹ t at hf
    change diagonalConjugationAction a f.val (a • i) = t
    rw [diagonalConjugationAction_apply, inv_smul_smul, hf, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  · rintro ⟨f, rfl⟩
    refine ⟨⟨diagonalConjugationAction a⁻¹ f.val, hE a⁻¹ f.property⟩, ?_⟩
    change diagonalConjugationAction a⁻¹ f.val i = MulAut.conj a⁻¹ (f.val (a • i))
    rw [diagonalConjugationAction_apply, inv_inv]

private theorem eq_subgroupPairPower_of_rigidity [Finite ι] [MulAction.IsPretransitive A ι]
    (E : Subgroup (ι → A)) (hE : PreservedSubgroup diagonalConjugationAction E) (i : ι)
    (hJ : MulAction.stabilizer A i ≤ (coordEval E i).range)
    [IsSimpleGroup (coordEval E i).range] (hnc : ¬ IsMulCommutative (coordEval E i).range)
    (hRigid : ConjugationExtensionsRigid (MulAction.stabilizer A i)) :
    let r := coordinateSetoid E
    let hr := invariant_coordinateSetoid diagonalConjugationAction
      diagonalConjugationAction_coordinate E hE
    let K := classStabilizer r hr i
    K ≤ (coordEval E i).range ∧ E = subgroupPairPower i (coordEval E i).range K := by
  classical
  intro r hr K
  let J := (coordEval E i).range
  obtain ⟨hKJ, hconst⟩ := eq_on_coordinate_classes_of_rigidity E hE i hJ hRigid
  refine ⟨hKJ, le_antisymm ?_ ?_⟩
  · intro f hf
    refine ⟨fun a => (conjugated_mem_root_projection_iff E hE i a _).mpr ⟨⟨f, hf⟩, rfl⟩,
      fun a k => hconst _ _ (by rw [mul_smul]; exact r.symm (hr a k.property)) ⟨f, hf⟩⟩
  intro f hf
  choose σ hσ using fun x : ι => MulAction.exists_smul_eq A i x
  let u : (ι → J) →* (ι → A) := MonoidHom.pi fun x =>
    (MulAut.conj (σ x)).toMonoidHom.comp (J.subtype.comp (Pi.evalMonoidHom (fun _ : ι => J) x))
  have hu (g : ι → J) (x : ι) : u g x = MulAut.conj (σ x) (g x).val := rfl
  have lift (g : ι → A) (hg : ∀ a : A, MulAut.conj a⁻¹ (g (a • i)) ∈ J) :
      ∃ v : ι → J, u v = g := by
    refine ⟨fun x => ⟨MulAut.conj (σ x)⁻¹ (g x), (by simpa only [hσ x] using hg (σ x))⟩, funext fun x => ?_⟩
    rw [hu, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  let D := E.comap u
  let down (d : D) : E := ⟨u d.val, d.property⟩
  have hdown : Function.Surjective down := by
    intro d
    obtain ⟨v, hv⟩ := lift d.val (fun a => (conjugated_mem_root_projection_iff E hE i a _).mpr ⟨d, rfl⟩)
    exact ⟨⟨v, show u v ∈ E from hv.symm ▸ d.property⟩, Subtype.ext hv⟩
  have hs (x : ι) : Function.Surjective (coordEval D x) := by
    intro t
    let a := σ x
    let target := MulAut.conj a t.val
    have ht : MulAut.conj a⁻¹ target ∈ J := by
      change MulAut.conj a⁻¹ (MulAut.conj a t.val) ∈ J
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      exact t.property
    obtain ⟨d, hd⟩ := (conjugated_mem_root_projection_iff E hE i a target).mp ht
    obtain ⟨v, hv⟩ := hdown d
    refine ⟨v, Subtype.ext ((MulAut.conj a).injective ?_)⟩
    change u v.val x = target
    exact (congrArg (fun w : E => w.val x) hv).trans (hσ x ▸ hd)
  have hrD : coordinateSetoid D ≤ r := by
    intro x y hxy
    apply (coordSetoid_iff E x y).mpr
    intro d
    obtain ⟨v, rfl⟩ := hdown d
    have hav (z : ι) : (down v).val z = 1 ↔ (v.val z : J) = 1 := by
      change MulAut.conj (σ z) (v.val z).val = 1 ↔ _
      rw [← map_one (MulAut.conj (σ z)), (MulAut.conj (σ z)).injective.eq_iff]
      change (v.val z).val = (1 : J).val ↔ _
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hav, hav]
    exact (coordSetoid_iff D x y).mp hxy v
  obtain ⟨g, hg⟩ := lift f hf.1
  have hD : g ∈ D := by
    apply mem_of_coord_witnesses hnc hs g
    intro x y hxy
    have hxyE := hrD hxy
    obtain ⟨d, hd⟩ := hs x (g x)
    have he : f x = f y := by
      let k : K := ⟨(σ x)⁻¹ * σ y, by
        change r i (((σ x)⁻¹ * σ y) • i)
        rw [mul_smul, hσ y]
        have h := hr (σ x)⁻¹ hxyE
        have hroot : (σ x)⁻¹ • x = i :=
          (congrArg (fun z => (σ x)⁻¹ • z) (hσ x).symm).trans (inv_smul_smul (σ x) i)
        rw [hroot] at h
        exact h⟩
      have h := hf.2 (σ x) k
      change f ((σ x * ((σ x)⁻¹ * σ y)) • i) = f (σ x • i) at h
      simpa only [mul_inv_cancel_left, hσ] using h.symm
    refine ⟨d, hd, Subtype.ext ((MulAut.conj (σ y)).injective ?_)⟩
    change u d.val y = u g y
    calc
      u d.val y = u d.val x := (hconst x y hxyE (down d)).symm
      _ = u g x := congrArg (fun t : J => MulAut.conj (σ x) t.val) hd
      _ = u g y := by rw [hg, he]
  exact hg ▸ (show u g ∈ E from hD)



private abbrev SubgroupPairs (L : Subgroup A) :=
  {p : Subgroup A × (Subgroup A)ᵒᵈ // L ≤ OrderDual.ofDual p.2 ∧ OrderDual.ofDual p.2 ≤ p.1}

private noncomputable def invariantSubgroupPairOrderIso [Finite ι] [MulAction.IsPretransitive A ι]
    (i : ι) (hSimple : ∀ J : Subgroup A, MulAction.stabilizer A i ≤ J →
      IsSimpleGroup J ∧ ¬ IsMulCommutative J)
    (hRigid : ConjugationExtensionsRigid (MulAction.stabilizer A i)) :
    WithBot (SubgroupPairs (MulAction.stabilizer A i)) ≃o
      InvariantAbove (diagonalConjugationAction (ι := ι) (A := A)) ⊥ := by
  classical
  let L := MulAction.stabilizer A i
  let C := InvariantAbove (diagonalConjugationAction (ι := ι) (A := A)) ⊥
  let F : WithBot (SubgroupPairs L) → C := fun p =>
    match p with
    | none => ⟨⊥, bot_le, fun a f hf => by simpa only [Subgroup.mem_bot.mp hf, map_one] using hf⟩
    | some p => ⟨subgroupPairPower i p.val.1 (OrderDual.ofDual p.val.2), bot_le,
        subgroupPairPower_invariant i p.val.1 (OrderDual.ofDual p.val.2)⟩
  have hp (p : SubgroupPairs L) : L ≤ p.val.1 := p.property.1.trans p.property.2
  have hnon (p : SubgroupPairs L) : Nontrivial p.val.1 := (hSimple _ (hp p)).1.toNontrivial
  have hrel (p q : WithBot (SubgroupPairs L)) : F p ≤ F q ↔ p ≤ q := by
    cases p using WithBot.recBotCoe with
    | bot =>
      exact iff_of_true (show (⊥ : Subgroup (ι → A)) ≤ (F q).val from bot_le) bot_le
    | coe p =>
      cases q using WithBot.recBotCoe with
      | bot =>
        refine iff_of_false (fun h => ?_) (WithBot.not_coe_le_bot p)
        have hle : subgroupPairPower i p.val.1 (OrderDual.ofDual p.val.2) ≤ ⊥ := h
        have he : subgroupPairPower i p.val.1 (OrderDual.ofDual p.val.2) = ⊥ := bot_unique hle
        have hj := root_projection_subgroupPairPower i p.property.1 p.property.2
        rw [he] at hj
        have hbot : (coordEval (⊥ : Subgroup (ι → A)) i).range = ⊥ := by
          refine bot_unique fun a ha => Subgroup.mem_bot.mpr ?_
          obtain ⟨f, hf⟩ := ha
          exact hf.symm.trans (congrFun (Subgroup.mem_bot.mp f.property) i)
        exact (Subgroup.nontrivial_iff_ne_bot p.val.1).mp (hnon p) (hj.symm.trans hbot)
      | coe q =>
        let _ := hnon p
        let _ := hnon q
        rw [WithBot.coe_le_coe]
        exact subgroupPairPower_le_iff i p.property.1 p.property.2 q.property.1 q.property.2
  have hsurj : Function.Surjective F := by
    intro D
    let E := D.val
    let J := (coordEval E i).range
    have hE := D.property.2
    rcases root_projection_bot_or_contains_stabilizer E hE i (fun K hK => (hSimple K hK).1) with he | hJ
    · refine ⟨⊥, Subtype.ext (bot_unique ?_).symm⟩
      intro f hf
      apply Subgroup.mem_bot.mpr
      funext x
      obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i x
      have hm := (conjugated_mem_root_projection_iff E hE i a _).mpr ⟨⟨f, hf⟩, rfl⟩
      rw [he, Subgroup.mem_bot, ← map_one (MulAut.conj a⁻¹)] at hm
      exact (MulAut.conj a⁻¹).injective hm
    · let _ := (hSimple J hJ).1
      obtain ⟨hKJ, hEq⟩ := eq_subgroupPairPower_of_rigidity E hE i hJ (hSimple J hJ).2 hRigid
      let r := coordinateSetoid E
      let hr := invariant_coordinateSetoid diagonalConjugationAction diagonalConjugationAction_coordinate E hE
      let K := classStabilizer r hr i
      let p : SubgroupPairs L := ⟨(J, OrderDual.toDual K), stabilizer_le_classStabilizer r hr i, hKJ⟩
      exact ⟨↑p, Subtype.ext hEq.symm⟩
  exact ⟨Equiv.ofBijective F ⟨fun p q h => le_antisymm ((hrel p q).mp h.le) ((hrel q p).mp h.ge), hsurj⟩,
    fun {p q} => hrel p q⟩

private abbrev IntervalPairs (X : Type*) [LE X] := {p : X × Xᵒᵈ // OrderDual.ofDual p.2 ≤ p.1}

private def subgroupPairsOrderIso (L : Subgroup A) (X : Type*) [PartialOrder X]
    (e : Set.Icc L (⊤ : Subgroup A) ≃o X) : SubgroupPairs L ≃o IntervalPairs X where
  toFun p := ⟨(e ⟨p.val.1, p.property.1.trans p.property.2, le_top⟩,
    OrderDual.toDual (e ⟨OrderDual.ofDual p.val.2, p.property.1, le_top⟩)), e.le_iff_le.mpr p.property.2⟩
  invFun p := ⟨((e.symm p.val.1).val, OrderDual.toDual (e.symm (OrderDual.ofDual p.val.2)).val),
    (e.symm (OrderDual.ofDual p.val.2)).property.1, e.symm.le_iff_le.mpr p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (e.symm_apply_apply _)
    · exact congrArg (fun x : Set.Icc L (⊤ : Subgroup A) => OrderDual.toDual x.val) (e.symm_apply_apply _)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact e.apply_symm_apply _
    · exact congrArg OrderDual.toDual (e.apply_symm_apply _)
  map_rel_iff' {p q} := by
    constructor <;> intro h
    · exact ⟨e.le_iff_le.mp h.1, e.le_iff_le.mp h.2⟩
    · exact ⟨e.le_iff_le.mpr h.1, e.le_iff_le.mpr h.2⟩

private def withBotOrderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) : WithBot X ≃o WithBot Y where
  toEquiv := e.toEquiv.withBotCongr
  map_rel_iff' {p q} := by
    cases p using WithBot.recBotCoe <;> cases q using WithBot.recBotCoe <;>
      simp [Equiv.withBotCongr, e.le_iff_le]

private abbrev Diamond := Finset (Fin 2)
private abbrev DiamondPairs := WithBot (IntervalPairs Diamond)

private def diamondPairsFromFace (p : P4) : DiamondPairs :=
  if p = fullFace then ↑(⟨(Finset.univ, OrderDual.toDual ∅), Finset.empty_subset _⟩ : IntervalPairs Diamond)
  else if p = edgeFace 0 then ↑(⟨({0}, OrderDual.toDual ∅), Finset.empty_subset _⟩ : IntervalPairs Diamond)
  else if p = edgeFace 1 then ↑(⟨(Finset.univ, OrderDual.toDual {0}), Finset.subset_univ _⟩ : IntervalPairs Diamond)
  else if p = edgeFace 2 then ↑(⟨(Finset.univ, OrderDual.toDual {1}), Finset.subset_univ _⟩ : IntervalPairs Diamond)
  else if p = edgeFace 3 then ↑(⟨({1}, OrderDual.toDual ∅), Finset.empty_subset _⟩ : IntervalPairs Diamond)
  else if p = vertexFace 0 then ↑(⟨(∅, OrderDual.toDual ∅), le_rfl⟩ : IntervalPairs Diamond)
  else if p = vertexFace 1 then ↑(⟨({0}, OrderDual.toDual {0}), le_rfl⟩ : IntervalPairs Diamond)
  else if p = vertexFace 2 then ↑(⟨(Finset.univ, OrderDual.toDual Finset.univ), le_rfl⟩ : IntervalPairs Diamond)
  else if p = vertexFace 3 then ↑(⟨({1}, OrderDual.toDual {1}), le_rfl⟩ : IntervalPairs Diamond)
  else ⊥

private def faceFromDiamondPairs (p : DiamondPairs) : P4 :=
  match p with
  | none => emptyFace
  | some p =>
    let J := p.val.1
    let K := OrderDual.ofDual p.val.2
    if J = ∅ then vertexFace 0
    else if J = {0} then if K = ∅ then edgeFace 0 else vertexFace 1
    else if J = {1} then if K = ∅ then edgeFace 3 else vertexFace 3
    else if K = ∅ then fullFace
    else if K = {0} then edgeFace 1
    else if K = {1} then edgeFace 2
    else vertexFace 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private def diamondPairsOrderIso : P4 ≃o DiamondPairs where
  toFun := diamondPairsFromFace
  invFun := faceFromDiamondPairs
  left_inv := show ∀ p : P4, faceFromDiamondPairs (diamondPairsFromFace p) = p from by decide
  right_inv := show ∀ p : DiamondPairs, diamondPairsFromFace (faceFromDiamondPairs p) = p from by decide
  map_rel_iff' := fun {p q} => (show ∀ x y : P4,
    diamondPairsFromFace x ≤ diamondPairsFromFace y ↔ x ≤ y from by decide) p q

end RigidDiamondPairs

section RigidDiamondWitness

open SemidirectProduct

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-247916.lean#L112
private def semidirectOvergroupOrderIso {X A : Type*} [Group X] [Group A]
    (φ : A →* MulAut X) :
    Set.Icc (SemidirectProduct.inr (φ := φ)).range (⊤ : Subgroup (X ⋊[φ] A)) ≃o
      InvariantAbove φ ⊥ := by
  let C := (SemidirectProduct.inr (φ := φ)).range
  have hC {K : Subgroup (X ⋊[φ] A)} (h : C ≤ K) (a : A) :
      SemidirectProduct.inr (φ := φ) a ∈ K := h ⟨a, rfl⟩
  have recover {K : Subgroup (X ⋊[φ] A)} (h : C ≤ K) (x : X ⋊[φ] A) :
      x ∈ K ↔ SemidirectProduct.inl (φ := φ) x.left ∈ K := by
    constructor
    · intro hx
      have he : SemidirectProduct.inl (φ := φ) x.left = x * SemidirectProduct.inr x.right⁻¹ := by
        apply SemidirectProduct.ext <;> simp
      rw [he]
      exact K.mul_mem hx (hC h _)
    · intro hx
      rw [← SemidirectProduct.inl_left_mul_inr_right x]
      exact K.mul_mem hx (hC h _)
  let extend (J : InvariantAbove φ ⊥) : Subgroup (X ⋊[φ] A) :=
    { carrier := {g | g.left ∈ J.val}
      one_mem' := J.val.one_mem
      mul_mem' := fun {a b} ha hb => J.val.mul_mem ha (J.property.2 a.right hb)
      inv_mem' := fun {a} ha => J.property.2 a.right⁻¹ (J.val.inv_mem ha) }
  refine { toFun := fun K => ⟨K.val.comap SemidirectProduct.inl, bot_le, fun a x hx => ?_⟩
           invFun := fun J => ⟨extend J, by
             intro g hg
             obtain ⟨a, rfl⟩ := hg
             exact J.val.one_mem, le_top⟩
           left_inv := fun K => Subtype.ext (Subgroup.ext fun x => (recover K.property.1 x).symm)
           right_inv := fun J => Subtype.ext rfl
           map_rel_iff' := ?_ }
  · change SemidirectProduct.inl (φ := φ) (φ a x) ∈ K.val
    rw [SemidirectProduct.inl_aut]
    exact K.val.mul_mem (K.val.mul_mem (hC K.property.1 a) hx) (hC K.property.1 a⁻¹)
  · intro K M
    constructor
    · exact fun h x hx => (recover M.property.1 x).mpr (h ((recover K.property.1 x).mp hx))
    · exact fun h => Subgroup.comap_mono h

/-- A diamond of nonabelian simple subgroups with rigid conjugation extensions
produces a square interval in a finite semidirect product. -/
theorem exists_square_of_rigid_simple_diamond
    {A : Type} [Group A] [Finite A] (L : Subgroup A)
    (hDiamond : Nonempty (Set.Icc L (⊤ : Subgroup A) ≃o Finset (Fin 2)))
    (hSimple : ∀ J : Subgroup A, L ≤ J → IsSimpleGroup J ∧ ¬ IsMulCommutative J)
    (hRigid : ConjugationExtensionsRigid L) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o P4) := by
  let Ω := A ⧸ L
  let i : Ω := QuotientGroup.mk (1 : A)
  have hL : MulAction.stabilizer A i = L := MulAction.stabilizer_quotient L
  let φ : A →* MulAut (Ω → A) := diagonalConjugationAction
  let G := (Ω → A) ⋊[φ] A
  let _ : Finite G := Finite.of_equiv ((Ω → A) × A) SemidirectProduct.equivProd.symm
  obtain ⟨o⟩ := hDiamond
  let e := invariantSubgroupPairOrderIso i (hL.symm ▸ hSimple) (hL.symm ▸ hRigid)
  let d := withBotOrderIso (subgroupPairsOrderIso (MulAction.stabilizer A i) Diamond (hL.symm ▸ o))
  exact ⟨G, inferInstance, inferInstance, (SemidirectProduct.inr (φ := φ)).range,
    ⟨(semidirectOvergroupOrderIso φ).trans (e.symm.trans (d.trans diamondPairsOrderIso.symm))⟩⟩

end RigidDiamondWitness

section RigidDiamondCriterion

variable {A : Type*} [Group A]

/-- Conjugation is rigid if every homomorphism from an intermediate subgroup
into the ambient group which fixes the bottom subgroup is the inclusion. -/
theorem conjugationExtensionsRigid_of_hom_rigidity (L : Subgroup A)
    (hSimple : ∀ J : Subgroup A, L ≤ J → IsSimpleGroup J ∧ ¬ IsMulCommutative J)
    (hHom : ∀ (K : Subgroup A) (hLK : L ≤ K) (f : K →* A),
      (∀ l : L, f ⟨l.val, hLK l.property⟩ = l.val) → ∀ k : K, f k = k.val) :
    ConjugationExtensionsRigid L := by
  intro J K hLJ hLK χ hχ
  let _ := (hSimple J hLJ).1
  let _ := (hSimple K hLK).1
  let _ := (hSimple L le_rfl).1
  have hConj := conj_injective_of_nonabelian_simple (hSimple J hLJ).2
  let c : J ≃* (MulAut.conj (G := J)).range := MonoidHom.ofInjective hConj
  have hχL (l : L) : χ ⟨l.val, hLK l.property⟩ = MulAut.conj (⟨l.val, hLJ l.property⟩ : J) :=
    MulEquiv.ext fun x => Subtype.ext (hχ l x)
  let q := QuotientGroup.mk' (MulAut.conj (G := J)).range
  let g := q.comp χ
  have hker : g.ker ≠ ⊥ := by
    obtain ⟨l, hl⟩ := exists_ne (1 : L)
    let l' : K := ⟨l.val, hLK l.property⟩
    have hm : l' ∈ g.ker := by
      apply MonoidHom.mem_ker.mpr
      change q (χ l') = 1
      rw [show χ l' = MulAut.conj (⟨l.val, hLJ l.property⟩ : J) from hχL l]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    intro he
    rw [he, Subgroup.mem_bot] at hm
    exact hl (Subtype.ext (congrArg (fun k : K => k.val) hm))
  have htop : g.ker = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left hker
  let b := c.symm.toMonoidHom.comp (χ.codRestrict (MulAut.conj (G := J)).range fun k => by
    apply (QuotientGroup.eq_one_iff _).mp
    change g k = 1
    exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top k))
  have hb (k : K) : MulAut.conj (b k) = χ k :=
    congrArg Subtype.val (c.apply_symm_apply ((χ.codRestrict _ _) k))
  have hfix (l : L) : (J.subtype.comp b) ⟨l.val, hLK l.property⟩ = l.val := by
    have he := hConj ((hb ⟨l.val, hLK l.property⟩).trans (hχL l))
    exact congrArg Subtype.val he
  have h := hHom K hLK (J.subtype.comp b) hfix
  have hbval (k : K) : (b k).val = k.val := h k
  refine ⟨?_, fun k x => ?_⟩
  · intro k hk
    let k' : K := ⟨k, hk⟩
    have he : (b k').val = k := hbval k'
    rw [← he]
    exact (b k').property
  · rw [← hb]
    change (b k).val * x.val * (b k).val⁻¹ = MulAut.conj k.val x.val
    rw [hbval, MulAut.conj_apply]

/-- A homomorphism on a subgroup generated over `L` fixes a generator `x`
if the intersection `L ∩ x⁻¹ L x` has trivial centralizer in the ambient group. -/
theorem hom_eq_inclusion_of_trivial_centralizers {L K : Subgroup A} (hLK : L ≤ K)
    (S : Set K) (hS : Subgroup.closure ((L.subgroupOf K : Set K) ∪ S) = ⊤)
    (hCentralizer : ∀ x : K, x ∈ S →
      Subgroup.centralizer ({l : A | l ∈ L ∧ x.val * l * x.val⁻¹ ∈ L} : Set A) = ⊥)
    (f : K →* A) (hL : ∀ l : L, f ⟨l.val, hLK l.property⟩ = l.val) :
    f = K.subtype := by
  apply MonoidHom.eq_of_eqOn_dense hS
  rintro x (hx | hx)
  · exact hL ⟨x.val, hx⟩
  have hc : x.val⁻¹ * f x ∈ Subgroup.centralizer ({l : A | l ∈ L ∧ x.val * l * x.val⁻¹ ∈ L} : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro l ⟨hl, hxl⟩
    let l' : K := ⟨l, hLK hl⟩
    have hl' : f l' = l := hL ⟨l, hl⟩
    have he := hL ⟨x.val * l * x.val⁻¹, hxl⟩
    change f (x * l' * x⁻¹) = _ at he
    rw [map_mul, map_mul, map_inv, hl'] at he
    have hf : f x * l = x.val * l * x.val⁻¹ * f x :=
      (mul_inv_eq_iff_eq_mul.mp he)
    calc
      l * (x.val⁻¹ * f x) = x.val⁻¹ * (x.val * l * x.val⁻¹ * f x) := by group
      _ = (x.val⁻¹ * f x) * l := by rw [← hf, mul_assoc]
  rw [hCentralizer x hx, Subgroup.mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

end RigidDiamondCriterion

section SimpleDiamondFromBottom

variable {A : Type*} [Group A]

private theorem eq_bot_of_rigid_and_complement {L K : Subgroup A} (hLK : L ≤ K)
    (hHom : ∀ (f : K →* A), (∀ l : L, f ⟨l.val, hLK l.property⟩ = l.val) →
      ∀ k : K, f k = k.val)
    (N : Subgroup K) [N.Normal] (hinf : N ⊓ L.subgroupOf K = ⊥)
    (hsup : N ⊔ L.subgroupOf K = ⊤) : N = ⊥ := by
  let L' := L.subgroupOf K
  let q := QuotientGroup.mk' N
  let u := q.comp L'.subtype
  have hInj : Function.Injective u := by
    apply (MonoidHom.ker_eq_bot_iff u).mp
    refine bot_unique fun x hx => ?_
    have he : x.val ∈ N := (QuotientGroup.eq_one_iff (N := N) x.val).mp (MonoidHom.mem_ker.mp hx)
    have hn : x.val ∈ N ⊓ L' := ⟨he, x.property⟩
    rw [hinf, Subgroup.mem_bot] at hn
    exact Subgroup.mem_bot.mpr (Subtype.ext hn)
  have hSurj : Function.Surjective u := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hx : x ∈ N ⊔ L' := hsup.symm ▸ Subgroup.mem_top x
    obtain ⟨n, hn, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    refine ⟨⟨l, hl⟩, ?_⟩
    change q l = q (n * l)
    have hn' : q n = 1 := (QuotientGroup.eq_one_iff (N := N) n).mpr hn
    rw [map_mul, hn', one_mul]
  let e := MulEquiv.ofBijective u ⟨hInj, hSurj⟩
  let f := (K.subtype.comp L'.subtype).comp (e.symm.toMonoidHom.comp q)
  have hfix (l : L) : f ⟨l.val, hLK l.property⟩ = l.val := by
    let t : L' := ⟨⟨l.val, hLK l.property⟩, l.property⟩
    change (e.symm (e t)).val.val = l.val
    rw [e.symm_apply_apply]
  refine bot_unique fun x hx => Subgroup.mem_bot.mpr (Subtype.ext ?_)
  have hx₁ : q x = 1 := (QuotientGroup.eq_one_iff (N := N) x).mpr hx
  have he := (hHom f hfix x).symm
  change x.val = (e.symm (q x)).val.val at he
  rw [hx₁, map_one] at he
  exact he

private theorem subgroupOf_normal_eq_bot_or_le {L K : Subgroup A} (hLK : L ≤ K)
    [IsSimpleGroup L] (N : Subgroup K) [N.Normal] :
    N ⊓ L.subgroupOf K = ⊥ ∨ L.subgroupOf K ≤ N := by
  let L' := L.subgroupOf K
  let e : L ≃* L' := Subgroup.subgroupOfEquivOfLe hLK |>.symm
  let _ : IsSimpleGroup L' := e.symm.isSimpleGroup
  let S := N.comap L'.subtype
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S inferInstance with h | h
  · refine Or.inl (bot_unique fun x hx => Subgroup.mem_bot.mpr ?_)
    have he : (⟨x, hx.2⟩ : L') ∈ S := hx.1
    rw [h, Subgroup.mem_bot] at he
    exact congrArg (fun t : L' => t.val) he
  · exact Or.inr (Subgroup.subgroupOf_eq_top.mp h)

private theorem isSimpleGroup_of_rigid_cover {L K : Subgroup A} (hLK : L < K)
    [IsSimpleGroup L] (hNN : ¬ (L.subgroupOf K).Normal)
    (hCover : ∀ R : Subgroup A, L ≤ R → R ≤ K → R = L ∨ R = K)
    (hHom : ∀ (f : K →* A), (∀ l : L, f ⟨l.val, hLK.le l.property⟩ = l.val) →
      ∀ k : K, f k = k.val) : IsSimpleGroup K := by
  let L' := L.subgroupOf K
  have hL (R : Subgroup K) (h : L' ≤ R) : R = L' ∨ R = ⊤ := by
    have he := Subgroup.map_subgroupOf_eq_of_le hLK.le
    have h' := Subgroup.map_mono (f := K.subtype) h
    rw [he] at h'
    rcases hCover (R.map K.subtype) h' (Subgroup.map_subtype_le R) with h₁ | h₂
    · exact Or.inl (Subgroup.map_subtype_inj.mp (h₁.trans he.symm))
    · apply Or.inr
      apply Subgroup.map_subtype_inj.mp
      rw [h₂, ← MonoidHom.range_eq_map, K.range_subtype]
  let _ : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr (ne_of_gt (bot_le.trans_lt hLK))
  refine ⟨fun N hN => ?_⟩
  rcases subgroupOf_normal_eq_bot_or_le hLK.le N with hinf | hle
  · by_cases hN₀ : N = ⊥
    · exact Or.inl hN₀
    have hsup : N ⊔ L' = ⊤ := (hL _ le_sup_right).resolve_left fun h => hN₀
      (bot_unique (by
        rw [← hinf]
        refine le_inf le_rfl ?_
        exact (show N ≤ N ⊔ L' from le_sup_left).trans_eq h))
    exact Or.inl (eq_bot_of_rigid_and_complement hLK.le hHom N hinf hsup)
  · exact Or.inr ((hL N hle).resolve_left fun h => hNN (show L'.Normal from h ▸ hN))

/-- For a rigid diamond, simplicity of the bottom subgroup suffices once it is
nonnormal in both intermediate subgroups. -/
theorem simple_overgroups_of_rigid_diamond (L B C : Subgroup A) [IsSimpleGroup L]
    (hLB : L < B) (hLC : L < C) (hBC : ¬ B ≤ C) (hCB : ¬ C ≤ B)
    (hInf : B ⊓ C = L)
    (hCases : ∀ K : Subgroup A, L ≤ K → K = L ∨ K = B ∨ K = C ∨ K = ⊤)
    (hB : ¬ (L.subgroupOf B).Normal) (hC : ¬ (L.subgroupOf C).Normal)
    (hHom : ∀ (K : Subgroup A) (hLK : L ≤ K) (f : K →* A),
      (∀ l : L, f ⟨l.val, hLK l.property⟩ = l.val) → ∀ k : K, f k = k.val) :
    ∀ K : Subgroup A, L ≤ K → IsSimpleGroup K := by
  have hTopB : B ≠ ⊤ := fun h => hCB (h ▸ le_top)
  have hTopC : C ≠ ⊤ := fun h => hBC (h ▸ le_top)
  let _ : IsSimpleGroup B := isSimpleGroup_of_rigid_cover hLB hB
    (fun R hLR hRB => by
      rcases hCases R hLR with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hCB hRB).elim
      · exact (hTopB (top_unique hRB)).elim) (hHom B hLB.le)
  let _ : IsSimpleGroup C := isSimpleGroup_of_rigid_cover hLC hC
    (fun R hLR hRC => by
      rcases hCases R hLR with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hBC hRC).elim
      · exact Or.inr rfl
      · exact (hTopC (top_unique hRC)).elim) (hHom C hLC.le)
  have hNoNormal (N : Subgroup A) [N.Normal] (h : L ≤ N) : N = ⊤ := by
    rcases hCases N h with rfl | rfl | rfl | rfl
    · exact (hB inferInstance).elim
    · have he : N.subgroupOf C = L.subgroupOf C := by rw [← hInf]; ext x; exact ⟨fun h => ⟨h, x.property⟩, And.left⟩
      exact (hC (he ▸ (inferInstance : (N.subgroupOf C).Normal))).elim
    · have he : N.subgroupOf B = L.subgroupOf B := by rw [← hInf]; ext x; exact ⟨fun h => ⟨x.property, h⟩, And.right⟩
      exact (hB (he ▸ (inferInstance : (N.subgroupOf B).Normal))).elim
    · rfl
  have hA : IsSimpleGroup A := by
    let _ : Nontrivial A := L.subtype_injective.nontrivial
    refine ⟨fun N hN => ?_⟩
    by_cases hL : L ≤ N
    · exact Or.inr (hNoNormal N hL)
    have hDisjoint (K : Subgroup A) [IsSimpleGroup K] (hK : L ≤ K) : N ⊓ K = ⊥ := by
      have he := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf K) inferInstance).resolve_right
        (fun he => hL (hK.trans (Subgroup.subgroupOf_eq_top.mp he)))
      refine bot_unique fun x hx => Subgroup.mem_bot.mpr ?_
      have h : (⟨x, hx.2⟩ : K) ∈ N.subgroupOf K := hx.1
      rw [he, Subgroup.mem_bot] at h
      exact congrArg (fun t : K => t.val) h
    by_cases hN₀ : N = ⊥
    · exact Or.inl hN₀
    have hs : N ⊔ L = ⊤ := by
      rcases hCases (N ⊔ L) le_sup_right with h | h | h | h
      · exact (hN₀ (bot_unique (by rw [← hDisjoint L le_rfl]; exact le_inf le_rfl (h ▸ le_sup_left)))).elim
      · exact (hN₀ (bot_unique (by rw [← hDisjoint B hLB.le]; exact le_inf le_rfl (h ▸ le_sup_left)))).elim
      · exact (hN₀ (bot_unique (by rw [← hDisjoint C hLC.le]; exact le_inf le_rfl (h ▸ le_sup_left)))).elim
      · exact h
    let top := (⊤ : Subgroup A)
    let e := Subgroup.topEquiv (G := A)
    let M := N.comap e.toMonoidHom
    have hi : M ⊓ L.subgroupOf top = ⊥ := by
      change N.comap e.toMonoidHom ⊓ L.comap e.toMonoidHom = ⊥
      rw [← Subgroup.comap_inf, hDisjoint L le_rfl]
      exact e.toMonoidHom.ker_eq_bot e.injective
    have hs' : M ⊔ L.subgroupOf top = ⊤ := by
      change N.comap e.toMonoidHom ⊔ L.comap e.toMonoidHom = ⊤
      rw [Subgroup.comap_sup_eq e.toMonoidHom N L e.surjective, hs, Subgroup.comap_top]
    have hM := eq_bot_of_rigid_and_complement (L := L) (K := top) le_top (hHom top le_top) M hi hs'
    refine Or.inl (bot_unique fun x hx => ?_)
    have he : e.symm x ∈ M := by change e (e.symm x) ∈ N; simpa only [e.apply_symm_apply] using hx
    rw [hM, Subgroup.mem_bot] at he
    have : e (e.symm x) = e 1 := congrArg e he
    exact Subgroup.mem_bot.mpr (by simpa only [e.apply_symm_apply, map_one] using this)
  intro K hK
  rcases hCases K hK with rfl | rfl | rfl | rfl
  · infer_instance
  · infer_instance
  · infer_instance
  · exact (Subgroup.topEquiv (G := A)).isSimpleGroup

end SimpleDiamondFromBottom

section SchreierCertificate

variable {A I : Type*} [Group A]

/-- A list of right coset representatives covers the subgroup generated by `S`
if the covered set contains one and is closed under right multiplication by
all the generators and their inverses. -/
theorem mem_right_coset_of_schreier_certificate (L : Subgroup A) (r : I → A)
    (S : Set A) (h₁ : ∃ i, r i = 1)
    (hStep : ∀ i s, s ∈ S ∨ s⁻¹ ∈ S → ∃ (j : I) (l : L), r i * s = l.val * r j)
    {x : A} (hx : x ∈ Subgroup.closure S) : ∃ (i : I) (l : L), x = l.val * r i := by
  let P (x : A) : Prop := ∃ (i : I) (l : L), x = l.val * r i
  have hMove (s : A) (hs : s ∈ S ∨ s⁻¹ ∈ S) {x : A} (hx : P x) : P (x * s) := by
    obtain ⟨i, l, rfl⟩ := hx
    obtain ⟨j, m, hm⟩ := hStep i s hs
    exact ⟨j, l * m, by rw [mul_assoc, hm]; exact (mul_assoc _ _ _).symm⟩
  let T : Subgroup A :=
    { carrier := {g | ∀ y, P y ↔ P (y * g)}
      one_mem' := fun y => by rw [mul_one]
      mul_mem' := fun {g h} hg hh y => by
        rw [← mul_assoc]
        exact (hg y).trans (hh (y * g))
      inv_mem' := fun {g} hg y => by
        have hy := (hg (y * g⁻¹)).symm
        rwa [mul_assoc, inv_mul_cancel, mul_one] at hy }
  have hT : Subgroup.closure S ≤ T := (Subgroup.closure_le T).2 fun s hs y => by
    refine ⟨hMove s (Or.inl hs), fun h => ?_⟩
    have he := hMove s⁻¹ (Or.inr (by simpa only [inv_inv] using hs)) h
    rwa [mul_assoc, mul_inv_cancel, mul_one] at he
  obtain ⟨i, hi⟩ := h₁
  have h : ∀ y, P y ↔ P (y * x) := hT hx
  have hp := (h 1).mp ⟨i, 1, by rw [hi]; exact (one_mul 1).symm⟩
  rwa [one_mul] at hp

end SchreierCertificate

namespace M12Witness

private abbrev Perm12 := Equiv.Perm (Fin 12)

private def a : Perm12 := ⟨![6, 1, 2, 3, 4, 7, 0, 5, 9, 8, 11, 10],
  ![6, 1, 2, 3, 4, 7, 0, 5, 9, 8, 11, 10], by decide, by decide⟩

private def b : Perm12 := ⟨![1, 9, 5, 3, 0, 6, 4, 11, 10, 7, 2, 8],
  ![4, 0, 10, 3, 6, 2, 5, 9, 11, 1, 8, 7], by decide, by decide⟩

private def u : Perm12 := ⟨![0, 1, 2, 3, 5, 6, 10, 9, 11, 8, 4, 7],
  ![0, 1, 2, 3, 10, 4, 5, 11, 9, 7, 6, 8], by decide, by decide⟩

private def v : Perm12 := ⟨![3, 8, 0, 5, 9, 6, 2, 7, 4, 10, 1, 11],
  ![2, 10, 6, 0, 8, 3, 5, 7, 1, 4, 9, 11], by decide, by decide⟩

private def generators : Fin 8 → Perm12 := ![a, b, u, v, a⁻¹, b⁻¹, u⁻¹, v⁻¹]

private def word : List (Fin 8) → Perm12
  | [] => 1
  | x :: xs => generators x * word xs

private def low : Subgroup Perm12 := Subgroup.closure {a, b}

private def ambient : Subgroup Perm12 := Subgroup.closure ({a, b, u, v} : Set Perm12)

private def allowedLowLetter (i : Fin 8) : Prop := i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5

private instance (i : Fin 8) : Decidable (allowedLowLetter i) :=
  inferInstanceAs (Decidable (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5))

private theorem a_mem : a ∈ low := Subgroup.subset_closure (by simp)
private theorem b_mem : b ∈ low := Subgroup.subset_closure (by simp)

private theorem low_word_mem (w : List (Fin 8)) (hw : ∀ i ∈ w, allowedLowLetter i) :
    word w ∈ low := by
  induction w with
  | nil => exact low.one_mem
  | cons i w ih =>
    have hi := hw i List.mem_cons_self
    have hm : generators i ∈ low := by
      rcases hi with rfl | rfl | rfl | rfl
      · exact a_mem
      · exact b_mem
      · exact low.inv_mem a_mem
      · exact low.inv_mem b_mem
    exact low.mul_mem hm (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)))

private def uWords : Fin 6 → List (Fin 8) :=
  ![[0], [5, 0, 1, 0, 5, 0, 1], [1, 1, 0, 5, 5], [1, 0, 1, 0, 5, 0, 5], [0, 1, 1, 0, 5, 5, 0], [0, 1, 0, 1]]

private def uConjugateWords : Fin 6 → List (Fin 8) :=
  ![[0, 1, 0, 5, 5, 5], [0, 1, 0, 5, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1], [5, 0, 5, 0, 1, 0, 1], [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1, 1, 0]]

private theorem uTests (i : Fin 6) :
    word (uWords i) ∈ low ∧ u * word (uWords i) * u⁻¹ ∈ low := by
  have hl : ∀ j : Fin 6, ∀ l ∈ uWords j, allowedLowLetter l := by decide
  have hc : ∀ j : Fin 6, ∀ l ∈ uConjugateWords j, allowedLowLetter l := by decide
  have he : ∀ j : Fin 6, u * word (uWords j) * u⁻¹ = word (uConjugateWords j) := by decide
  exact ⟨low_word_mem _ (hl i), he i ▸ low_word_mem _ (hc i)⟩

private def vWords : Fin 6 → List (Fin 8) :=
  ![[1, 0, 5], [5, 0, 1], [0, 5, 0, 1, 0, 1, 0, 5], [0, 5, 0, 1, 0], [0, 1, 1, 0, 5, 5, 0], [1, 1, 1, 1, 0, 5, 5, 5, 5]]

private def vConjugateWords : Fin 6 → List (Fin 8) :=
  ![[0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0], [0, 1, 0, 5, 5, 5], [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1], [0, 5, 0, 5, 0, 5], [1, 0, 5, 0, 5, 0, 5, 5], [5, 0, 5, 0, 1, 0, 1]]

private theorem vTests (i : Fin 6) :
    word (vWords i) ∈ low ∧ v * word (vWords i) * v⁻¹ ∈ low := by
  have hl : ∀ j : Fin 6, ∀ l ∈ vWords j, allowedLowLetter l := by decide
  have hc : ∀ j : Fin 6, ∀ l ∈ vConjugateWords j, allowedLowLetter l := by decide
  have he : ∀ j : Fin 6, v * word (vWords j) * v⁻¹ = word (vConjugateWords j) := by decide
  exact ⟨low_word_mem _ (hl i), he i ▸ low_word_mem _ (hc i)⟩

private theorem commutes_apply_fixed_iff (p q : Perm12) (h : q * p = p * q) (i : Fin 12) :
    q i = i ↔ q (p i) = p i := by
  have he := congrArg (fun f : Perm12 => f i) h
  change q (p i) = p (q i) at he
  rw [he, p.injective.eq_iff]

private theorem centralizer_alternating_of_u :
    Subgroup.centralizer {l : Perm12 | l ∈ low ∧ u * l * u⁻¹ ∈ low} ⊓
      alternatingGroup (Fin 12) = ⊥ := by
  have hTest : ∀ i j : Fin 12,
      (∀ k : Fin 6, word (uWords k) i = i ↔ word (uWords k) j = j) → i = j := by decide
  refine bot_unique fun p hp => Subgroup.mem_bot.mpr (Equiv.ext fun i => ?_)
  exact (hTest i (p i) (fun k => commutes_apply_fixed_iff p (word (uWords k))
    (Subgroup.mem_centralizer_iff.mp hp.1 _ (uTests k)) i)).symm

private theorem centralizer_alternating_of_v :
    Subgroup.centralizer {l : Perm12 | l ∈ low ∧ v * l * v⁻¹ ∈ low} ⊓
      alternatingGroup (Fin 12) = ⊥ := by
  have hTest : ∀ i j : Fin 12,
      (∀ k : Fin 6, word (vWords k) i = i ↔ word (vWords k) j = j) →
        i = j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by decide
  refine bot_unique fun p hp => Subgroup.mem_bot.mpr ?_
  have h (i : Fin 12) := hTest i (p i) (fun k => commutes_apply_fixed_iff p (word (vWords k))
    (Subgroup.mem_centralizer_iff.mp hp.1 _ (vTests k)) i)
  have hfix (i : Fin 12) (h0 : i ≠ 0) (h3 : i ≠ 3) : p i = i := by
    rcases h i with he | he | he
    · exact he.symm
    · exact (h0 he.1).elim
    · exact (h3 he.1).elim
  by_cases h0 : p 0 = 0
  · have h3 : p 3 = 3 := by
      rcases h 3 with he | he | he
      · exact he.symm
      · exact (by decide : (3 : Fin 12) ≠ 0) he.1 |>.elim
      · exact (by decide : (3 : Fin 12) ≠ 0) (p.injective (he.2.trans h0.symm)) |>.elim
    apply Equiv.ext
    intro i
    change p i = i
    by_cases hi₀ : i = 0
    · simpa only [hi₀] using h0
    by_cases hi₃ : i = 3
    · simpa only [hi₃] using h3
    exact hfix i hi₀ hi₃
  · have hv0 : p 0 = 3 := by
      rcases h 0 with he | he | he
      · exact (h0 he.symm).elim
      · exact he.2
      · exact (by decide : (0 : Fin 12) ≠ 3) he.1 |>.elim
    have hv3 : p 3 = 0 := by
      rcases h 3 with he | he | he
      · exact (by decide : (3 : Fin 12) ≠ 0) (p.injective (he.symm.trans hv0.symm)) |>.elim
      · exact (by decide : (3 : Fin 12) ≠ 0) he.1 |>.elim
      · exact he.2
    have he : p = Equiv.swap 0 3 := by
      apply Equiv.ext
      intro i
      by_cases hi₀ : i = 0
      · subst i
        rw [hv0, Equiv.swap_apply_left]
      by_cases hi₃ : i = 3
      · subst i
        rw [hv3, Equiv.swap_apply_right]
      rw [hfix i hi₀ hi₃, Equiv.swap_apply_of_ne_of_ne hi₀ hi₃]
    have hs : Equiv.Perm.sign p = 1 := hp.2
    rw [he, Equiv.Perm.sign_swap (by decide : (0 : Fin 12) ≠ 3)] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs |>.elim

-- Schreier representatives of the right cosets of low and the corresponding
-- multiplication and double coset certificates.
private def rightCosetWords : Fin 12 → Fin 12 → List (Fin 8) :=
![
  ![[], [2], [3], [6], [7], [2, 1], [2, 2], [2, 3], [2, 5], [2, 7], [3, 0], [3, 1]],
  ![[3, 2], [3, 3], [3, 5], [3, 6], [6, 0], [6, 1], [6, 3], [6, 5], [6, 7], [7, 0], [7, 2], [7, 6]],
  ![[2, 1, 1], [2, 1, 6], [2, 1, 7], [2, 2, 3], [2, 2, 5], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 5], [2, 5, 3], [2, 5, 7]],
  ![[2, 7, 0], [2, 7, 2], [2, 7, 5], [2, 7, 6], [2, 7, 7], [3, 0, 2], [3, 0, 6], [3, 1, 2], [3, 1, 3], [3, 1, 7], [3, 2, 0], [3, 2, 3]],
  ![[3, 2, 5], [3, 3, 1], [3, 3, 2], [3, 3, 6], [3, 5, 2], [3, 5, 6], [3, 6, 0], [3, 6, 1], [3, 6, 3], [3, 6, 5], [6, 1, 3], [6, 1, 7]],
  ![[6, 3, 0], [6, 3, 1], [6, 3, 3], [6, 3, 5], [6, 5, 3], [6, 5, 7], [6, 7, 0], [6, 7, 1], [6, 7, 6], [6, 7, 7], [7, 0, 2], [7, 0, 5]],
  ![[7, 0, 6], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 5], [7, 2, 7], [7, 6, 1], [7, 6, 3], [7, 6, 5], [7, 6, 7], [2, 1, 1, 3], [2, 1, 1, 7]],
  ![[2, 1, 7, 0], [2, 1, 7, 2], [2, 1, 7, 5], [2, 2, 3, 1], [2, 2, 3, 3], [2, 2, 3, 5], [2, 2, 7, 0], [2, 2, 7, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 1, 7], [2, 3, 2, 1]],
  ![[2, 3, 2, 5], [2, 3, 5, 6], [2, 3, 5, 7], [2, 5, 7, 0], [2, 5, 7, 2], [2, 7, 0, 1], [2, 7, 0, 2], [2, 7, 0, 3], [2, 7, 0, 5], [2, 7, 0, 6], [2, 7, 0, 7], [2, 7, 2, 2]],
  ![[2, 7, 2, 3], [2, 7, 2, 7], [2, 7, 5, 6], [2, 7, 6, 5], [2, 7, 7, 6], [3, 0, 2, 0], [3, 0, 6, 0], [3, 0, 6, 1], [3, 1, 2, 1], [3, 1, 3, 2], [3, 2, 0, 7], [3, 2, 3, 1]],
  ![[3, 2, 5, 2], [3, 2, 5, 7], [3, 5, 2, 2], [3, 5, 2, 3], [3, 5, 2, 7], [3, 5, 6, 5], [3, 6, 0, 6], [6, 1, 7, 0], [6, 3, 1, 2], [6, 3, 1, 7], [6, 3, 5, 7], [6, 5, 7, 0]],
  ![[6, 7, 0, 2], [6, 7, 0, 5], [6, 7, 0, 6], [7, 0, 2, 7], [7, 0, 5, 2], [7, 2, 2, 0], [7, 2, 7, 5], [2, 1, 7, 0, 2], [2, 1, 7, 2, 3], [2, 2, 3, 5, 5], [2, 7, 0, 2, 3], [2, 7, 0, 3, 2]]
]

private def rightCosetSteps : Fin 12 → Fin 12 → Fin 8 → Fin 144 × List (Fin 8) :=
![
  ![![(0, [0]), (0, [1]), (1, []), (2, []), (0, [0]), (0, [5]), (3, []), (4, [])], ![(1, [0, 1, 0, 5, 5, 5]), (5, []), (6, []), (7, []), (1, [0, 1, 0, 5, 5, 5]), (8, []), (0, []), (9, [])], ![(10, []), (11, []), (12, []), (13, []), (10, []), (14, []), (15, []), (0, [])], ![(16, []), (17, []), (0, []), (18, []), (16, []), (19, []), (6, []), (20, [])], ![(21, []), (13, [0, 5, 0, 5, 0]), (22, []), (0, []), (21, []), (10, [5, 5, 0, 5, 0, 5, 5, 5, 5]), (23, []), (10, [1, 0, 5, 5, 5, 5])], ![(8, [1, 1, 0, 5, 5, 0, 1, 0]), (24, []), (17, [0, 5, 0, 1, 1, 0, 5, 0, 5]), (15, [1, 1, 1, 0, 1, 0, 5]), (8, [1, 1, 0, 5, 5, 0, 1, 0]), (1, []), (25, []), (26, [])], ![(19, [5, 0, 5, 0, 5, 5, 5, 5, 5, 0]), (8, [1, 1, 0, 5, 5, 5, 5, 0]), (3, []), (27, []), (19, [5, 0, 5, 0, 5, 5, 5, 5, 5, 0]), (28, []), (1, []), (29, [])], ![(23, [0]), (30, []), (31, []), (32, []), (23, [0]), (33, []), (31, [0, 5, 0, 1, 0]), (1, [])], ![(5, [0, 5, 0, 1, 1, 0, 5, 5]), (1, []), (24, [5, 5, 5, 5, 5, 0]), (34, []), (5, [0, 5, 0, 1, 1, 0, 5, 5]), (6, [0, 1, 1, 1, 1, 0, 5, 5]), (24, [0, 5, 5, 5, 0, 5]), (35, [])], ![(36, []), (32, [0, 5, 5, 5, 5, 0, 5]), (37, []), (1, []), (36, []), (38, []), (39, []), (40, [])], ![(2, []), (4, [1, 1, 1, 1, 0, 1, 0, 1, 1]), (41, []), (4, [1, 1, 1, 1, 0, 5]), (2, []), (11, [0, 5, 0, 1, 1, 0, 5, 0, 5]), (42, []), (13, [1, 1, 1, 1, 0, 5])], ![(11, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (10, [0, 1, 1, 0, 5, 0, 5, 5, 5]), (43, []), (44, []), (11, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (2, []), (29, [5, 0, 1, 0, 1, 0]), (45, [])]],
  ![![(46, []), (37, [0, 5, 0, 1, 0, 1, 1, 1, 0, 5]), (18, [1, 0, 5, 5, 0, 1]), (47, []), (46, []), (48, []), (2, []), (25, [5, 0, 1, 0, 5, 0, 5, 5])], ![(13, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (49, []), (50, []), (10, [1, 0, 5, 5, 5, 5]), (13, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (4, [0, 1, 0, 1, 0]), (51, []), (2, [])], ![(14, [0, 1, 0, 5, 5, 5]), (2, []), (52, []), (49, [5, 0, 1, 0]), (14, [0, 1, 0, 5, 5, 5]), (45, [1, 1, 0, 1, 0, 1, 1, 1]), (53, []), (44, [0, 5, 5, 0])], ![(54, []), (55, []), (2, []), (56, []), (54, []), (57, []), (18, [1, 0, 5, 5, 0, 1]), (5, [1, 0, 5, 0, 5, 5, 5])], ![(3, []), (28, [5, 0, 5, 0, 1, 0, 5]), (19, [5, 0, 1, 1, 1, 1, 1]), (31, [0, 5, 0, 1, 0, 1, 1, 1, 1, 0]), (3, []), (17, [5, 0, 1, 0, 5, 0, 1, 0]), (19, [5, 0, 1, 1, 1, 1, 0, 1]), (41, [])], ![(25, [1, 1, 1, 0, 5, 5, 5, 5, 0]), (16, [0, 5, 0, 1, 0, 5, 0, 1]), (28, [0, 5, 0, 1, 0, 5, 0, 5, 5]), (58, []), (25, [1, 1, 1, 0, 5, 5, 5, 5, 0]), (3, []), (5, [0, 1, 1, 0, 5, 0, 5, 5, 5]), (59, [])], ![(60, []), (61, []), (15, [5, 0, 1, 1, 0, 5]), (62, []), (60, []), (63, []), (12, [5, 0, 1, 1, 0, 5]), (3, [])], ![(6, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1]), (3, []), (16, [5, 0, 5, 5, 5, 5, 0, 1]), (64, []), (6, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1]), (25, [1, 1, 1, 1, 0, 1, 0, 1]), (16, [5, 5, 5, 5, 5, 0, 1]), (65, [])], ![(66, []), (67, []), (55, [5, 5, 0, 5, 0, 5, 5, 5, 5]), (3, []), (66, []), (46, [0, 5, 0, 5, 0, 1]), (68, []), (69, [])], ![(4, []), (45, [0, 1, 0, 1, 0, 5, 5, 0, 1, 1]), (70, []), (21, [1, 0, 5, 5, 5, 5, 0]), (4, []), (71, []), (72, []), (21, [0, 1, 1, 1, 1, 0, 5])], ![(22, [5, 0, 1]), (73, []), (74, []), (75, []), (22, [5, 0, 1]), (76, []), (4, []), (77, [])], ![(7, [0]), (78, []), (4, []), (79, []), (7, [0]), (80, []), (74, []), (81, [])]],
  ![![(24, [1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]), (25, [0, 1, 0, 1, 1, 1, 1, 1, 0]), (8, [1, 0, 1, 1, 1, 0]), (82, []), (24, [1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]), (5, []), (8, [0, 1, 1, 1, 1, 1]), (83, [])], ![(17, [0, 1, 1, 1, 1, 0, 5, 5, 5]), (19, [5, 0, 5, 0, 5, 5, 5, 5]), (5, []), (12, [1, 1, 0, 1, 0, 5, 0, 1]), (17, [0, 1, 1, 1, 1, 0, 5, 5, 5]), (24, [0, 5, 5, 5, 5, 5, 0, 5, 0]), (28, [1, 1, 1, 1, 1, 0, 5, 5]), (78, [5, 0, 1, 1, 0, 5, 5, 5])], ![(84, []), (50, [1, 0, 5, 0, 5, 0]), (85, []), (5, []), (84, []), (86, []), (38, [0, 5, 5, 5, 5, 0, 1, 1]), (39, [0, 5, 0, 1, 0, 5, 0, 1, 0])], ![(39, [0, 1, 0, 5, 5, 5]), (87, []), (58, [5, 0, 5, 5, 5, 5, 0, 1]), (88, []), (39, [0, 1, 0, 5, 5, 5]), (89, []), (64, [0, 1, 1, 0, 5, 0, 5, 5, 5]), (6, [])], ![(28, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]), (6, []), (25, [0, 5, 5, 0, 1, 1, 1, 1]), (76, [5, 0, 1, 1, 1, 1, 0, 5]), (28, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]), (16, [1, 0, 5, 0, 1, 0, 1]), (17, [0, 5, 0, 1, 0, 5, 0, 5, 5]), (79, [0, 5, 5, 0, 1, 0, 1])], ![(90, []), (91, []), (11, [0, 5, 0, 5, 0, 1]), (6, []), (90, []), (60, [0, 1, 0, 1, 1, 1, 0, 5]), (86, [5, 5, 0, 1, 0, 1, 0, 1]), (73, [0, 5, 5, 5, 0, 5])], ![(30, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (86, [0, 5, 5, 0, 1, 1, 0, 5, 0, 5]), (92, []), (93, []), (30, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (7, []), (78, [0, 1, 1, 0]), (94, [])], ![(86, [1, 0, 5, 0, 1, 0, 1]), (95, []), (7, [0, 5, 0, 1, 0]), (91, [1, 0, 1, 0, 5, 5, 5]), (86, [1, 0, 5, 0, 1, 0, 1]), (96, []), (7, []), (16, [0, 5, 5, 5, 5, 0, 5, 0, 1, 0])], ![(56, [0, 1, 0, 5, 0, 5, 5]), (42, [0, 5, 5, 5, 5]), (47, [0, 5, 5, 5, 0]), (40, []), (56, [0, 1, 0, 5, 0, 5, 5]), (9, [1, 0, 1, 1, 1, 1, 0]), (47, [0, 5, 5, 5, 5, 0, 5, 0, 5]), (7, [])], ![(96, [0, 5, 5, 0, 1, 1, 0, 5]), (7, []), (63, [0, 5, 0, 1, 1, 0, 5, 0, 5]), (92, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1]), (96, [0, 5, 5, 0, 1, 1, 0, 5]), (72, [1, 0, 1, 1, 1, 1, 0, 5, 5, 0, 1]), (97, []), (98, [])], ![(69, [0, 1, 1, 1, 0, 5]), (85, [0, 5, 0, 1, 0, 5, 0, 5, 0, 1]), (64, [1, 1, 0, 5, 5, 0, 1, 1, 0, 5]), (51, [1, 0, 1, 1, 1, 1, 0, 1]), (69, [0, 1, 1, 1, 0, 5]), (52, [5]), (58, [0, 5, 5, 5, 0, 5, 0, 1]), (8, [])], ![(99, []), (56, [1, 1, 1, 1, 0, 5, 5, 0, 1]), (100, []), (8, []), (99, []), (54, [1, 1, 0, 1, 0]), (40, [1, 0, 1, 1, 1, 1, 0, 1]), (86, [1, 1, 0, 5, 5, 0, 1, 0])]],
  ![![(9, []), (101, []), (102, []), (103, []), (9, []), (104, []), (105, []), (106, [])], ![(61, [5, 0, 1, 1, 1, 1, 1, 0, 5, 5, 5]), (38, [5, 5, 5, 0, 5, 0]), (107, []), (108, []), (61, [5, 0, 1, 1, 1, 1, 1, 0, 5, 5, 5]), (12, [0, 1, 1, 1, 0, 5, 5, 0, 1, 0]), (9, []), (109, [])], ![(82, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (9, []), (26, [5, 5, 0, 1, 1, 1, 1, 0]), (83, [0, 5, 0, 5, 0, 1, 1, 1]), (82, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (37, [0, 1, 0, 1, 1, 1]), (110, []), (67, [0, 5, 5, 5, 0, 1, 1, 0])], ![(27, [0, 1, 0, 5, 5, 5]), (79, [0, 1, 1, 1, 1, 0, 1, 0, 5, 0]), (9, []), (26, [0, 5, 0, 1, 0, 5, 0, 1, 0]), (27, [0, 1, 0, 5, 5, 5]), (111, []), (107, []), (56, [1, 0, 5, 0])], ![(58, [5, 0, 1, 0, 1, 0, 5, 5]), (65, [5, 0, 1, 0, 5]), (35, [1, 0, 1, 1, 1, 1, 0, 1]), (9, []), (58, [5, 0, 1, 0, 1, 0, 5, 5]), (95, [0, 1, 0, 1, 0, 5]), (112, []), (32, [])], ![(113, []), (81, [5, 0, 1, 1, 1, 1, 0]), (87, [0, 5, 0]), (16, []), (113, []), (69, [0, 5, 0, 1, 0, 5, 0, 1]), (10, []), (68, [0, 5, 5, 5, 5, 5, 0, 1])], ![(114, []), (115, []), (10, []), (94, [1, 1, 1, 1, 1, 0, 1, 0, 1]), (114, []), (32, [1, 1, 1, 1, 0]), (87, [0, 5, 0]), (97, [0, 5, 5, 5, 5, 0])], ![(70, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (116, []), (86, [1, 0, 1, 0, 1, 1, 1]), (101, [5, 0, 5, 0, 1, 0, 5]), (70, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (88, [5, 0, 5, 0, 1, 1, 0]), (11, []), (96, [0, 5, 0, 5, 5, 5, 0])], ![(45, [0, 5, 0, 1, 1, 0, 5, 0]), (71, [1, 0, 5, 5, 0, 1, 1, 1, 1]), (117, []), (14, [0, 1, 1, 0]), (45, [0, 5, 0, 1, 1, 0, 5, 0]), (49, [1, 0, 5, 5, 5, 5, 5]), (104, [0, 5, 5, 5, 5, 0, 5, 0, 5]), (11, [])], ![(44, [0, 1, 0, 5, 5, 0, 1, 0]), (14, [5, 5, 5, 0, 5, 0, 5, 5]), (113, [0, 1, 1, 0, 5, 0, 5, 0, 1]), (11, []), (44, [0, 1, 0, 5, 5, 0, 1, 0]), (21, [0, 5, 5, 5, 0, 1, 1, 0, 5, 5]), (108, [0, 1, 0, 1, 0, 5, 0, 1]), (49, [5, 5, 5, 0, 1, 1, 1])], ![(12, []), (20, [5, 0, 1, 0, 1, 0]), (79, [0, 1, 1, 0, 5, 0, 5, 0, 5]), (65, [1, 1, 0, 1, 0, 5, 0, 1, 1]), (12, []), (61, [5, 5, 5, 0, 1, 1, 0, 5, 5, 5]), (49, [1, 1, 0, 1, 0, 5, 0, 1, 1]), (118, [])], ![(51, [1, 1, 1, 1, 0, 5]), (119, []), (32, [0, 5, 0, 5, 5, 5, 5, 0, 1]), (60, [0, 5, 0, 1, 0, 5, 0, 5, 5, 5]), (51, [1, 1, 1, 1, 0, 5]), (78, [0, 5, 0, 1, 1, 1]), (32, [0, 1, 1, 1, 0]), (12, [])]],
  ![![(97, [0, 5, 0, 1, 0, 5, 0, 5]), (12, []), (120, []), (112, [1, 0, 1, 1, 1, 0]), (97, [0, 5, 0, 1, 0, 5, 0, 5]), (94, [1, 0, 1, 1, 1]), (120, [1, 0, 1, 0, 5, 5, 5, 5]), (121, [])], ![(71, [5, 5, 0, 1, 1, 0, 5, 5, 5, 5]), (44, [1, 1, 1, 1, 1, 0, 5]), (46, [1, 0, 5, 0, 1, 1, 0, 5, 5]), (45, [5, 5, 5, 0, 1, 1, 1]), (71, [5, 5, 0, 1, 1, 0, 5, 5, 5, 5]), (13, []), (95, [0, 1, 0, 5, 0, 5, 0, 1]), (14, [0, 5, 0, 1])], ![(50, [0, 1, 1, 0, 5, 5, 0, 1, 1, 0, 5]), (112, [5, 0, 1, 1, 1]), (56, [0, 1, 1, 1, 0, 1]), (54, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (50, [0, 1, 1, 0, 5, 5, 0, 1, 1, 0, 5]), (26, [0, 1, 0, 1, 0, 5]), (13, []), (58, [0, 5, 0, 5, 0, 5])], ![(47, [1, 0, 5, 5, 5, 5]), (107, [0, 5, 0, 1, 0, 5, 0, 5]), (13, []), (86, [0, 1, 0, 5, 0, 5, 0]), (47, [1, 0, 5, 5, 5, 5]), (59, [0, 1, 0, 1, 0, 5]), (56, [0, 1, 1, 1, 0, 1]), (34, [1, 0, 1, 1, 1, 1, 0, 1])], ![(52, [0, 1, 1, 0, 5, 5, 0]), (34, [1]), (122, []), (123, []), (52, [0, 1, 1, 0, 5, 5, 0]), (109, [0, 5, 0, 1, 1, 0, 5, 0]), (14, []), (124, [])], ![(89, [0, 5, 5, 5, 5, 0, 1]), (64, [1]), (14, []), (74, [0, 5, 5, 5, 5]), (89, [0, 5, 5, 5, 5, 0, 1]), (125, []), (122, []), (116, [0, 5, 5, 0, 1, 1, 1, 1, 0])], ![(15, []), (35, [0, 5, 0, 5, 5]), (59, [0, 5, 5, 5, 0, 5, 0, 1, 0]), (59, [0, 5, 0, 1, 0, 1, 1, 1]), (15, []), (55, [5, 5, 5, 0, 5, 0, 1, 1]), (126, []), (50, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5])], ![(100, [1, 1, 0, 5, 0, 5, 0]), (54, [5, 5, 0, 1, 0, 1, 1, 1]), (119, [1]), (124, [1, 1, 0, 5, 0, 1]), (100, [1, 1, 0, 5, 0, 5, 0]), (15, []), (20, [1, 1, 1, 1, 0, 1, 0, 1, 1]), (125, [5, 5, 5, 0, 5, 0, 5, 5])], ![(32, [1, 1, 0, 1, 0, 5, 0]), (110, [1, 1, 0, 5, 0, 1, 0]), (51, [5, 0, 5, 5, 5, 0]), (39, [0, 1, 0, 5]), (32, [1, 1, 0, 1, 0, 5, 0]), (35, [5, 0, 1, 1, 0, 5, 5, 5, 5]), (50, [5, 0, 5, 5, 5, 0]), (15, [])], ![(122, [1, 0, 1, 0, 5, 5, 5, 5]), (15, []), (89, [1, 0, 1, 1, 1, 0]), (107, [0, 5, 0, 5]), (122, [1, 0, 1, 0, 5, 5, 5, 5]), (77, [1, 0, 5, 5, 0, 1, 1, 1, 1]), (89, [0, 1, 0, 5, 0, 5, 5, 5, 0, 1]), (75, [0, 5, 5, 0])], ![(40, [1, 1, 0, 5, 0, 5, 0, 1]), (80, [0, 5, 0, 1, 0, 5, 0, 5, 5, 5]), (34, [5, 0, 1, 0, 1, 1, 1, 0]), (50, [0, 5, 0, 5, 0, 5]), (40, [1, 1, 0, 5, 0, 5, 0, 1]), (120, [0, 5, 0, 5, 5]), (27, [5, 0, 1, 1, 1, 1, 0, 1]), (17, [])], ![(127, []), (51, [1, 0, 5, 0, 5, 0]), (111, [5, 0, 5, 5, 5, 5, 0]), (17, []), (127, []), (68, [1, 0, 5, 0, 1, 0, 5, 0, 1]), (54, [0, 5, 0, 1, 0, 1, 1, 1, 0]), (54, [5, 5, 5, 0, 5, 0, 1, 0])]],
  ![![(18, []), (29, [0, 1, 1, 1, 0, 5, 5, 0]), (65, [5, 0, 5, 0, 5, 5, 5, 5, 5, 0]), (78, [1, 1, 1, 0, 1]), (18, []), (100, [0, 5, 0, 5, 0, 1, 1]), (123, [5, 5, 0, 1, 1, 1]), (47, [0, 5, 0, 1, 0, 5, 0, 1, 0, 1])], ![(37, [0, 5, 5, 0, 1, 0, 1, 0, 1, 1, 1]), (46, [1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (128, []), (116, [1, 0, 1, 1, 1, 1, 0, 1]), (37, [0, 5, 5, 0, 1, 0, 1, 0, 1, 1, 1]), (18, []), (83, [1, 1, 1, 1, 1, 0, 5, 5, 5]), (129, [])], ![(62, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (74, [0, 5, 5, 0, 1, 0, 1]), (118, [0, 5, 5, 0, 1]), (69, []), (62, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (65, [5, 5, 5, 0, 1, 1, 1]), (91, [5, 5, 5, 0, 5, 0, 1, 0]), (18, [])], ![(63, [0]), (18, []), (96, [5, 0]), (110, [0, 1, 0, 1, 1, 1, 1, 1, 0]), (63, [0]), (101, [5, 5, 0, 1]), (33, [0, 1, 1, 0, 5, 0, 5, 5, 5]), (130, [])], ![(68, [5, 5, 5, 5, 5, 0, 1]), (111, [0, 1, 0, 1, 1, 1, 1, 0, 5, 5]), (27, [0, 5, 0, 1, 1, 0, 5, 0, 5]), (118, [1, 0, 5, 0, 1, 1, 0, 5, 5]), (68, [5, 5, 5, 5, 5, 0, 1]), (53, [5]), (34, [0, 5, 0, 1, 1, 0, 5, 5, 0, 1]), (19, [])], ![(131, []), (62, [5, 5, 5, 0, 1, 1, 1]), (80, [5, 0, 1, 0, 1, 0, 5, 5, 5]), (19, []), (131, []), (40, [1, 0, 5, 0, 1]), (60, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1]), (46, [1, 0, 5, 0, 1, 1, 0, 5, 5])], ![(20, []), (117, [0, 1, 0, 1, 0, 5, 0, 1, 0, 1]), (132, []), (84, [0, 5, 0, 5, 5, 5, 5, 5, 0]), (20, []), (133, []), (134, []), (99, [0, 5, 5, 5, 5, 0])], ![(67, [1, 1, 0, 5, 0, 1]), (92, [5, 0, 1, 1, 1]), (88, [5, 5, 5, 0, 5, 0, 1, 0]), (38, [0, 5, 0, 5, 5, 5, 0, 1]), (67, [1, 1, 0, 5, 0, 1]), (20, []), (88, [0, 5, 0, 5, 0, 5]), (82, [1, 0, 5, 0, 5, 0, 5])], ![(64, [5, 0, 1, 1, 1, 1, 1]), (59, [1, 0, 1, 1, 1, 1, 1, 0, 1]), (20, []), (41, [5, 0, 1, 1, 1, 1, 1, 0]), (64, [5, 0, 1, 1, 1, 1, 1]), (85, [5, 5, 0, 1, 1, 1, 1]), (119, [5, 5, 0, 5, 0, 5, 5, 5]), (91, [0, 1, 1, 0, 5, 0, 5, 5, 5])], ![(34, [0, 1, 1, 1, 0, 5]), (41, [5, 0, 1, 0, 5, 0, 1, 0]), (83, [1, 1, 1, 1, 1, 0, 1, 0, 1]), (20, []), (34, [0, 1, 1, 1, 0, 5]), (87, [1, 1, 0, 5, 5, 5, 5]), (128, [0, 1, 0, 1, 1, 1, 1, 0, 5]), (62, [])], ![(43, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (84, [0, 5, 5, 0, 1, 0, 1, 1]), (130, [1, 1, 0, 1, 0, 5, 5, 5, 5]), (114, [1, 0, 5, 5, 5, 5]), (43, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (93, [0, 1, 1, 1, 1, 1, 0, 5]), (21, []), (135, [])], ![(49, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1]), (21, []), (136, []), (71, [5, 5, 0, 5, 0, 5]), (49, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1]), (44, [1, 1, 1, 1, 1, 0, 5, 5, 5]), (131, [1, 1, 1, 0, 1, 0, 5]), (71, [1, 0, 1, 0, 1, 1])]],
  ![![(75, [1, 0, 5, 5, 5, 5, 0]), (33, [0, 1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (21, []), (87, [0, 5, 0, 1, 0, 1, 1, 1, 0]), (75, [1, 0, 5, 5, 5, 5, 0]), (106, [0]), (130, [1, 1, 0, 1, 0, 5, 5, 5, 5]), (112, [0, 5, 5, 5, 0, 1, 1, 0, 5, 5])], ![(76, [0, 1, 0, 5, 5, 0, 1, 1]), (83, [1, 1, 1, 1, 0, 1, 0, 5]), (78, [0, 5, 5]), (29, [1, 0, 1, 1, 1, 0]), (76, [0, 1, 0, 5, 5, 0, 1, 1]), (22, []), (92, [1, 1]), (88, [1, 0, 1, 1, 1, 0])], ![(137, []), (93, [1, 0, 1, 1, 1, 1, 0, 1, 0, 1]), (23, []), (129, [1, 0, 5, 5, 5, 5, 0]), (137, []), (62, [5, 0, 5, 0, 1, 1, 0]), (22, []), (53, [1, 1, 1, 1, 0])], ![(72, [0, 1, 1, 1, 1, 0, 5]), (102, [1, 1, 0, 1, 0, 5, 5, 5]), (125, [0, 1, 0, 1, 1, 1, 1, 1, 0, 1]), (57, [0, 1, 1, 0]), (72, [0, 1, 1, 1, 1, 0, 5]), (107, [1, 0, 5, 5, 0, 1, 1, 0]), (137, [0, 1, 1, 1, 1, 0, 5, 5, 0, 1]), (22, [])], ![(73, [5, 5, 0, 1, 1, 0, 5, 0]), (22, []), (82, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (81, [0, 5, 0, 1, 0, 1, 1]), (73, [5, 5, 0, 1, 1, 0, 5, 0]), (122, [1, 0, 5, 5, 5, 5, 0]), (82, [0, 1, 1, 1, 1, 1, 0, 5, 5]), (28, [1, 0, 5, 5, 5, 5, 0, 1])], ![(115, [5, 0, 5, 5, 5, 5, 5]), (57, [1, 1, 1, 1, 1, 0, 5, 5, 5]), (84, [1, 1, 0, 1]), (22, []), (115, [5, 0, 5, 5, 5, 5, 5]), (138, []), (121, [0, 5, 5]), (107, [0, 1, 0, 5])], ![(103, [1, 0, 1, 0, 5, 0, 5]), (47, [0, 5, 0, 1, 1, 1]), (30, [0, 5, 5, 0]), (25, [1, 1, 1, 0, 5, 5, 0, 1]), (103, [1, 0, 1, 0, 5, 0, 5]), (23, []), (73, [1, 1, 0]), (60, [5, 0, 5, 5, 5])], ![(106, [1, 0, 5, 5, 5]), (88, [1, 0, 5, 5, 5, 5, 0]), (95, [1, 1, 1, 1, 0, 1, 0]), (28, [5, 0, 5, 0, 1, 1, 0]), (106, [1, 0, 5, 5, 5]), (39, [0, 1, 0, 5, 0, 5, 5, 5, 5, 0]), (46, [0, 5, 0, 5, 0, 5, 5, 5, 0]), (23, [])], ![(87, [0, 5, 5, 0, 1, 1, 1]), (23, []), (123, [5, 5, 0, 5, 0, 1, 1, 1, 1, 0]), (115, [0, 5, 5, 5, 5, 0, 5, 0, 5]), (87, [0, 5, 5, 0, 1, 1, 1]), (58, [0, 5, 0, 1, 0, 5, 0, 1, 0, 1]), (65, [0, 1, 0, 5, 5, 5, 5, 0, 1]), (101, [5, 0, 5, 0, 1, 0, 5])], ![(88, [1, 0, 1, 1, 1, 1, 0, 5]), (128, [1, 0, 5, 0, 1, 1, 0, 5]), (91, [0, 5, 5, 0, 1, 1, 0]), (23, []), (88, [1, 0, 1, 1, 1, 1, 0, 5]), (41, [0, 5, 5, 5, 5, 0, 1]), (118, [1, 0, 1, 0, 5, 5, 5, 5, 0]), (76, [5, 5, 0, 5, 0, 1, 0])], ![(38, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (100, [1, 1, 1, 1, 0, 5, 5]), (76, [0, 5, 5, 0, 1, 1, 1, 1, 0]), (67, [0, 5, 0, 5, 0, 5, 5]), (38, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (97, [0, 1, 0, 1, 1, 1, 1, 1, 0]), (76, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (24, [])], ![(138, [0, 1, 0, 5, 5, 0, 1, 0]), (118, [1, 1, 0, 5, 5, 5, 5]), (61, [1, 0, 5, 5, 0, 1, 1, 1, 1]), (24, []), (138, [0, 1, 0, 5, 5, 0, 1, 0]), (73, [1, 0, 5, 0, 5, 5, 5, 5]), (69, [5, 0, 5, 0, 5, 5, 5, 5, 5]), (38, [0, 5, 0, 1, 1, 1, 1, 0])]],
  ![![(26, []), (134, [1, 0, 5, 0, 1, 0, 1, 0, 5]), (139, []), (131, [0, 1, 0, 5, 0, 5, 0, 1, 1, 0]), (26, []), (70, [0, 1, 1, 0, 5, 0, 5, 5]), (77, [5, 0, 5, 5]), (66, [0, 1, 1, 1, 1, 1, 0, 1, 0])], ![(85, [0, 1, 0, 5, 5, 5]), (68, [5, 5, 5, 5, 0, 1, 1]), (110, [0, 5, 5, 5, 5, 0, 1, 1]), (140, []), (85, [0, 1, 0, 5, 5, 5]), (34, [0, 1, 0, 5, 0, 5, 0, 1, 1, 0]), (26, []), (134, [0, 5, 5, 0, 1, 1, 0, 5, 0])], ![(31, [5, 0, 5, 0, 1, 0, 5]), (26, []), (29, [0, 1, 0, 1, 0, 1, 1, 1]), (35, [0, 5, 0, 1, 1, 0, 5, 5]), (31, [5, 0, 5, 0, 1, 0, 5]), (30, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (43, [5, 5, 5, 0, 5, 0, 5]), (51, [0, 1, 0, 1, 0, 5, 0])], ![(80, [5, 5, 5, 0, 1, 1, 0]), (69, [1, 1, 1, 1, 0, 5, 5]), (42, [0, 1, 0]), (121, [1, 0, 1, 0, 5]), (80, [5, 5, 5, 0, 1, 1, 0]), (27, []), (41, [0, 1, 0]), (72, [0, 5, 5, 5, 0, 5, 0, 1, 0])], ![(81, [1, 0, 5, 5, 5, 5, 0, 5]), (43, [0, 5, 5, 0, 1, 0, 1]), (67, [0, 5, 0, 5, 0, 5]), (73, [0, 5, 5, 5, 0, 5]), (81, [1, 0, 5, 5, 5, 5, 0, 5]), (79, [0, 1, 1, 1, 1, 0, 5]), (67, [0, 5, 0, 1, 0, 1, 1, 1]), (27, [])], ![(53, [5, 0, 1, 1, 1, 1, 0]), (27, []), (57, [0, 5, 5, 5, 0, 1, 1, 0, 5, 0]), (126, [1, 1, 1, 1, 1, 0, 1, 0]), (53, [5, 0, 1, 1, 1, 1, 0]), (141, []), (57, [0, 5, 5, 5, 0, 5]), (136, [0, 1, 0, 1, 1, 1, 0, 5])], ![(29, []), (129, [0, 1, 0, 5, 0, 1, 0, 1, 0, 5]), (137, [5, 5, 0, 1, 1, 0, 5, 0]), (106, [1, 0, 5, 5, 5, 5, 5, 0]), (29, []), (139, [5, 0]), (125, [5, 5, 0, 5, 0, 5, 5, 5, 5]), (113, [5, 0, 5, 0, 5, 5, 5, 5, 5])], ![(118, [0, 5, 5, 5]), (123, [5, 5, 0, 1, 1, 0, 5]), (62, [0, 5, 0, 1, 0, 1, 1, 1]), (68, [0, 5, 0, 1, 1, 0, 5, 0, 5]), (118, [0, 5, 5, 5]), (29, []), (81, [0, 5, 5, 0, 1, 1, 0]), (31, [0, 1, 0, 5, 5, 5, 5])], ![(139, [5, 5, 0, 5, 0, 5, 5]), (98, [0, 5, 5, 0]), (73, [5, 5]), (117, [1, 0, 1, 0, 5, 0, 1, 0]), (139, [5, 5, 0, 5, 0, 5, 5]), (67, [5, 5, 5, 0, 1]), (30, []), (33, [5, 5, 0, 1, 1, 0, 5, 5, 5, 5])], ![(105, [0, 1, 0, 5, 0, 1, 0, 1]), (70, [1, 0, 5, 5, 5, 5, 5, 0]), (134, [0, 5, 0, 5, 0, 5, 5, 5, 5, 5]), (97, [0, 1, 1, 1, 0, 5, 5, 0, 1, 0]), (105, [0, 1, 0, 5, 0, 1, 0, 1]), (74, [0, 1, 0, 1, 1, 1, 1, 0, 5, 5]), (132, [0, 5, 0, 5, 0, 5, 5, 5, 5, 5]), (30, [])], ![(98, [0, 5, 0, 1, 1]), (48, [5, 5, 5, 0, 5]), (131, [1, 1, 1, 1, 0, 1, 0, 5, 0]), (30, []), (98, [0, 5, 0, 1, 1]), (99, [5, 5, 0, 1, 1, 0, 5, 5, 5]), (136, [0, 5, 0, 1, 0, 5, 0, 1, 0, 1]), (42, [5, 0, 5, 0, 5, 5, 5, 5, 5])], ![(111, [0, 5, 5, 0, 1, 0, 1, 0, 1, 1]), (40, [1, 0, 5, 0, 5, 0]), (49, [0, 1, 0, 5, 0, 5, 0, 1]), (130, [0, 5, 5, 5, 5, 5, 0, 1]), (111, [0, 5, 5, 0, 1, 0, 1, 0, 1, 1]), (31, []), (79, [0, 5, 0, 5, 5, 5, 5]), (105, [0, 1, 0, 1, 1, 1, 1, 0])]],
  ![![(33, [1, 0, 5, 5, 0, 1, 1, 0]), (31, []), (97, [0, 5, 0, 5, 0, 1, 1, 0, 5]), (43, [0, 1, 1, 1, 0, 1, 0]), (33, [1, 0, 5, 5, 0, 1, 1, 0]), (134, [0, 1, 0, 5]), (63, [0, 1]), (115, [1, 0, 5, 0, 1, 0, 5])], ![(48, [1, 0, 1, 0, 5, 0, 1, 0]), (82, [0, 5, 5, 5, 5, 5, 0, 5, 0]), (33, []), (42, [0, 1, 1, 1, 1, 0]), (48, [1, 0, 1, 0, 5, 0, 1, 0]), (117, [1, 0, 5, 0, 1, 0, 5, 0, 1, 0]), (96, [0, 5, 5, 5, 0, 5, 0, 1, 1]), (93, [0, 5, 0, 1, 0, 1, 1, 1, 0, 5])], ![(94, [5, 5, 0, 1, 0]), (104, [5, 5, 5, 5, 0, 5, 0, 1]), (101, [0, 1, 1]), (33, []), (94, [5, 5, 0, 1, 0]), (92, [0, 1, 1, 0]), (114, [1, 1, 1, 0, 5, 5, 5]), (111, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1])], ![(35, []), (94, [1, 1, 1, 0, 5, 5, 0, 1, 1]), (135, [1, 1, 1, 0, 1, 0, 1, 1, 1, 1]), (66, [0, 1, 1, 1, 1, 0]), (35, []), (114, [5, 5, 5, 5, 0, 1, 1, 1, 1]), (141, [5, 5, 5, 0, 1, 1, 1]), (127, [5, 5, 5, 5, 5, 0])], ![(55, [0, 1, 0, 1, 0, 5, 5]), (60, [5, 5, 0, 1, 0, 1, 0]), (112, [1, 0, 1, 1, 1, 1, 0, 1]), (136, [0, 1, 0, 1, 0, 5, 0, 1, 0, 5]), (55, [0, 1, 0, 1, 0, 5, 5]), (82, [1, 1, 0, 5, 5, 5, 5]), (35, []), (141, [5, 5, 5, 0, 5, 0, 5, 5])], ![(108, [1, 0, 5, 5, 0, 1, 0]), (63, [5, 0, 1, 1]), (106, [1, 0, 5, 5, 0, 1, 0]), (80, [1, 0, 5, 0, 1, 0, 1]), (108, [1, 0, 5, 5, 0, 1, 0]), (36, []), (98, [5, 5, 0]), (43, [1, 0, 5, 0, 1, 0, 1])], ![(119, [0, 1, 0, 5, 0, 5]), (127, [0, 5, 5, 5, 5, 5, 0, 5, 0, 5]), (124, [1, 0, 5, 0, 5, 5, 5, 0, 5]), (142, []), (119, [0, 1, 0, 5, 0, 5]), (75, [0, 1, 0, 5, 5, 5, 5, 5]), (36, []), (133, [0, 1, 0, 5, 0, 5, 5])], ![(78, [1, 0, 1, 0, 5, 0, 5]), (125, [5, 5, 5, 0, 5, 0]), (143, []), (113, [0, 5, 0, 5, 0, 5, 5]), (78, [1, 0, 1, 0, 5, 0, 5]), (132, [1, 1]), (129, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (36, [])], ![(123, [0, 1, 1, 0, 5, 5, 0, 1, 1]), (36, []), (44, [0, 5, 0, 5, 5, 5, 5, 0, 1]), (133, [5, 0, 5, 0, 1, 1, 1]), (123, [0, 1, 1, 0, 5, 5, 0, 1, 1]), (98, [5, 0, 1, 0, 1, 1, 1, 1]), (127, [0, 1, 1, 1, 1, 1, 0, 1, 0, 1]), (143, [5, 0, 5, 5, 5, 0])], ![(93, [5, 0, 5, 0, 1, 0, 5, 0]), (120, [1, 1, 0, 5, 5, 0, 1, 1, 0]), (36, []), (95, [0, 5, 5, 5, 5, 0, 5, 0]), (93, [5, 0, 5, 0, 1, 0, 5, 0]), (113, [5, 5, 5, 5, 0, 5, 0, 5]), (124, [1, 0, 5, 0, 5, 5, 5, 0, 5]), (110, [0])], ![(79, [1, 1, 1, 0, 5]), (72, [0]), (114, [5, 5, 5, 5, 0, 5, 0, 1, 0]), (36, []), (79, [1, 1, 1, 0, 5]), (135, [0, 5, 5, 0, 1, 1, 0]), (101, [0, 5, 0, 1, 1, 0, 5]), (90, [0, 1, 1, 1, 1, 1, 0, 5])], ![(135, [0, 5, 0, 5, 5, 5, 5, 0]), (75, [0, 5, 5, 0, 1, 1, 0, 5]), (39, []), (77, [1, 0, 5, 0]), (135, [0, 5, 0, 5, 5, 5, 5, 0]), (51, [1, 0, 1, 0, 5, 0, 1, 0]), (37, []), (57, [1, 0, 1, 0])]],
  ![![(101, [0, 5, 0, 1, 1, 0, 5]), (139, [5, 5, 5]), (45, [5, 0, 1, 0, 5, 0, 5, 0]), (122, [5, 5, 0, 1, 1, 1, 1, 0]), (101, [0, 5, 0, 1, 1, 0, 5]), (126, [0, 1, 0, 5, 0, 1]), (133, [0, 5, 0, 1, 0, 5, 0, 5]), (37, [])], ![(116, [0, 5, 0, 5, 5, 5, 5, 5]), (52, [0, 1, 0, 5, 5, 0, 1, 0]), (138, [0, 5, 0, 5, 5, 5, 5, 0]), (37, []), (116, [0, 5, 0, 5, 5, 5, 5, 5]), (127, [0, 1, 0, 5, 5, 0, 1, 1, 1]), (140, [5, 0, 5, 0, 1, 1, 0]), (119, [1, 1, 1, 0, 5, 5, 0, 1, 1, 1])], ![(143, [5, 5, 0, 1, 1, 1, 1, 0, 5]), (136, [1, 0, 5]), (38, []), (105, [0]), (143, [5, 5, 0, 1, 1, 1, 1, 0, 5]), (56, [0, 1, 1, 0, 5, 0, 1]), (85, [5, 5, 0, 1, 1, 1, 1, 0]), (63, [0, 5, 5, 5, 5, 5, 0, 5, 0])], ![(95, [0, 1, 1, 1, 1, 1, 0, 5, 5, 5]), (39, []), (126, [5, 5, 5, 5, 5, 0, 5, 0]), (98, [5, 5, 0, 1, 1, 0, 5, 5, 5, 5]), (95, [0, 1, 1, 1, 1, 1, 0, 5, 5, 5]), (64, [1, 0, 1, 1, 1, 1, 0, 1, 0, 1]), (59, [0, 1, 1, 1, 1, 0, 1]), (117, [1, 0, 1, 0, 5, 0, 1, 0])], ![(142, []), (140, [1, 0, 5, 0, 1, 0, 5, 0, 1, 0]), (40, []), (72, [0, 1, 0, 1, 0, 5, 5, 0, 1, 1]), (142, []), (50, [5, 5, 5, 0, 1]), (100, [1, 0, 1, 1, 1, 1, 0, 1]), (48, [0, 5, 5, 5, 0, 5])], ![(41, []), (105, [1, 0, 1, 0, 1, 1, 1, 1]), (133, [5, 5, 5, 5, 0, 1]), (90, [1, 1, 1, 1, 1, 0, 1, 0, 1]), (41, []), (142, [1, 0, 1, 1, 1, 1, 0, 1]), (45, [1, 0, 5, 0, 5, 5, 5, 0, 5]), (103, [1, 0, 5, 0, 5, 0, 5])], ![(42, []), (99, [5, 5, 5, 5, 0, 1, 1, 1, 1]), (98, [1, 1, 1, 0, 5, 5, 5]), (137, [0, 1, 1, 0, 5, 0, 5, 0, 5]), (42, []), (115, [5, 5, 0, 1, 0, 1, 1, 1]), (106, [0, 5, 0, 1, 0, 1, 1, 1, 1]), (70, [1, 1, 1, 1, 0, 5])], ![(77, [1, 1, 1, 1, 1, 0, 1]), (114, [5, 5, 5, 0, 5, 0, 1, 1]), (129, [0, 5, 5, 5, 0, 5, 0, 1, 0, 5]), (96, [1, 0, 5, 0, 1, 0, 5]), (77, [1, 1, 1, 1, 1, 0, 1]), (42, []), (143, [0, 5, 0, 5, 0, 1, 1, 0]), (80, [0, 5, 0, 5, 5, 5, 5, 0, 1])], ![(109, [1, 1, 1, 1, 1, 0, 1, 0]), (132, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (141, [0, 1, 0, 5, 0, 5, 5, 5, 0, 1]), (53, [0, 1, 1, 1, 1, 1, 0, 5, 5]), (109, [1, 1, 1, 1, 1, 0, 1, 0]), (43, []), (135, [0, 1, 0, 1, 0, 5, 5]), (61, [1, 0, 1, 1, 1, 1, 0, 1])], ![(136, [1, 1, 1, 0, 1, 0, 1, 1]), (97, [0, 1, 0, 1, 1, 1, 1, 1, 0, 1]), (127, [1, 0, 1, 0, 5, 5, 5, 5]), (111, [0, 5, 0, 1, 0, 5, 0, 5]), (136, [1, 1, 1, 0, 1, 0, 1, 1]), (66, [1, 0, 1, 0, 5, 0, 1, 0, 1, 0]), (44, []), (92, [0, 5, 0, 1, 0, 5, 0, 5])], ![(91, [1, 1, 1, 0]), (126, [0, 1, 0, 1, 0, 5, 5, 5, 5, 5]), (81, [0, 1, 0, 1, 0, 5, 5, 5, 5]), (46, []), (91, [1, 1, 1, 0]), (83, [1, 1, 1, 1, 0, 5, 5]), (62, [5, 0, 1, 1, 0]), (64, [1, 1, 0, 1, 0, 5, 0, 1, 1])], ![(102, [1, 0, 1, 0, 5, 0]), (130, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (68, [1, 1, 1, 0, 1, 0, 1, 1]), (109, [5, 5, 5, 0, 1, 1, 0, 5, 5, 5]), (102, [1, 0, 1, 0, 5, 0]), (47, []), (55, [5]), (122, [0, 1, 0, 1, 0, 5, 5, 0])]],
  ![![(120, [1, 0, 5]), (58, [1, 1, 0, 1, 0]), (48, [1, 0, 1, 0, 5, 5, 5, 5]), (128, [0, 5, 0, 1, 1, 1, 1]), (120, [1, 0, 5]), (105, [0, 5, 5, 0, 1, 1, 0, 5, 5]), (48, []), (140, [0, 5, 5, 5, 0, 1, 1])], ![(129, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (133, [1, 1, 0, 5, 5, 0, 1, 1, 0]), (77, [1, 1, 0]), (48, []), (129, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (123, [0, 1, 1, 1, 1, 0, 5, 5]), (139, [0, 5]), (87, [1, 0, 5, 0, 5])], ![(57, [1, 0, 1, 0, 5, 5, 5, 5]), (76, [0, 1, 1, 1, 1, 0, 5]), (53, []), (119, [0, 1, 1, 0, 5, 0, 5, 0]), (57, [1, 0, 1, 0, 5, 5, 5, 5]), (129, [5, 5, 5, 0, 5, 0, 5, 5, 5]), (52, []), (108, [0, 5, 5, 5, 5, 0, 1, 1])], ![(104, [5, 5, 0, 1, 1, 0, 5, 5, 0]), (121, [1, 1, 0, 5, 5, 5, 5, 0]), (60, [5, 5, 5, 0, 1, 1]), (125, [1, 0, 5, 0, 5, 0, 5, 5, 5]), (104, [5, 5, 0, 1, 1, 0, 5, 5, 0]), (91, [1, 0, 5, 5, 0, 1, 1]), (80, [0, 5, 0, 5, 0, 1, 1, 1, 1, 1]), (52, [])], ![(141, [1, 0, 5, 0, 1, 0, 5, 0, 1]), (137, [5, 5, 5, 0, 1, 1, 0, 5, 5]), (105, [0, 1, 1, 0, 5, 0, 5, 0, 1]), (52, []), (141, [1, 0, 5, 0, 1, 0, 5, 0, 1]), (128, [1, 1, 1, 0, 1, 0, 1]), (102, [0, 1, 1, 0, 5, 0, 5, 0, 1]), (55, [1, 1, 0, 5, 0, 1])], ![(130, [0, 1, 0, 5, 0, 1]), (53, []), (90, [1, 1, 1, 1, 0, 1, 0, 1, 1]), (55, [1, 1, 0, 1, 0, 1, 1, 1]), (130, [0, 1, 0, 5, 0, 1]), (103, [0, 1, 0, 1, 1, 1]), (75, [1, 0, 5, 0, 1, 0, 5, 0, 1, 0]), (123, [1, 1, 0, 5, 0, 5, 0, 5, 5])], ![(133, [5, 5, 5, 5, 0, 1]), (108, [5, 0, 1, 0, 5, 0]), (54, []), (141, [0, 5, 0, 1, 0, 5, 0, 1]), (133, [5, 5, 5, 5, 0, 1]), (118, [1, 1, 0, 1, 0, 5, 5, 5, 5, 0]), (111, [0, 1, 0, 1, 1, 1, 1, 1]), (89, [0, 5, 0, 5, 5, 5, 5, 5])], ![(59, []), (109, [5, 5, 5, 0, 1, 1, 0, 5, 0]), (104, [5, 0, 5, 0, 5, 5, 5, 5, 5, 0]), (99, [0, 1, 1, 1, 1, 1]), (59, []), (102, [1, 0, 1, 0, 1, 1, 1, 1, 1, 0]), (117, [1, 0, 1, 0, 5, 5, 5, 5]), (131, [0, 1, 0, 1, 0])], ![(132, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (124, [5, 0, 5, 0, 5, 5, 5]), (69, [0, 1, 1, 1, 1, 0, 1, 0, 1]), (134, [5, 0, 1, 0, 1, 1, 1, 1, 0]), (132, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (81, [1, 0, 1, 0, 5, 0, 1, 1]), (61, []), (120, [5, 0, 5, 0, 1, 1, 1])], ![(121, [0, 5, 5, 0, 1, 1, 0, 5, 0, 5]), (122, [1, 1, 1, 0, 1, 0, 1, 1, 1]), (103, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (61, []), (121, [0, 5, 5, 0, 1, 1, 0, 5, 0, 5]), (90, [0, 1, 0, 5, 0, 5, 5, 5, 0, 5]), (115, [0, 1, 0, 1, 0, 5, 0, 1, 0, 5]), (74, [0, 1, 1, 1, 1, 0, 5])], ![(125, [5, 0, 1, 0, 5, 0]), (142, [0, 5, 0, 1, 0, 1, 1, 1, 0]), (72, [1, 0, 1, 0, 5, 5, 5, 5, 5]), (63, []), (125, [5, 0, 1, 0, 5, 0]), (119, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5]), (70, [1, 0, 1, 0, 5, 5, 5, 5, 5]), (95, [5, 0, 1, 1, 1, 1, 1, 0])], ![(65, []), (141, [0, 5, 5, 0, 1, 0, 1, 0, 1]), (71, [1, 0, 5, 0, 5, 5, 5]), (127, [0, 5, 0, 5, 0]), (65, []), (137, [0, 1, 1, 1, 1, 1, 0, 1, 0]), (94, [0, 1, 0, 5, 0, 5, 5, 5, 5]), (84, [0, 5, 0, 1, 0, 5, 0, 5, 0, 1])]],
  ![![(128, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (103, [5, 5]), (93, [1, 0, 1, 0, 5, 5, 5, 5, 0, 5]), (132, [5, 5, 0, 1, 1, 0, 5, 0, 1]), (128, [0, 1, 0, 5, 5, 0, 1, 1, 0, 5, 0]), (116, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1]), (66, []), (132, [1, 1, 0, 5, 0, 1, 0, 1, 1])], ![(126, [5, 0, 1, 1, 1, 1]), (66, []), (108, [1, 0, 1, 0, 5, 0, 1, 0]), (102, [1, 1, 0, 1, 0, 5, 0]), (126, [5, 0, 1, 1, 1, 1]), (121, [0, 5, 5, 0, 1, 1, 0, 5, 5]), (113, [5, 0, 1, 1, 1, 1]), (104, [0, 5, 0, 1, 1, 1, 1])], ![(140, [0, 5, 0, 5, 5, 5, 5, 5, 0]), (96, [1, 0, 5, 0]), (66, []), (85, [0, 1, 0, 5, 5, 0, 1, 1, 0]), (140, [0, 5, 0, 5, 5, 5, 5, 5, 0]), (84, [0, 5, 0, 1, 0, 1, 0, 5, 5]), (93, [1, 0, 1, 0, 5, 5, 5, 5, 0, 5]), (128, [0, 5, 5, 5, 5, 0, 5, 0, 1])], ![(107, [0, 1, 1, 1, 1, 0, 1, 0]), (106, [0, 5, 5, 0, 1, 1, 0]), (116, [1, 1, 0, 5, 0, 5, 0]), (70, []), (107, [0, 1, 1, 1, 1, 0, 1, 0]), (140, [0, 5, 0, 5, 0, 1]), (99, [5, 5, 5, 5, 0, 5, 0, 5, 5, 5]), (139, [5, 5, 0, 1, 0, 1, 1])], ![(117, [5, 5, 0, 5, 0, 5, 5, 5]), (143, [1, 1, 1, 1, 0, 1, 0, 1, 1]), (94, [0, 5, 0, 1, 0, 5, 0, 5, 5, 5]), (89, [0, 1, 1, 1, 0, 5, 5, 0]), (117, [5, 5, 0, 5, 0, 5, 5, 5]), (110, [1, 0, 5]), (71, []), (100, [0, 5, 5, 5, 0, 5, 0, 1, 0, 5])], ![(74, []), (131, [0, 5, 0, 5, 5, 5, 5, 5, 0]), (75, [0, 1, 1, 0, 5, 0, 5, 0, 5, 5]), (139, [0, 1, 0, 1, 0, 5, 5, 0, 1]), (74, []), (124, [1, 1, 0, 5, 5, 0, 1, 1, 1]), (90, [0, 1, 0, 5, 5, 0, 1, 1]), (114, [0, 5, 0, 5, 0, 5, 5, 5, 0])], ![(83, [0, 5, 0, 1, 1, 0, 5, 0]), (77, []), (142, [0, 5, 0, 5, 5, 5, 5]), (138, [5, 0, 1, 1, 0, 5, 5, 5]), (83, [0, 5, 0, 1, 1, 0, 5, 0]), (143, [5, 0, 5, 5, 5, 0, 5, 0]), (109, [0, 1, 1, 1, 1, 0, 1, 0]), (138, [1, 1, 1, 0, 5, 5, 0, 1])], ![(92, [1, 1, 0, 1, 0, 1, 1]), (90, [0, 1]), (121, [1, 0]), (135, [5, 5, 0, 5, 0, 1, 1]), (92, [1, 1, 0, 1, 0, 1, 1]), (108, [1, 1, 1]), (84, []), (137, [0, 1, 1, 1, 0, 1, 0, 5, 5])], ![(134, [0, 1, 1, 1, 1, 1, 0, 1, 0]), (135, [5, 0, 1, 0, 1, 0]), (109, [0, 5, 5, 0, 1, 0, 1]), (120, [5, 0, 5, 5, 5, 0, 1]), (134, [0, 1, 1, 1, 1, 1, 0, 1, 0]), (112, [0, 1, 0, 1, 1, 1, 1, 1, 0, 1]), (142, [1, 0, 1, 0, 1, 1, 1, 1, 1, 0]), (85, [])], ![(124, [1, 0, 1, 1, 1, 1, 1, 0, 1]), (89, []), (99, [5, 5, 5, 0, 1, 1, 1]), (100, [1, 1, 0, 1, 0, 1, 1, 1]), (124, [1, 0, 1, 1, 1, 1, 1, 0, 1]), (131, [0, 1, 0, 1, 0, 1, 1, 1, 0]), (116, [0, 5, 5, 5, 0, 1, 1, 0, 5, 0]), (126, [5, 0, 1, 0, 5, 0, 1, 0])], ![(112, []), (113, [1, 0, 1, 1, 1, 1, 0, 1]), (140, [0, 5, 5, 5, 5, 5, 0, 5, 0, 5]), (143, [0, 1, 0, 1, 0, 5, 0, 1, 0, 5]), (112, []), (130, [0, 5, 5, 5, 0, 5, 0, 1, 0]), (138, [1, 1, 1, 1, 0, 1, 0]), (102, [])], ![(110, [1, 0, 5, 5, 5, 5, 0, 1, 1]), (138, [0, 1, 0, 1, 1, 1, 0, 1]), (115, [0, 5, 5, 0, 1, 0, 1, 0]), (104, [0, 1, 1, 1, 0, 1]), (110, [1, 0, 5, 5, 5, 5, 0, 1, 1]), (136, [5, 5, 0, 5, 0, 5, 5, 5, 5]), (103, []), (142, [0, 5, 5, 5, 0, 5, 0, 1, 0, 5])]]
]

private def doubleCosetWords : Fin 5 → List (Fin 8) :=
![[], [2], [3], [2, 3], [2, 7]]

private def doubleCosetDecompositions : Fin 12 → Fin 12 → Fin 5 × List (Fin 8) × List (Fin 8) :=
![
  ![(0, [], []), (1, [], []), (2, [], []), (1, [5, 0, 1, 0, 5, 0, 5, 0, 1], [5, 5, 0, 1]), (2, [5, 5, 0, 5, 0, 5, 5, 5, 5], [0, 1]), (1, [], [1]), (1, [1, 1, 0, 5, 5, 5, 5, 0], [5, 5]), (3, [], []), (1, [], [5]), (4, [], []), (2, [], [0]), (2, [], [1])],
  ![(4, [5, 5, 0, 1, 0, 1, 0, 5], [5, 5, 5]), (2, [1, 1, 0, 5, 0, 5, 0, 5, 5], [0, 1, 1]), (2, [], [5]), (4, [1, 1, 1, 1, 0, 1, 0, 1, 1], [1, 0, 5, 5, 0]), (1, [0, 5, 0, 1, 1, 0, 5], [5, 5, 5, 5]), (1, [0, 1, 1, 1, 0, 5], [1, 1, 1, 0]), (4, [5, 5, 0, 1], [0, 1, 1, 1]), (1, [5, 0, 1, 0, 5, 0, 5, 0, 1], [5, 5, 0]), (4, [1, 1, 0, 1, 0, 5], [5, 5, 0, 1, 1]), (2, [5, 5, 0, 5, 0, 5, 5, 5, 5], [0, 1, 0]), (4, [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], [0, 1, 0, 5, 5, 5, 5, 5]), (3, [0], [0])],
  ![(1, [], [1, 1]), (1, [0, 5, 5, 5, 5, 5, 0, 5, 0], [1, 1, 1]), (3, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1], [1, 1, 1]), (3, [5, 5, 5, 0, 1, 1], [0, 5, 0, 5]), (1, [1, 1, 0, 5, 5, 5, 5, 0], [5, 5, 5]), (4, [0, 5, 0, 5], [0, 5, 0, 5, 5]), (3, [], [1]), (3, [1, 1, 1, 1, 1, 0, 5, 5, 5], [1, 1, 0]), (4, [1, 0, 1, 1, 1, 1, 0], [1]), (3, [], [5]), (3, [1, 0, 1, 1, 1, 1, 0], [0, 5, 0, 1, 0]), (4, [5, 5, 0, 5, 0, 5, 5], [1, 0, 5])],
  ![(4, [], [0]), (4, [5, 5, 5, 0, 5, 0], [5, 5]), (4, [], [5]), (3, [0, 5, 0, 1, 0, 5, 0, 1, 0], [0, 5, 0, 5, 0]), (3, [1, 0, 1, 1, 1, 1, 0], [0, 5, 5, 0]), (3, [5, 0, 1, 1, 1, 1, 0, 5, 5], [0, 5, 0, 1, 1]), (4, [0, 1, 0, 1, 1, 1, 1, 0, 1], [1, 1]), (3, [1, 0, 5, 5, 0, 1, 1], [0, 1, 0, 5, 5, 5]), (2, [1, 0, 5, 5, 5, 5], [5, 5, 0]), (2, [5, 5, 5, 0, 5, 0, 5, 5], [5, 5]), (4, [5, 5, 5, 0, 5, 0, 1, 0], [5, 5, 0, 1]), (3, [5, 5, 5, 0, 1], [0, 1, 1])],
  ![(4, [0, 1, 1, 1, 1, 0, 5], [5, 0, 5, 0]), (2, [1, 1, 0, 5, 0, 5, 0, 5, 5], [0, 1, 1, 1]), (3, [5, 5, 5, 0, 5, 0, 5, 5, 5, 5], [1, 1, 1, 1]), (3, [1, 0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 0]), (3, [0, 5, 5, 0, 1, 1, 0], [0, 5, 0, 1, 0, 5]), (3, [0, 5, 5, 0, 1, 1, 1, 1], [0, 1, 0, 1, 1]), (4, [1, 1, 1, 1, 0, 1, 0, 1, 1], [1, 0, 5, 5]), (4, [5, 0, 1, 0, 5], [5, 0, 1, 0]), (4, [0, 1, 1, 0, 5, 5, 5], [1, 0]), (4, [1, 1, 1, 1, 0, 1, 0, 1, 1], [1, 1, 1, 0, 1]), (3, [5, 0, 5, 0, 1, 0, 5, 0, 1], [0, 5, 5]), (3, [1, 1, 1, 1, 1, 0, 5, 5], [0, 1, 1, 0, 5])],
  ![(4, [0, 5, 0, 5, 5, 5, 0, 1], [5, 0, 1, 1]), (4, [0, 5, 5, 0, 1], [5, 5, 0]), (3, [1, 1, 0, 1, 0, 5], [0, 5, 5, 0, 1, 1]), (4, [5, 5, 0, 1], [0, 1, 1]), (3, [1, 0, 5, 5, 5, 5, 5], [0, 1, 0, 1, 1, 1]), (3, [0, 1, 1, 1, 0, 1, 0], [0, 5, 5, 0, 1]), (4, [5, 0, 1, 1, 0, 5], [5, 0, 5, 5, 5]), (4, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1], [0, 5, 5, 5, 5]), (3, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1], [0, 1, 1, 0, 5, 5]), (3, [0, 5, 5, 5, 5, 0], [0, 5, 0, 1]), (3, [5, 0, 1, 0], [1, 1, 1, 0, 5]), (2, [5, 5, 0, 5, 0, 5, 5, 5, 5], [0, 1, 0, 5])],
  ![(3, [0, 1, 1, 0, 5, 0, 5, 0, 5, 5, 5], [5, 5]), (4, [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], [0, 1, 0, 5, 5, 5, 5]), (3, [1, 0, 1], [0, 5, 5, 0, 1, 1, 1]), (3, [0, 5, 0, 5, 0, 5, 5], [5, 5, 0]), (4, [0, 5, 0, 5], [0, 5, 0, 1, 0, 1, 1]), (4, [0, 1, 1, 1, 1, 0, 5, 5, 5], [1, 1, 1, 0]), (3, [0], [0, 1]), (3, [1, 1, 0, 1, 0, 5, 5], [5, 5, 5, 0]), (3, [0], [0, 5]), (3, [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 0, 5, 0, 5]), (4, [1, 1, 1, 1, 0, 5, 5, 0, 1, 1, 1], [5, 0]), (4, [1, 1, 0, 5, 5, 0, 1, 0], [0, 1, 0, 5, 5, 5])],
  ![(3, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1], [1, 1, 1, 0]), (3, [0, 5, 0, 1, 0, 5, 0, 5, 5], [0, 5, 0, 1, 0, 1]), (3, [0, 1, 1, 0, 5, 5, 0, 1, 1, 1], [1, 1]), (3, [5, 5, 5, 0, 1, 1], [0, 5, 0]), (3, [1, 0, 5, 5, 0, 1, 1, 0, 5], [5, 5, 5, 0, 1]), (3, [5, 5, 5, 0, 1, 1], [0, 5, 0, 5, 5]), (4, [0, 5, 0, 5], [0, 1, 0, 1, 1]), (4, [0, 5, 0, 5], [0, 5, 0, 5]), (4, [1, 1, 1, 1, 0, 1, 0, 1], [0, 5, 5, 5]), (3, [1, 0, 1, 1, 1, 1, 0], [0, 5, 5, 5, 5, 0]), (4, [0, 1, 0, 1, 0, 1], [0, 5, 5, 0]), (3, [1, 1, 1, 1, 1, 0, 5, 5, 5], [1, 1, 0, 1])],
  ![(3, [1, 0, 5, 5, 0, 1, 1, 0], [5, 0]), (4, [5, 5, 5, 5, 5, 0, 5, 0], [5, 0, 5]), (4, [5, 5, 5, 5, 0, 5, 0, 1], [0, 5, 5]), (4, [5, 5, 0, 5, 0, 5, 5], [1, 0, 5, 0]), (4, [0, 1, 1, 1], [5, 0, 1]), (4, [], [0, 1]), (3, [1, 1, 0, 5, 0, 1, 0], [5, 5, 0, 1]), (3, [5, 0, 5, 0, 1, 0, 1], [0, 1, 0]), (4, [], [0, 5]), (3, [0, 5, 0, 1, 0, 5, 0, 1, 0], [0, 5, 5, 5, 5]), (3, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5], [5, 5, 5]), (3, [0, 1, 0, 5, 0, 1, 0, 5, 0, 5], [5, 5, 0, 5])],
  ![(4, [0, 5, 0, 1, 1, 0, 5], [0, 1, 0]), (3, [0, 1, 0, 5, 5, 5, 5, 5], [0, 1, 0, 5, 5, 0]), (4, [0, 5, 5, 0, 1, 1, 0, 5, 5, 0], [1, 0, 1]), (3, [1, 0, 5, 0, 1, 1, 0, 5, 5], [1, 1, 0, 1, 0]), (3, [1, 1, 0, 5, 0, 5], [1, 1, 1, 1, 1]), (3, [5, 0, 1, 1, 1, 1, 0, 5, 5], [0, 5, 0, 1, 1, 0]), (4, [0, 1, 0, 1, 1, 1, 1, 0, 1], [1, 1, 0]), (4, [0, 1, 0, 1, 1, 1, 1, 0, 1], [1, 1, 1]), (3, [1, 0, 5, 5, 0, 1, 1], [0, 1, 0, 5, 5]), (4, [5, 0, 1, 1, 1, 1, 1, 0], [5, 0, 5, 5]), (4, [1, 1, 0, 1, 0], [0, 1, 0, 5, 5]), (3, [5, 5, 5, 0, 1], [0, 1, 1, 1])],
  ![(3, [0, 1, 0, 1, 1, 1, 1, 1, 0], [0, 5, 5, 5]), (4, [1, 0, 1, 1, 1], [0, 5, 0, 1]), (4, [1, 1, 0, 5, 5, 0, 1, 1, 1, 1], [0, 5, 0, 1, 0, 1]), (4, [5, 5, 0, 1, 1, 0, 5, 5, 0], [0, 5, 0]), (3, [0, 5, 5, 5, 5], [0, 1, 0, 5, 0, 1]), (3, [0, 5, 5, 0, 1, 1, 1, 1], [0, 1, 0, 1]), (4, [1, 1, 0, 5, 0, 5, 0, 5, 5, 5], [0, 1, 0, 5]), (3, [1, 0, 5, 0, 1], [5, 5, 0, 1, 1]), (3, [0, 1, 0, 5, 0, 1, 0, 5, 0, 1], [0, 1, 0, 5, 0]), (4, [0, 5, 5, 5, 5, 0], [0, 5, 0, 1, 0]), (3, [0, 5, 5, 0, 1], [0, 1, 0, 1, 0]), (3, [0, 1, 1, 1, 0, 1, 0], [0, 5, 5, 0, 1, 0])],
  ![(3, [5, 0, 1, 0, 5, 0, 5, 0], [0, 1, 0, 5]), (4, [1, 1, 1, 1, 0, 5, 5, 0], [0, 1, 0, 5, 0]), (3, [0, 1, 1, 0, 5, 5, 5, 5, 0], [5, 0, 5]), (3, [1, 0, 1, 1, 1, 1, 0, 5, 5, 0, 1], [5, 5, 5, 5]), (4, [0, 1, 0, 1, 1, 1, 1, 0, 1, 0], [1, 0, 1, 1]), (3, [0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 5, 0, 1, 1]), (4, [0, 1, 0, 1, 0, 5, 0], [1, 0, 1, 0, 1]), (4, [0, 1, 0, 5, 0, 5], [0, 1, 0, 1]), (3, [0, 1, 0, 5, 0, 1, 0, 1], [5, 0, 5, 0]), (3, [5, 5, 5, 0, 1, 1], [0, 5, 0, 5, 5, 5]), (3, [0, 5, 5, 0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1]), (4, [0, 5, 0, 5, 0, 1, 1], [1, 0, 1, 0])]
]

private def normalizerCosetWords : Fin 12 → List (Fin 8) :=
![[], [0], [0, 1], [0, 5], [0, 1, 0], [0, 1, 1], [0, 5, 0], [0, 5, 5], [0, 1, 0, 1], [0, 1, 0, 5], [0, 1, 1, 1], [0, 5, 0, 1]]

private def normalizerCosetSteps : Fin 12 → Fin 4 → Fin 12 × Fin 11 :=
![
  ![(1, 1), (0, 1), (1, 1), (0, 1)],
  ![(0, 1), (2, 1), (0, 1), (3, 1)],
  ![(4, 1), (5, 1), (4, 1), (1, 1)],
  ![(6, 1), (1, 1), (6, 1), (7, 1)],
  ![(2, 1), (8, 1), (2, 1), (9, 1)],
  ![(7, 1), (10, 1), (7, 1), (2, 1)],
  ![(3, 1), (11, 1), (3, 1), (10, 4)],
  ![(5, 1), (3, 1), (5, 1), (8, 3)],
  ![(11, 9), (7, 4), (11, 9), (4, 1)],
  ![(10, 9), (4, 1), (10, 9), (11, 1)],
  ![(9, 5), (6, 3), (9, 5), (5, 1)],
  ![(8, 5), (9, 1), (8, 5), (6, 1)]
]

private def rightCosetIndex (i : Fin 144) : Fin 12 × Fin 12 :=
  (Fin.ofNat 12 (i.val / 12), Fin.ofNat 12 (i.val % 12))

private def rightCosetRep (i : Fin 12 × Fin 12) : Perm12 :=
  word (rightCosetWords i.1 i.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem rightCosetSteps_correct (block : Fin 12) : ∀ (offset : Fin 12) (i : Fin 8),
    let step := rightCosetSteps block offset i
    (∀ j ∈ step.2, allowedLowLetter j) ∧
      rightCosetRep (block, offset) * generators i =
        word step.2 * rightCosetRep (rightCosetIndex step.1) := by
  fin_cases block <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem doubleCosetDecompositions_correct (block : Fin 12) : ∀ offset : Fin 12,
    let data := doubleCosetDecompositions block offset
    (∀ j ∈ data.2.1, allowedLowLetter j) ∧ (∀ j ∈ data.2.2, allowedLowLetter j) ∧
      rightCosetRep (block, offset) = word data.2.1 * word (doubleCosetWords data.1) * word data.2.2 := by
  fin_cases block <;> decide

private theorem mem_double_coset_of_mem_ambient {g : Perm12} (hg : g ∈ ambient) :
    ∃ (i : Fin 5) (l r : low), g = l.val * word (doubleCosetWords i) * r.val := by
  let S : Set Perm12 := {a, b, u, v}
  have steps (p : Fin 12 × Fin 12) (s : Perm12) (hs : s ∈ S ∨ s⁻¹ ∈ S) :
      ∃ (q : Fin 12 × Fin 12) (l : low), rightCosetRep p * s = l.val * rightCosetRep q := by
    have he : ∃ i : Fin 8, generators i = s := by
      rcases hs with hs | hs
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin 4, generators (Fin.castLE (by decide : 4 ≤ 8) i) = s⁻¹ := by
          simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with he | he | he | he
          · exact ⟨0, he.symm⟩
          · exact ⟨1, he.symm⟩
          · exact ⟨2, he.symm⟩
          · exact ⟨3, he.symm⟩
        have hInv : ∀ j : Fin 4, generators (Fin.ofNat 8 (j.val + 4)) = (generators (Fin.castLE (by decide : 4 ≤ 8) j))⁻¹ := by decide
        exact ⟨Fin.ofNat 8 (i.val + 4), by rw [hInv, hi, inv_inv]⟩
    obtain ⟨i, rfl⟩ := he
    let step := rightCosetSteps p.1 p.2 i
    have h := rightCosetSteps_correct p.1 p.2 i
    exact ⟨rightCosetIndex step.1, ⟨word step.2, low_word_mem _ h.1⟩, h.2⟩
  obtain ⟨⟨block, offset⟩, l, he⟩ := mem_right_coset_of_schreier_certificate low rightCosetRep S
    ⟨(0, 0), rfl⟩ steps hg
  let d := doubleCosetDecompositions block offset
  obtain ⟨hLeft, hRight, hd⟩ := doubleCosetDecompositions_correct block offset
  let m : low := ⟨word d.2.1, low_word_mem _ hLeft⟩
  let n : low := ⟨word d.2.2, low_word_mem _ hRight⟩
  refine ⟨d.1, l * m, n, ?_⟩
  rw [he, hd]
  change l.val * (m.val * word (doubleCosetWords d.1) * n.val) =
    (l.val * m.val) * word (doubleCosetWords d.1) * n.val
  group

private def bCycle : Subgroup Perm12 := Subgroup.zpowers b
private def bNormalizer : Subgroup Perm12 := Subgroup.normalizer (bCycle : Set Perm12)

private theorem b_order : orderOf b = 11 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem mem_bCycle_iff (g : Perm12) :
    g ∈ bCycle ↔ ∃ k : Fin 11, g = b ^ k.val := by
  rw [bCycle, mem_zpowers_iff_mem_range_orderOf, b_order]
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he.symm⟩, fun ⟨k, he⟩ => ⟨k, k.isLt, he.symm⟩⟩

private theorem bCycle_le_low : bCycle ≤ low := Subgroup.zpowers_le_of_mem b_mem

private theorem b_normalizes_iff (g : Perm12) : g ∈ bNormalizer ↔
    ∃ k : Fin 11, g * b * g⁻¹ = b ^ k.val := by
  rw [← mem_bCycle_iff]
  constructor
  · intro h
    exact (Subgroup.mem_normalizer_iff.mp h b).mp (Subgroup.mem_zpowers b)
  · intro h
    apply Subgroup.mem_normalizer_fintype
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have he := map_zpow (MulAut.conj g).toMonoidHom b j
    change g * b ^ j * g⁻¹ = (g * b * g⁻¹) ^ j at he
    exact he ▸ bCycle.zpow_mem h j

private def lowLetters : Fin 4 → Fin 8 := ![0, 1, 4, 5]

private theorem lowCover {g : Perm12} (hg : g ∈ low) :
    ∃ (i : Fin 12) (l : bNormalizer), g = l.val * word (normalizerCosetWords i) := by
  apply mem_right_coset_of_schreier_certificate bNormalizer (fun i => word (normalizerCosetWords i))
    ({a, b} : Set Perm12) ⟨0, rfl⟩ _ hg
  intro i s hs
  have he : ∃ k : Fin 4, generators (lowLetters k) = s := by
    rcases hs with hs | hs
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inv_eq_iff_eq_inv] at hs
      rcases hs with rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  obtain ⟨k, rfl⟩ := he
  let d := normalizerCosetSteps i k
  let r := word (normalizerCosetWords i) * generators (lowLetters k)
  let t := word (normalizerCosetWords d.1)
  have hc : ∀ (i : Fin 12) (k : Fin 4),
      let d := normalizerCosetSteps i k
      let g := word (normalizerCosetWords i) * generators (lowLetters k) *
        (word (normalizerCosetWords d.1))⁻¹
      g * b * g⁻¹ = b ^ d.2.val := by decide
  exact ⟨d.1, ⟨r * t⁻¹, (b_normalizes_iff _).mpr ⟨d.2, hc i k⟩⟩, by
    change r = (r * t⁻¹) * t
    group⟩

private theorem not_mem_low_of_residue (g : Perm12)
    (h : ∀ i : Fin 12, ∀ k : Fin 11,
      let r := g * (word (normalizerCosetWords i))⁻¹
      r * b * r⁻¹ ≠ b ^ k.val) : g ∉ low := by
  intro hg
  obtain ⟨i, l, he⟩ := lowCover hg
  have hr : g * (word (normalizerCosetWords i))⁻¹ = l.val := by rw [he]; group
  obtain ⟨k, hk⟩ := (b_normalizes_iff _).mp l.property
  exact h i k (hr ▸ hk)

private theorem u_not_mem_low : u ∉ low :=
  not_mem_low_of_residue u (by decide)

private theorem u_conj_b_not_mem_low : u * b * u⁻¹ ∉ low :=
  not_mem_low_of_residue _ (by decide)

private theorem v_conj_a_not_mem_low : v * a * v⁻¹ ∉ low :=
  not_mem_low_of_residue _ (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem low_double_cover {g : Perm12} (hg : g ∈ low) :
    g ∈ bNormalizer ∨ ∃ k : Fin 11, g * (b ^ k.val)⁻¹ * a⁻¹ ∈ bNormalizer := by
  obtain ⟨i, l, he⟩ := lowCover hg
  have hc : ∀ i : Fin 12, i = 0 ∨ ∃ (k j : Fin 11),
      let r := word (normalizerCosetWords i) * (b ^ k.val)⁻¹ * a⁻¹
      r * b * r⁻¹ = b ^ j.val := by decide
  rcases hc i with rfl | ⟨k, j, hj⟩
  · exact Or.inl (by simpa only [he, show word (normalizerCosetWords 0) = 1 from rfl, mul_one]
      using l.property)
  · refine Or.inr ⟨k, ?_⟩
    have hr := bNormalizer.mul_mem l.property ((b_normalizes_iff _).mpr ⟨j, hj⟩)
    rw [he, mul_assoc l.val, mul_assoc l.val]
    exact hr

private theorem centralizes_b_mem_bCycle (g : Perm12) (h : Commute g b) : g ∈ bCycle := by
  have hf : ∀ i : Fin 12, b i = i → i = 3 := by decide
  have hc := congrArg (fun p : Perm12 => p 3) h.eq
  change g (b 3) = b (g 3) at hc
  rw [show b 3 = 3 from rfl] at hc
  have hg3 : g 3 = 3 := hf _ hc.symm
  have horbit : ∀ i : Fin 12, i = 3 ∨ ∃ k : Fin 11, (b ^ k.val) 0 = i := by decide
  obtain h0 | ⟨k, hk⟩ := horbit (g 0)
  · exact ((by decide : (0 : Fin 12) ≠ 3) (g.injective (h0.trans hg3.symm))).elim
  · refine (mem_bCycle_iff _).mpr ⟨k, Equiv.ext fun i => ?_⟩
    rcases horbit i with rfl | ⟨j, rfl⟩
    · exact hg3.trans ((show ∀ m : Fin 11, (b ^ m.val) 3 = 3 from by decide) k).symm
    · have he := congrArg (fun p : Perm12 => p 0) (h.pow_right j.val).eq
      change g ((b ^ j.val) 0) = (b ^ j.val) (g 0) at he
      rw [he, ← hk]
      exact congrArg (fun p : Perm12 => p 0) ((Commute.refl b).pow_pow j.val k.val).eq

private def lowA : low := ⟨a, a_mem⟩
private def lowB : low := ⟨b, b_mem⟩

private theorem low_eq_top (K : Subgroup low) (ha : lowA ∈ K) (hb : lowB ∈ K) : K = ⊤ := by
  apply Subgroup.map_subtype_inj.mp
  rw [← MonoidHom.range_eq_map, low.range_subtype]
  refine le_antisymm (Subgroup.map_subtype_le K) ((Subgroup.closure_le _).mpr ?_)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨lowA, ha, rfl⟩
  · exact ⟨lowB, hb, rfl⟩

private theorem low_eq_top_of_b_and_conjugate (K : Subgroup low) (hb : lowB ∈ K)
    (hc : lowA * lowB * lowA⁻¹ ∈ K) : K = ⊤ := by
  apply low_eq_top K _ hb
  have he : b * b * (a * b * a⁻¹) * (a * b * a⁻¹) * b * b = a := by decide
  exact (Subtype.ext he : lowB * lowB * (lowA * lowB * lowA⁻¹) *
    (lowA * lowB * lowA⁻¹) * lowB * lowB = lowA) ▸
      K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hb hb) hc) hc) hb) hb

set_option maxRecDepth 4096 in
private theorem low_perfect : commutator low = ⊤ := by
  let c : low := ⟨word [0, 1, 0, 1, 1, 1, 1, 0], low_word_mem _ (by decide)⟩
  have he : ⁅c, lowB⁆ ^ (4 : ℕ) = lowB := Subtype.ext (show
    ⁅word [0, 1, 0, 1, 1, 1, 1, 0], b⁆ ^ (4 : ℕ) = b from by decide)
  have hc : ⁅c, lowB⁆ ∈ commutator low := Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) (Subgroup.mem_top c) (Subgroup.mem_top lowB)
  have hb : lowB ∈ commutator low := he ▸ (commutator low).pow_mem hc 4
  exact low_eq_top_of_b_and_conjugate _ hb (Subgroup.Normal.conj_mem inferInstance _ hb lowA)

private theorem a_conj_bPower_not_normalizes (k : Fin 11) (hk : k ≠ 0) :
    a * b ^ k.val * a⁻¹ ∉ bNormalizer := by
  have he : ∀ i j : Fin 11, i ≠ 0 →
      let p := a * b ^ i.val * a⁻¹
      p * b * p⁻¹ ≠ b ^ j.val := by decide
  exact fun h => let ⟨j, hj⟩ := (b_normalizes_iff _).mp h; he k j hk hj

private theorem low_isSimple : IsSimpleGroup low := by
  let _ : Nontrivial low := ⟨⟨lowB, 1, fun h => (by decide : b ≠ 1) (congrArg Subtype.val h)⟩⟩
  let D := bNormalizer.comap low.subtype
  let U := Subgroup.zpowers lowB
  have hU : U ≤ D := by
    refine Subgroup.zpowers_le_of_mem ?_
    exact bCycle.le_normalizer (Subgroup.mem_zpowers b)
  refine ⟨fun N hN => ?_⟩
  let _ : N.Normal := hN
  by_cases hn : N ≤ D
  · apply Or.inl
    have htriv (x : low) (hx : x ∈ N) (hu : x.val ∈ bCycle) : x = 1 := by
      obtain ⟨k, hk⟩ := (mem_bCycle_iff _).mp hu
      by_cases h0 : k = 0
      · subst k
        exact Subtype.ext (hk.trans (pow_zero b))
      have hy : a * b ^ k.val * a⁻¹ ∈ bNormalizer := by
        rw [← hk]
        exact hn (hN.conj_mem x hx lowA)
      exact (a_conj_bPower_not_normalizes k h0 hy).elim
    refine N.eq_bot_iff_forall.mpr fun x hx => ?_
    have hxb : ⁅x, lowB⁆ ∈ N := by
      have he : ⁅x, lowB⁆ = x * (lowB * x⁻¹ * lowB⁻¹) := by
        rw [commutatorElement_def, mul_assoc x, mul_assoc x]
      rw [he]
      exact N.mul_mem hx (hN.conj_mem x⁻¹ (N.inv_mem hx) lowB)
    have hxc : (⁅x, lowB⁆ : low).val ∈ bCycle := by
      change x.val * b * x.val⁻¹ * b⁻¹ ∈ bCycle
      exact bCycle.mul_mem ((Subgroup.mem_normalizer_iff.mp (hn hx) b).mp
        (Subgroup.mem_zpowers b)) (bCycle.inv_mem (Subgroup.mem_zpowers b))
    have hc : Commute x lowB := commutatorElement_eq_one_iff_commute.mp (htriv _ hxb hxc)
    exact htriv x hx (centralizes_b_mem_bCycle x.val (hc.map low.subtype))
  · apply Or.inr
    have hbD : lowB ∈ D := hU (Subgroup.mem_zpowers lowB)
    have hsup : N ⊔ D = ⊤ := by
      obtain ⟨x, hx, hxD⟩ := SetLike.not_le_iff_exists.mp hn
      rcases low_double_cover x.property with h | ⟨k, hk⟩
      · exact (hxD h).elim
      apply low_eq_top (N ⊔ D) _ (Subgroup.mem_sup_right hbD)
      have hd : x * (lowB ^ k.val)⁻¹ * lowA⁻¹ ∈ D := hk
      have hh := (N ⊔ D).mul_mem ((N ⊔ D).inv_mem (Subgroup.mem_sup_right hd))
        ((N ⊔ D).mul_mem (Subgroup.mem_sup_left hx)
          ((N ⊔ D).inv_mem ((N ⊔ D).pow_mem (Subgroup.mem_sup_right hbD) k.val)))
      have he : (x * (lowB ^ k.val)⁻¹ * lowA⁻¹)⁻¹ * (x * (lowB ^ k.val)⁻¹) = lowA := by group
      exact he ▸ hh
    have hsupU : N ⊔ U = ⊤ := by
      have ha : lowA ∈ N ⊔ D := hsup.symm ▸ Subgroup.mem_top lowA
      obtain ⟨n, hn', d, hd, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
      apply low_eq_top_of_b_and_conjugate _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers lowB))
      have hdU : d * lowB * d⁻¹ ∈ U := by
        have hdc : d.val * b * d.val⁻¹ ∈ bCycle :=
          (Subgroup.mem_normalizer_iff.mp hd b).mp (Subgroup.mem_zpowers b)
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hdc
        exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
      have he' : lowA * lowB * lowA⁻¹ = n * (d * lowB * d⁻¹) * n⁻¹ := by rw [← he]; group
      rw [he']
      exact (N ⊔ U).mul_mem ((N ⊔ U).mul_mem (Subgroup.mem_sup_left hn') (Subgroup.mem_sup_right hdU))
        ((N ⊔ U).inv_mem (Subgroup.mem_sup_left hn'))
    have h := hN.commutator_le_of_self_sup_commutative_eq_top hsupU (inferInstance : IsMulCommutative U)
    exact top_unique (low_perfect ▸ h)

private def leftMid : Subgroup Perm12 := Subgroup.closure {a, b, u}
private def rightMid : Subgroup Perm12 := Subgroup.closure {a, b, v}

private theorem low_le_leftMid : low ≤ leftMid := Subgroup.closure_mono (by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto)
private theorem low_le_rightMid : low ≤ rightMid := Subgroup.closure_mono (by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto)
private theorem leftMid_le_ambient : leftMid ≤ ambient := Subgroup.closure_mono (by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto)
private theorem rightMid_le_ambient : rightMid ≤ ambient := Subgroup.closure_mono (by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto)
private theorem low_le_ambient : low ≤ ambient := low_le_leftMid.trans leftMid_le_ambient
private theorem u_mem_leftMid : u ∈ leftMid := Subgroup.subset_closure (by simp)
private theorem v_mem_rightMid : v ∈ rightMid := Subgroup.subset_closure (by simp)

private theorem v_not_mem_leftMid : v ∉ leftMid := by
  have hf : leftMid ≤ MulAction.stabilizer Perm12 (3 : Fin 12) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  exact fun h => (by decide : v 3 ≠ 3) (hf h)

private def wordOver (d : Perm12) : List (Fin 6) → Perm12
  | [] => 1
  | x :: xs => (![a, b, d, a⁻¹, b⁻¹, d⁻¹] : Fin 6 → Perm12) x * wordOver d xs

private theorem wordOver_mem (R : Subgroup Perm12) {d : Perm12} (ha : a ∈ R)
    (hb : b ∈ R) (hd : d ∈ R) (w : List (Fin 6)) : wordOver d w ∈ R := by
  induction w with
  | nil => exact R.one_mem
  | cons i w ih =>
    refine R.mul_mem ?_ ih
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · exact R.inv_mem ha
    · exact R.inv_mem hb
    · exact R.inv_mem hd

private theorem both_generators_of_outside_rep {R : Subgroup Perm12} (hl : low ≤ R)
    {i : Fin 5} (hi : i = 3 ∨ i = 4) (hd : word (doubleCosetWords i) ∈ R) : u ∈ R ∧ v ∈ R := by
  let d := word (doubleCosetWords i)
  have hw (w : List (Fin 6)) := wordOver_mem R (hl a_mem) (hl b_mem) hd w
  rcases hi with rfl | rfl
  · exact ⟨(by decide : wordOver (word (doubleCosetWords 3)) [1, 0, 5, 1, 1, 2, 2, 1] = u) ▸ hw _,
      (by decide : wordOver (word (doubleCosetWords 3)) [4, 0, 2, 1, 1, 0, 5, 1, 2] = v) ▸ hw _⟩
  · exact ⟨(by decide : wordOver (word (doubleCosetWords 4)) [5, 1, 0, 1, 0, 5, 4, 5] = u) ▸ hw _,
      (by decide : wordOver (word (doubleCosetWords 4)) [0, 1, 2, 4, 5, 5, 1, 1, 2] = v) ▸ hw _⟩

private theorem perm_interval_cases (R : Subgroup Perm12) (hl : low ≤ R) (ht : R ≤ ambient) :
    R = low ∨ R = leftMid ∨ R = rightMid ∨ R = ambient := by
  have hm {g : Perm12} (hg : g ∈ R) :
      g ∈ low ∨ (u ∈ R ∧ g ∈ leftMid) ∨ (v ∈ R ∧ g ∈ rightMid) ∨ (u ∈ R ∧ v ∈ R) := by
    obtain ⟨i, l, r, he⟩ := mem_double_coset_of_mem_ambient (ht hg)
    have hd : word (doubleCosetWords i) ∈ R := by
      have h := R.mul_mem (R.mul_mem (R.inv_mem (hl l.property)) hg)
        (R.inv_mem (hl r.property))
      have he' : l.val⁻¹ * g * r.val⁻¹ = word (doubleCosetWords i) := by rw [he]; group
      exact he' ▸ h
    have hlr (K : Subgroup Perm12) (hK : low ≤ K) (h : word (doubleCosetWords i) ∈ K) : g ∈ K :=
      he ▸ K.mul_mem (K.mul_mem (hK l.property) h) (hK r.property)
    fin_cases i
    · exact Or.inl (hlr low le_rfl low.one_mem)
    · exact Or.inr (Or.inl ⟨hd, hlr leftMid low_le_leftMid u_mem_leftMid⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hd, hlr rightMid low_le_rightMid v_mem_rightMid⟩))
    · exact Or.inr (Or.inr (Or.inr (both_generators_of_outside_rep hl (Or.inl rfl) hd)))
    · exact Or.inr (Or.inr (Or.inr (both_generators_of_outside_rep hl (Or.inr rfl) hd)))
  have hleft (hu : u ∈ R) : leftMid ≤ R := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hl a_mem
    · exact hl b_mem
    · exact hu
  have hright (hv : v ∈ R) : rightMid ≤ R := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hl a_mem
    · exact hl b_mem
    · exact hv
  by_cases hu : u ∈ R
  · by_cases hv : v ∈ R
    · refine Or.inr (Or.inr (Or.inr (le_antisymm ht ((Subgroup.closure_le _).mpr ?_))))
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hl a_mem
      · exact hl b_mem
      · exact hu
      · exact hv
    · refine Or.inr (Or.inl (le_antisymm ?_ (hleft hu)))
      intro g hg
      rcases hm hg with h | h | h | h
      · exact low_le_leftMid h
      · exact h.2
      · exact (hv h.1).elim
      · exact (hv h.2).elim
  · by_cases hv : v ∈ R
    · refine Or.inr (Or.inr (Or.inl (le_antisymm ?_ (hright hv))))
      intro g hg
      rcases hm hg with h | h | h | h
      · exact low_le_rightMid h
      · exact (hu h.1).elim
      · exact h.2
      · exact (hu h.1).elim
    · refine Or.inl (le_antisymm ?_ hl)
      intro g hg
      rcases hm hg with h | h | h | h
      · exact h
      · exact (hu h.1).elim
      · exact (hv h.1).elim
      · exact (hu h.1).elim

private def rightMidCoset (i : Fin 12 × Fin 12) : Prop :=
  (doubleCosetDecompositions i.1 i.2).1 = 0 ∨ (doubleCosetDecompositions i.1 i.2).1 = 2

private def rightMidLetters : Fin 6 → Fin 8 := ![0, 1, 3, 4, 5, 7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem rightMidCoset_step (block : Fin 12) : ∀ (offset : Fin 12) (k : Fin 6),
    let target := rightCosetIndex (rightCosetSteps block offset (rightMidLetters k)).1
    let d := (doubleCosetDecompositions block offset).1
    let e := (doubleCosetDecompositions target.1 target.2).1
    (d = 0 ∨ d = 2) → (e = 0 ∨ e = 2) := by
  fin_cases block <;> decide

private theorem u_not_mem_rightMid : u ∉ rightMid := by
  let I := {i : Fin 12 × Fin 12 // rightMidCoset i}
  let reps : I → Perm12 := fun i => rightCosetRep i.val
  let S : Set Perm12 := {a, b, v}
  have step (i : I) (s : Perm12) (hs : s ∈ S ∨ s⁻¹ ∈ S) :
      ∃ (j : I) (l : low), reps i * s = l.val * reps j := by
    have he : ∃ k : Fin 6, generators (rightMidLetters k) = s := by
      rcases hs with hs | hs
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, inv_eq_iff_eq_inv] at hs
        rcases hs with rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
    obtain ⟨k, rfl⟩ := he
    let d := rightCosetSteps i.val.1 i.val.2 (rightMidLetters k)
    have h := rightCosetSteps_correct i.val.1 i.val.2 (rightMidLetters k)
    exact ⟨⟨rightCosetIndex d.1, rightMidCoset_step i.val.1 i.val.2 k i.property⟩,
      ⟨word d.2, low_word_mem _ h.1⟩, h.2⟩
  intro hu
  obtain ⟨i, l, he⟩ := mem_right_coset_of_schreier_certificate low reps S
    ⟨⟨(0, 0), Or.inl rfl⟩, rfl⟩ step hu
  obtain ⟨hleft, hright, hrep⟩ := doubleCosetDecompositions_correct i.val.1 i.val.2
  let d := doubleCosetDecompositions i.val.1 i.val.2
  have hue : u = l.val * (word d.2.1 * word (doubleCosetWords d.1) * word d.2.2) := by
    change u = l.val * rightCosetRep i.val at he
    rw [he, hrep]
  have hleft' := low_word_mem _ hleft
  have hright' := low_word_mem _ hright
  rcases i.property with h0 | h2
  · change d.1 = 0 at h0
    rw [h0, show word (doubleCosetWords 0) = 1 from rfl, mul_one] at hue
    exact u_not_mem_low (hue ▸ low.mul_mem l.property (low.mul_mem hleft' hright'))
  · change d.1 = 2 at h2
    rw [h2, show word (doubleCosetWords 2) = v from by decide] at hue
    have hl := low_le_leftMid (low.mul_mem l.property hleft')
    have hr := low_le_leftMid (low.inv_mem hright')
    have hm := leftMid.mul_mem (leftMid.mul_mem (leftMid.inv_mem hl) u_mem_leftMid) hr
    have h : (l.val * word d.2.1)⁻¹ * u * (word d.2.2)⁻¹ = v := by rw [hue]; group
    exact v_not_mem_leftMid (h ▸ hm)

private abbrev T := ambient
private abbrev L := low.subgroupOf ambient
private abbrev B := leftMid.subgroupOf ambient
private abbrev C := rightMid.subgroupOf ambient

private def aT : T := ⟨a, low_le_ambient a_mem⟩
private def bT : T := ⟨b, low_le_ambient b_mem⟩
private def uT : T := ⟨u, leftMid_le_ambient u_mem_leftMid⟩
private def vT : T := ⟨v, rightMid_le_ambient v_mem_rightMid⟩

private theorem l_le_b : L ≤ B := Subgroup.subgroupOf_mono ambient low_le_leftMid
private theorem l_le_c : L ≤ C := Subgroup.subgroupOf_mono ambient low_le_rightMid

private theorem b_not_le_c : ¬ B ≤ C := fun h => u_not_mem_rightMid (h (show uT ∈ B from u_mem_leftMid))
private theorem c_not_le_b : ¬ C ≤ B := fun h => v_not_mem_leftMid (h (show vT ∈ C from v_mem_rightMid))

private theorem l_lt_b : L < B := lt_of_le_not_ge l_le_b
  (fun h => u_not_mem_low (h (show uT ∈ B from u_mem_leftMid)))

private theorem l_lt_c : L < C := lt_of_le_not_ge l_le_c
  (fun h => c_not_le_b (h.trans l_le_b))

private theorem overgroup_cases (K : Subgroup T) (h : L ≤ K) :
    K = L ∨ K = B ∨ K = C ∨ K = ⊤ := by
  have he : L.map T.subtype = low := Subgroup.map_subgroupOf_eq_of_le low_le_ambient
  have hl : low ≤ K.map T.subtype := he ▸ Subgroup.map_mono (f := T.subtype) h
  rcases perm_interval_cases _ hl (Subgroup.map_subtype_le K) with hK | hK | hK | hK
  · exact Or.inl (Subgroup.map_subtype_inj.mp (hK.trans he.symm))
  · exact Or.inr (Or.inl (Subgroup.map_subtype_inj.mp
      (hK.trans (Subgroup.map_subgroupOf_eq_of_le leftMid_le_ambient).symm)))
  · exact Or.inr (Or.inr (Or.inl (Subgroup.map_subtype_inj.mp
      (hK.trans (Subgroup.map_subgroupOf_eq_of_le rightMid_le_ambient).symm))))
  · refine Or.inr (Or.inr (Or.inr (Subgroup.map_subtype_inj.mp ?_)))
    rwa [← MonoidHom.range_eq_map, T.range_subtype]

private theorem inf_b_c : B ⊓ C = L := by
  rcases overgroup_cases (B ⊓ C) (le_inf l_le_b l_le_c) with h | h | h | h
  · exact h
  · exact (b_not_le_c (h ▸ inf_le_right)).elim
  · exact (c_not_le_b (h ▸ inf_le_left)).elim
  · exact (b_not_le_c (le_top.trans (h ▸ inf_le_right : (⊤ : Subgroup T) ≤ C))).elim

private theorem l_not_normal_b : ¬ (L.subgroupOf B).Normal := by
  intro h
  let x : B := ⟨bT, l_le_b (show bT ∈ L from b_mem)⟩
  let g : B := ⟨uT, u_mem_leftMid⟩
  have hx : x ∈ L.subgroupOf B := b_mem
  exact u_conj_b_not_mem_low (h.conj_mem x hx g)

private theorem l_not_normal_c : ¬ (L.subgroupOf C).Normal := by
  intro h
  let x : C := ⟨aT, l_le_c (show aT ∈ L from a_mem)⟩
  let g : C := ⟨vT, v_mem_rightMid⟩
  have hx : x ∈ L.subgroupOf C := a_mem
  exact v_conj_a_not_mem_low (h.conj_mem x hx g)

private theorem ambient_even : ambient ≤ alternatingGroup (Fin 12) := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    change Equiv.Perm.sign _ = 1 <;> decide

private theorem centralizer_extra (x : T) (hx : x.val = u ∨ x.val = v) :
    Subgroup.centralizer {l : T | l ∈ L ∧ x * l * x⁻¹ ∈ L} = ⊥ := by
  apply bot_unique
  intro p hp
  have hm : p.val ∈ Subgroup.centralizer
      {l : Perm12 | l ∈ low ∧ x.val * l * x.val⁻¹ ∈ low} := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro l ⟨hl, hxl⟩
    let l' : T := ⟨l, low_le_ambient hl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hp l' ⟨hl, hxl⟩)
  have hb : p.val ∈ alternatingGroup (Fin 12) := ambient_even p.property
  have hbot : p.val ∈ (⊥ : Subgroup Perm12) := by
    rcases hx with hx | hx
    · rw [hx] at hm
      exact centralizer_alternating_of_u ▸ ⟨hm, hb⟩
    · rw [hx] at hm
      exact centralizer_alternating_of_v ▸ ⟨hm, hb⟩
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hbot))

private theorem overgroup_le_of_generators {K Q : Subgroup T}
    (hl : L ≤ K) (hlq : L ≤ Q) (hu : uT ∈ K → uT ∈ Q) (hv : vT ∈ K → vT ∈ Q) :
    K ≤ Q := by
  have ha : a ∈ Q.map T.subtype := ⟨aT, hlq (show aT ∈ L from a_mem), rfl⟩
  have hb : b ∈ Q.map T.subtype := ⟨bT, hlq (show bT ∈ L from b_mem), rfl⟩
  rcases overgroup_cases K hl with rfl | rfl | rfl | rfl
  · exact hlq
  all_goals
    apply Subgroup.map_subtype_le_map_subtype.mp
    first
    | rw [show B.map T.subtype = leftMid from Subgroup.map_subgroupOf_eq_of_le leftMid_le_ambient]
    | rw [show C.map T.subtype = rightMid from Subgroup.map_subgroupOf_eq_of_le rightMid_le_ambient]
    | rw [← MonoidHom.range_eq_map, T.range_subtype]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | hg
    · exact ha
    · exact hb
    · first
      | subst g
        first
        | exact ⟨uT, hu (show uT ∈ B from u_mem_leftMid), rfl⟩
        | exact ⟨vT, hv (show vT ∈ C from v_mem_rightMid), rfl⟩
      | rcases hg with rfl | rfl
        · exact ⟨uT, hu (Subgroup.mem_top _), rfl⟩
        · exact ⟨vT, hv (Subgroup.mem_top _), rfl⟩

private theorem overgroup_hom_rigid (K : Subgroup T) (hLK : L ≤ K) (f : K →* T)
    (hfix : ∀ l : L, f ⟨l.val, hLK l.property⟩ = l.val) (k : K) : f k = k.val := by
  let S : Set K := {x | x.val.val = u ∨ x.val.val = v}
  let R := Subgroup.closure ((L.subgroupOf K : Set K) ∪ S)
  have hR : R = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [← MonoidHom.range_eq_map, K.range_subtype]
    refine le_antisymm (Subgroup.map_subtype_le R)
      (overgroup_le_of_generators hLK ?_ ?_ ?_)
    · intro g hg
      exact ⟨⟨g, hLK hg⟩, Subgroup.subset_closure (Or.inl hg), rfl⟩
    · intro hg
      exact ⟨⟨uT, hg⟩, Subgroup.subset_closure (Or.inr (Or.inl rfl)), rfl⟩
    · intro hg
      exact ⟨⟨vT, hg⟩, Subgroup.subset_closure (Or.inr (Or.inr rfl)), rfl⟩
  have he := hom_eq_inclusion_of_trivial_centralizers hLK S hR
    (fun x hx => centralizer_extra x.val hx) f hfix
  exact DFunLike.congr_fun he k

private theorem overgroup_simple (K : Subgroup T) (hK : L ≤ K) :
    IsSimpleGroup K ∧ ¬ IsMulCommutative K := by
  let _ : IsSimpleGroup low := low_isSimple
  let _ : IsSimpleGroup L := (Subgroup.subgroupOfEquivOfLe low_le_ambient).isSimpleGroup
  have hs := simple_overgroups_of_rigid_diamond L B C l_lt_b l_lt_c b_not_le_c c_not_le_b
    inf_b_c overgroup_cases l_not_normal_b l_not_normal_c overgroup_hom_rigid K hK
  refine ⟨hs, fun h => ?_⟩
  let _ : IsMulCommutative K := h
  have he := mul_comm' (⟨aT, hK (show aT ∈ L from a_mem)⟩ : K)
    (⟨bT, hK (show bT ∈ L from b_mem)⟩ : K)
  exact (by decide : a * b ≠ b * a) (congrArg (fun x : K => x.val.val) he)

private theorem interval_is_diamond : Nonempty (Set.Icc L (⊤ : Subgroup T) ≃o Finset (Fin 2)) := by
  let f (s : Finset (Fin 2)) : Set.Icc L (⊤ : Subgroup T) :=
    if 0 ∈ s then if 1 ∈ s then ⟨⊤, le_top, le_rfl⟩ else ⟨B, l_le_b, le_top⟩
    else if 1 ∈ s then ⟨C, l_le_c, le_top⟩ else ⟨L, le_rfl, le_top⟩
  have hf₀ : (f ∅).val = L := rfl
  have hf₁ : (f {0}).val = B := rfl
  have hf₂ : (f {1}).val = C := rfl
  have hf₃ : (f Finset.univ).val = ⊤ := rfl
  have hcases : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
  have htopB : ¬ (⊤ : Subgroup T) ≤ B := fun h => c_not_le_b (le_top.trans h)
  have htopC : ¬ (⊤ : Subgroup T) ≤ C := fun h => b_not_le_c (le_top.trans h)
  have htopL : ¬ (⊤ : Subgroup T) ≤ L := fun h => htopB (h.trans l_le_b)
  let e : Finset (Fin 2) ↪o Set.Icc L (⊤ : Subgroup T) :=
    OrderEmbedding.ofMapLEIff f (fun x y => by
      change (f x).val ≤ (f y).val ↔ x ≤ y
      rcases hcases x with rfl | rfl | rfl | rfl <;>
        rcases hcases y with rfl | rfl | rfl | rfl <;>
        simp only [hf₀, hf₁, hf₂, hf₃]
      all_goals first
        | exact iff_of_true (by first | exact le_rfl | exact le_top | exact l_le_b | exact l_le_c) (by decide)
        | refine iff_of_false ?_ (by decide)
          first
          | exact not_le_of_gt l_lt_b
          | exact not_le_of_gt l_lt_c
          | exact b_not_le_c
          | exact c_not_le_b
          | exact htopB
          | exact htopC
          | exact htopL)
  have hsurj : Function.Surjective e := by
    intro K
    rcases overgroup_cases K.val K.property.1 with h | h | h | h
    · exact ⟨∅, Subtype.ext (hf₀.trans h.symm)⟩
    · exact ⟨{0}, Subtype.ext (hf₁.trans h.symm)⟩
    · exact ⟨{1}, Subtype.ext (hf₂.trans h.symm)⟩
    · exact ⟨Finset.univ, Subtype.ext (hf₃.trans h.symm)⟩
  exact ⟨(OrderIso.ofSurjective e hsurj).symm⟩

theorem square_exists : ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
    Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o P4) :=
  exists_square_of_rigid_simple_diamond L interval_is_diamond overgroup_simple
    (conjugationExtensionsRigid_of_hom_rigidity L overgroup_simple overgroup_hom_rigid)

end M12Witness

end OMA.P282683

theorem OMA.solution : type_of% @OMA.S_mo_282683.main :=
  OMA.P282683.M12Witness.square_exists
