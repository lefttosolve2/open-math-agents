import OMAReductions.R_arxiv_2503_08406_R1_H2_R2

open scoped BigOperators
open Polynomial

namespace ResilientSupport

private noncomputable def supportPolynomial {n : ℕ} (a : Finset (Fin n)) : ℚ[X] :=
  ∏ i ∈ a, (X - C ((i.val + 1 : ℕ) : ℚ))

private theorem supportPolynomial_degree {n : ℕ} (a : Finset (Fin n)) :
    (supportPolynomial a).natDegree ≤ a.card := by
  unfold supportPolynomial
  exact (natDegree_prod_le _ _).trans (by simp only [natDegree_X_sub_C, Finset.sum_const,
    nsmul_eq_mul, mul_one, Nat.cast_id, le_refl])

private theorem supportPolynomial_eval_eq_zero {n : ℕ} (a : Finset (Fin n)) (x : ℕ) :
    (supportPolynomial a).eval (x : ℚ) = 0 ↔ ∃ i ∈ a, x = i.val + 1 := by
  simp only [supportPolynomial, eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X,
    eval_C, sub_eq_zero, Nat.cast_inj]

-- All vertex labels are positive, so zero can fill either unused evaluation slot.
private theorem pair_labels {n : ℕ} (b : Finset (Fin n)) (hb : b.card ≤ 2) :
    ∃ x y : ℕ, ∀ i : Fin n, i ∈ b ↔ x = i.val + 1 ∨ y = i.val + 1 := by
  have hcard : b.card = 0 ∨ b.card = 1 ∨ b.card = 2 := by omega
  rcases hcard with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨0, 0, by simp⟩
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨j.val + 1, 0, fun i ↦ by simp [Fin.ext_iff, eq_comm]⟩
  · obtain ⟨j, k, _, rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨j.val + 1, k.val + 1, fun i ↦ by simp [Fin.ext_iff, eq_comm]⟩

private def pairCoeffs (r : ℕ) (p : ℚ[X]) : Sym2 (Fin (r + 1)) → ℚ :=
  Sym2.lift ⟨fun i j ↦ p.coeff i.val * p.coeff j.val, fun _ _ ↦ mul_comm _ _⟩

private noncomputable def pairEval (r : ℕ) (x y : ℚ) :
    (Sym2 (Fin (r + 1)) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
    (x ^ i.val * y ^ j.val) • LinearMap.proj (s(i, j))

private theorem pairEval_pairCoeffs {r : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ r) (x y : ℚ) :
    pairEval r x y (pairCoeffs r p) = p.eval x * p.eval y := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp) x,
    p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp) y]
  simp only [pairEval, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    pairCoeffs, Sym2.lift_mk, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The set-pairs bound when every second set has at most two elements. -/
theorem card_le_choose_of_set_pairs {n r : ℕ} (A : Finset (Finset (Fin n)))
    (b : Finset (Fin n) → Finset (Fin n)) (ha : ∀ a ∈ A, a.card ≤ r)
    (hb : ∀ a ∈ A, (b a).card ≤ 2) (hd : ∀ a ∈ A, Disjoint a (b a))
    (hc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬Disjoint i (b j)) :
    A.card ≤ (r + 2).choose 2 := by
  classical
  let v (a : ↥A) := pairCoeffs r (supportPolynomial a.val)
  have hv : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g h i hi
    obtain ⟨x, y, hlabels⟩ := pair_labels (b i.val) (hb i.val i.prop)
    let ev := pairEval r (x : ℚ) (y : ℚ)
    have hz (j : ↥A) : ev (v j) = 0 ↔ ¬Disjoint j.val (b i.val) := by
      change pairEval r (x : ℚ) (y : ℚ) (pairCoeffs r (supportPolynomial j.val)) = 0 ↔ _
      rw [pairEval_pairCoeffs ((supportPolynomial_degree j.val).trans (ha j.val j.prop)),
        mul_eq_zero, supportPolynomial_eval_eq_zero, supportPolynomial_eval_eq_zero,
        Finset.not_disjoint_iff]
      simp only [hlabels, and_or_left, exists_or]
    have he := congrArg ev h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at he
    · have hne : ev (v i) ≠ 0 := fun hzero ↦ (hz i).mp hzero (hd i.val i.prop)
      simpa only [map_smul, smul_eq_mul, mul_eq_zero, hne, or_false] using he
    · intro j _ hji
      rw [map_smul, (hz j).mpr (hc j.val j.prop i.val i.prop (fun hji' ↦ hji (Subtype.ext hji'))),
        smul_zero]
  simpa [Module.finrank_pi, Sym2.card] using hv.fintype_card_le_finrank

end ResilientSupport

namespace ResilientSupport
open OMA.S_arxiv_2503_08406

def Avoids {n : ℕ} (A : Finset (Finset (Fin n))) : Prop :=
  ∀ D : Finset (Fin n), D.card ≤ 2 → ∃ S ∈ A, Disjoint S D

theorem select_minimal {n : ℕ} (F : Finset (Finset (Fin n))) (hf : Avoids F) :
    ∃ A ⊆ F, Avoids A ∧ ∃ B : Finset (Fin n) → Finset (Fin n),
      (∀ S ∈ A, (B S).card ≤ 2 ∧ Disjoint S (B S)) ∧
      ∀ S ∈ A, ∀ T ∈ A, S ≠ T → ¬ Disjoint S (B T) := by
  classical
  let choices := F.powerset.filter Avoids
  have hF : F ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hf⟩
  obtain ⟨A,hA,hmin⟩ := choices.exists_min_image Finset.card ⟨F,hF⟩
  obtain ⟨hsub,hcov⟩ := Finset.mem_filter.mp hA
  have hsub' := Finset.mem_powerset.mp hsub
  have privatePair (S : Finset (Fin n)) (hs : S ∈ A) : ∃ D : Finset (Fin n),
      D.card ≤ 2 ∧ Disjoint S D ∧ ∀ T ∈ A, T ≠ S → ¬ Disjoint T D := by
    have bad : ¬ Avoids (A.erase S) := by
      intro h
      have hem : A.erase S ∈ choices := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans hsub'),h⟩
      exact (Finset.card_erase_lt_of_mem hs).not_ge (hmin _ hem)
    unfold Avoids at bad
    push Not at bad
    obtain ⟨D,hd,hD⟩ := bad
    obtain ⟨T,ht,htd⟩ := hcov D hd
    have eq : T=S := by
      by_contra hne
      exact hD T (Finset.mem_erase.mpr ⟨hne,ht⟩) htd
    exact ⟨D,hd,eq ▸ htd,fun U hu hne => hD U (Finset.mem_erase.mpr ⟨hne,hu⟩)⟩
  let B := fun S => if hs : S∈A then (privatePair S hs).choose else ∅
  have spec (S) (hs : S∈A) : (B S).card≤2 ∧ Disjoint S (B S) ∧ ∀ T∈A, T≠S → ¬Disjoint T (B S) := by
    simpa only [B,dif_pos hs] using (privatePair S hs).choose_spec
  exact ⟨A,hsub',hcov,B,fun S hs => ⟨(spec S hs).1,(spec S hs).2.1⟩,
    fun S hs T ht hne => (spec T ht).2.2 S hs hne⟩

noncomputable def supports {n : ℕ} (F : Finset (Finset (Fin n))) (s : ℕ) : Finset (Finset (Fin n)) :=
  open Classical in ((F.powerset.filter fun M => IsMatching F M ∧ M.card=s).image (fun M => M.biUnion id))

theorem mem_supports {n s : ℕ} {F : Finset (Finset (Fin n))} {S} : S∈supports F s ↔
    ∃ M, IsMatching F M ∧ M.card=s ∧ S=M.biUnion id := by
  classical
  simp only [supports,Finset.mem_image,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨M,⟨_,h,c⟩,eq⟩; exact ⟨M,h,c,eq.symm⟩
  · rintro ⟨M,h,c,eq⟩; exact ⟨M,⟨h.1,h,c⟩,eq.symm⟩

theorem avoids_supports {n s : ℕ} {F : Finset (Finset (Fin n))} (h : IsResilient F s) : Avoids (supports F s) := by
  intro D hd
  obtain ⟨M,hm,hc,hD⟩ := h D hd
  refine ⟨_,mem_supports.mpr ⟨M,hm,hc,rfl⟩,Finset.disjoint_left.mpr ?_⟩
  intro x hx hxD
  obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (hD e he) hxe hxD

theorem card_support {n s : ℕ} {F : Finset (Finset (Fin n))} (uniform : ∀ e∈F,e.card=3)
    {S} (hS : S∈supports F s) : S.card=3*s := by
  obtain ⟨M,hm,hc,rfl⟩ := mem_supports.mp hS
  rw [Finset.card_biUnion (by exact hm.2)]
  simp only [id_eq]
  rw [Finset.sum_congr rfl (fun e he => uniform e (hm.1 he))]
  simp [hc,Nat.mul_comm]
end ResilientSupport

namespace ResilientSupport
open OMA.S_arxiv_2503_08406

theorem hits {n s : ℕ} {F : Finset (Finset (Fin n))} (h3 : ∀ e∈F,e.card=3)
    (hm : HasMatchingNumber F s) {S} (hS : S∈supports F s) {e} (he : e∈F) :
    ¬ Disjoint e S := by
  obtain ⟨M,hM,hc,rfl⟩ := mem_supports.mp hS
  intro hd
  have hd' (f) (hf : f∈M) : Disjoint e f := Finset.disjoint_of_subset_right
    (fun x hx => Finset.mem_biUnion.mpr ⟨f,hf,hx⟩) hd
  have hne : e ∉ M := by
    intro heM
    have hz : e=∅ := disjoint_self.mp (hd' e heM)
    simpa [hz] using h3 e he
  have hi : IsMatching F (insert e M) := by
    refine ⟨Finset.insert_subset he hM.1,?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hae|haM <;> rcases Finset.mem_insert.mp hb with hbe|hbM
    · exact (hab (hae.trans hbe.symm)).elim
    · exact hae ▸ hd' _ hbM
    · exact hbe ▸ (hd' _ haM).symm
    · exact hM.2 a haM b hbM hab
  have hx := hm.2 (show (insert e M).card ∈ {k | ∃ M, IsMatching F M ∧ M.card=k} from ⟨_,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem hne,hc] at hx
  omega

theorem contained {n s : ℕ} {F A : Finset (Finset (Fin n))}
    (h3 : ∀ e∈F,e.card=3) (hm : HasMatchingNumber F s)
    (hA : A ⊆ supports F s) (hc : Avoids A) {e} (he : e∈F) : e ⊆ A.biUnion id := by
  intro x hx
  by_contra hxU
  have hcard := Finset.card_erase_of_mem hx
  obtain ⟨S,hS,hd⟩ := hc (e.erase x) (by rw [hcard,h3 e he])
  apply hits h3 hm (hA hS) he
  apply Finset.disjoint_left.mpr
  intro y hy hys
  by_cases heq : y=x
  · exact hxU (heq ▸ Finset.mem_biUnion.mpr ⟨S,hS,hys⟩)
  · exact Finset.disjoint_left.mp hd hys (Finset.mem_erase.mpr ⟨heq,hy⟩)

theorem overlap {n s : ℕ} {F : Finset (Finset (Fin n))}
    (h3 : ∀ e∈F,e.card=3) (hm : HasMatchingNumber F s) {R S}
    (hR : R∈supports F s) (hS : S∈supports F s) : s ≤ (S∩R).card := by
  classical
  obtain ⟨M,hM,hc,rfl⟩ := mem_supports.mp hS
  have ex (e) (he : e∈M) := Finset.not_disjoint_iff.mp (hits h3 hm hR (hM.1 he))
  let f := fun (e : ↥M) => (ex e.val e.property).choose
  have spec (e : ↥M) : f e∈e.val ∧ f e∈R := (ex e.val e.property).choose_spec
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hd := hM.2 _ a.property _ b.property (fun eq => hne (Subtype.ext eq))
    exact Finset.disjoint_left.mp hd (spec a).1 (hab ▸ (spec b).1)
  let g (e : ↥M) : ↥(M.biUnion id ∩ R) :=
    ⟨f e,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,e.property,(spec e).1⟩,(spec e).2⟩⟩
  simpa only [Fintype.card_coe,hc] using Fintype.card_le_of_injective g (fun a b heq => inj (congrArg Subtype.val heq))

theorem union_bound {n s : ℕ} {F A : Finset (Finset (Fin n))}
    (h3 : ∀ e∈F,e.card=3) (hm : HasMatchingNumber F s)
    (hA : A ⊆ supports F s) (ha : A.Nonempty) : (A.biUnion id).card ≤ s+2*s*A.card := by
  classical
  obtain ⟨R,hR⟩ := ha
  let E := A.erase R
  have hsub : A.biUnion id ⊆ R ∪ E.biUnion (fun S => S \ R) := by
    intro x hx
    obtain ⟨S,hS,hxS⟩ := Finset.mem_biUnion.mp hx
    by_cases hxR : x∈R
    · exact Finset.mem_union_left _ hxR
    · have hne : S≠R := by rintro rfl; exact hxR hxS
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,Finset.mem_erase.mpr ⟨hne,hS⟩,Finset.mem_sdiff.mpr ⟨hxS,hxR⟩⟩)
  have hd (S) (hS : S∈E) : (S \ R).card ≤ 2*s := by
    have hs := hA (Finset.mem_erase.mp hS).2
    have ov := overlap h3 hm (hA hR) hs
    have eq := Finset.card_sdiff_add_card_inter S R
    rw [card_support h3 hs] at eq
    omega
  have ht : (E.biUnion (fun S => S \ R)).card ≤ E.card*(2*s) := by
    calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E, 2*s := Finset.sum_le_sum hd
      _ = _ := by simp
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc : E.card+1=A.card := by simpa [E] using Finset.card_erase_add_one hR
  rw [card_support h3 (hA hR)] at hle
  calc
    _ ≤ 3*s+E.card*(2*s) := hle.trans (Nat.add_le_add_left ht _)
    _ = _ := by rw [←hc]; ring
end ResilientSupport

namespace ResilientSupport

open OMA.S_arxiv_2503_08406

/-- Relabel a supported 3-uniform family in a finite universe of any sufficient size. -/
theorem transport_to_fin {n N s : ℕ} (F : Finset (Finset (Fin n)))
    (U : Finset (Fin n)) (hU : ∀ e ∈ F, e ⊆ U) (hcard : U.card ≤ N)
    (h3 : ∀ e ∈ F, e.card = 3) (hmatch : HasMatchingNumber F s) (hres : IsResilient F s) :
    ∃ G : Finset (Finset (Fin N)),
      G.card = F.card ∧ (∀ e ∈ G, e.card = 3) ∧ HasMatchingNumber G s ∧ IsResilient G s := by
  classical
  let i : U ↪ Fin n := Function.Embedding.subtype (· ∈ U)
  let j : U ↪ Fin N :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).toEmbedding.trans (Fin.castLEEmb hcard)
  let iEdge := (Finset.mapEmbedding i).toEmbedding
  let jEdge := (Finset.mapEmbedding j).toEmbedding
  let F₀ := F.preimage iEdge iEdge.injective.injOn
  have hF : F₀.map iEdge = F := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_preimage.mp ha
    · intro he
      have ha : iEdge (e.subtype (· ∈ U)) = e := Finset.subtype_map_of_mem (hU e he)
      exact Finset.mem_map.mpr ⟨_, Finset.mem_preimage.mpr (by rwa [ha]), ha⟩
  have hmatching (M : Finset (Finset U)) :
      IsMatching F (M.map iEdge) ↔ IsMatching (F₀.map jEdge) (M.map jEdge) := by
    rw [← hF]
    simp only [IsMatching, Finset.map_subset_map, Finset.forall_mem_map]
    change
      (M ⊆ F₀ ∧ ∀ e ∈ M, ∀ f ∈ M, e.map i ≠ f.map i → Disjoint (e.map i) (f.map i)) ↔
      (M ⊆ F₀ ∧ ∀ e ∈ M, ∀ f ∈ M, e.map j ≠ f.map j → Disjoint (e.map j) (f.map j))
    simp only [ne_eq, Finset.map_inj, Finset.disjoint_map]
  have hsizes :
      {m : ℕ | ∃ M, IsMatching F M ∧ M.card = m} =
        {m : ℕ | ∃ M, IsMatching (F₀.map jEdge) M ∧ M.card = m} := by
    ext m
    constructor
    · rintro ⟨M, hM, hm⟩
      obtain ⟨M₀, -, rfl⟩ := Finset.subset_map_iff.mp (hF.symm ▸ hM.1)
      exact ⟨M₀.map jEdge, (hmatching M₀).mp hM, by simpa using hm⟩
    · rintro ⟨M, hM, hm⟩
      obtain ⟨M₀, -, rfl⟩ := Finset.subset_map_iff.mp hM.1
      exact ⟨M₀.map iEdge, (hmatching M₀).mpr hM, by simpa using hm⟩
  refine ⟨F₀.map jEdge, by rw [← hF, Finset.card_map, Finset.card_map], ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    have h := h3 (iEdge a) (Finset.mem_preimage.mp ha)
    change (a.map i).card = 3 at h
    change (a.map j).card = 3
    simpa only [Finset.card_map] using h
  · unfold HasMatchingNumber at hmatch ⊢
    rwa [← hsizes]
  · intro deleted hdeleted
    let deleted₀ : Finset U := deleted.preimage j j.injective.injOn
    let deleted' := deleted₀.map i
    have hsub : deleted₀.map j ⊆ deleted :=
      Finset.map_subset_iff_subset_preimage.mpr (Finset.Subset.refl _)
    have hdeleted' : deleted'.card ≤ 2 := by
      simpa only [deleted', Finset.card_map] using (Finset.card_le_card hsub).trans hdeleted
    obtain ⟨M, hM, hm, hdisj⟩ := hres deleted' hdeleted'
    obtain ⟨M₀, -, rfl⟩ := Finset.subset_map_iff.mp (hF.symm ▸ hM.1)
    refine ⟨M₀.map jEdge, (hmatching M₀).mp hM, by simpa using hm, ?_⟩
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    have hd := hdisj (iEdge a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    change Disjoint (a.map j) deleted
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxDeleted
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp hd (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      (Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr hxDeleted, rfl⟩)

end ResilientSupport

open ResilientSupport OMA.S_arxiv_2503_08406

theorem OMA.solution : OMA.R_arxiv_2503_08406_R1_H2_R2.H1 := by
  intro n s F h3 hm hr
  obtain ⟨A,hA,havoid,B,hpriv,hcross⟩ := select_minimal _ (avoids_supports hr)
  have bound := card_le_choose_of_set_pairs (r := 3*s) A B
    (fun S hs => (card_support h3 (hA hs)).le) (fun S hs => (hpriv S hs).1)
    (fun S hs => (hpriv S hs).2) hcross
  obtain ⟨S,hS,_⟩ := havoid ∅ (by simp)
  have cover := fun e he => contained h3 hm hA havoid (e:=e) he
  have hu := (union_bound h3 hm hA ⟨S,hS⟩).trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*s) bound) s)
  have hf : F.biUnion id ⊆ A.biUnion id := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
    exact cover e he hxe
  exact ⟨(Finset.card_le_card hf).trans hu,transport_to_fin F _ cover hu h3 hm hr⟩
