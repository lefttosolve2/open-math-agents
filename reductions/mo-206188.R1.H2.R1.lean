import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity with fourteen non-normal maximal overgroups

Reduction of mo-206188.R1.H2. Credit: @istamenkovic.

Intersect the normal maximal overgroups of H to obtain a normal subgroup N containing H.
Order uniqueness makes G/N cyclic. Nonempty bad-generator-lift sets are cosets in N,
with distinct maximal-overgroup indices at least three.

The original hypotheses give exact index-three and index-four intersections. For an
index-five maximal overgroup, the relative index is either three or five and is unchanged
on restriction through the cyclic kernel. When an index-three maximal overgroup is present,
the relative index with an index-ten overgroup must be five: the deficient case would
produce a normal index-two intersection and contradict the normalizer criterion.

Within a residual coset, a drop from index five to three supplies enough additional overlap
to omit index nine while retaining the desired product estimate. Adaptive anchors prefer
four to eight and three to nine; the prime catalogue ranges from {5,7,11} to
{5,7,11,13,17,19}, according to those choices. Joint coset counts, 240 finite rational cases
checked by the Lean kernel, and an unbounded reciprocal tail give union bound 1999/2000.

The generic coset theorem assumes the stated intersection data. The full group theorem
derives it from order uniqueness. The thirteen- and twelve-exception results and the
nilpotent case remain available as corollaries.

The reciprocal-index criterion also handles arbitrary families with sum less than one.
H1 leaves exactly fifteen exceptions and H2 at least sixteen, both with reciprocal-index
sum at least one. The unrestricted finite-group conjecture remains open unless both
residual cases are proved.
-/

namespace OMA.R_mo_206188_R1_H2_R1

namespace CosetCover

open scoped BigOperators Classical

section
variable {G I : Type*} [Group G] [Finite G] [Fintype I]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.lean#L5887-L5895 (via LTS Wiki)
-- Credit: @zipzagster.
theorem coprime_index_intersection (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) :
    (⨅ i, K i).index = ∏ i, (K i).index := by
  classical
  apply le_antisymm (Subgroup.index_iInf_le K)
  apply Nat.le_of_dvd (show 0 < (⨅ i, K i).index from Nat.card_pos)
  rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := fun i => (K i).index)
    (fun i _ j _ hij => hc hij)]
  exact Finset.lcm_dvd fun i _ => Subgroup.index_dvd_of_le (iInf_le K i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.lean#L5898-L5909 (via LTS Wiki)
-- Credit: @zipzagster.
theorem simultaneous_coset_representative (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) (s : I → G) :
    ∃ g : G, ∀ i, (s i)⁻¹ * g ∈ K i := by
  classical
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ ⨅ i, K i) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]; exact coprime_index_intersection K hc
  have h := (Nat.bijective_iff_injective_and_card E).2 ⟨E.injective, heq⟩
  obtain ⟨z,hz⟩ := h.surjective (fun i => (QuotientGroup.mk (s i) : G ⧸ K i))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨g, fun i => QuotientGroup.eq.mp ?_⟩
  exact (congrFun hz i).symm

end

theorem simultaneous_right_coset_representative {G I : Type*} [Group G] [Finite G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (s : I → G) : ∃ g : G, ∀ i, g * (s i)⁻¹ ∈ K i := by
  obtain ⟨g, hg⟩ := simultaneous_coset_representative K hc (fun i => (s i)⁻¹)
  refine ⟨g⁻¹, fun i => ?_⟩
  simpa [mul_inv_rev] using (K i).inv_mem (hg i)

theorem card_right_coset {G : Type*} [Group G] (K : Subgroup G) (a : G) :
    Nat.card {g : G // g * a⁻¹ ∈ K} = Nat.card K := by
  apply Nat.card_congr
  exact
    { toFun := fun g => ⟨g.val * a⁻¹, g.property⟩
      invFun := fun k => ⟨k.val * a, by simp [mul_assoc]⟩
      left_inv := fun g => by apply Subtype.ext; simp
      right_inv := fun k => by apply Subtype.ext; simp }

theorem card_right_coset_intersection_mul_indices {G I : Type*} [Group G] [Finite G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (s : I → G) :
    Nat.card {g : G // ∀ i, g * (s i)⁻¹ ∈ K i} * (∏ i, (K i).index) = Nat.card G := by
  obtain ⟨r, hr⟩ := simultaneous_right_coset_representative K hc s
  have he : Nat.card {g : G // ∀ i, g * (s i)⁻¹ ∈ K i} = Nat.card (⨅ i, K i : Subgroup G) := by
    apply Nat.card_congr
    exact
      { toFun := fun g => ⟨g.val * r⁻¹, by
          rw [Subgroup.mem_iInf]
          intro i
          simpa [mul_inv_rev, mul_assoc] using (K i).mul_mem (g.property i) ((K i).inv_mem (hr i))⟩
        invFun := fun k => ⟨k.val * r, fun i => by
          have hk : k.val ∈ K i := (Subgroup.mem_iInf.mp k.property) i
          simpa [mul_assoc] using (K i).mul_mem hk (hr i)⟩
        left_inv := fun g => by apply Subtype.ext; simp
        right_inv := fun k => by apply Subtype.ext; simp }
  rw [he, ← coprime_index_intersection K hc]
  exact (⨅ i, K i).card_mul_index

theorem right_coset_card_ratio {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (a : G) :
    ((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)).card : ℚ) =
      (Nat.card G : ℚ) / K.index := by
  have h : (Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)).card * K.index = Nat.card G := by
    have h' := K.card_mul_index
    rw [← card_right_coset K a] at h'
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using h'
  apply (eq_div_iff (by exact_mod_cast K.index_ne_zero_of_finite : (K.index : ℚ) ≠ 0)).mpr
  exact_mod_cast h

theorem right_coset_inter_card_ratio {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (cop : K.index.Coprime L.index) (a b : G) :
    (((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)) ∩
      (Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L))).card : ℚ) =
        (Nat.card G : ℚ) / (K.index * L.index : ℕ) := by
  let S : Fin 2 → Subgroup G := ![K, L]
  let s : Fin 2 → G := ![a, b]
  have hc : Pairwise fun i j => (S i).index.Coprime (S j).index := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [S] at hij ⊢
    · exact cop
    · exact cop.symm
  have h := card_right_coset_intersection_mul_indices S hc s
  have h' : ((Finset.univ.filter (fun g : G => g * a⁻¹ ∈ K)) ∩
      (Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L))).card * (K.index * L.index) = Nat.card G := by
    simpa [S, s, Fin.forall_fin_two, Fin.prod_univ_two, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.filter_and] using h
  apply (eq_div_iff (by exact_mod_cast mul_ne_zero K.index_ne_zero_of_finite L.index_ne_zero_of_finite :
    ((K.index * L.index : ℕ) : ℚ) ≠ 0)).mpr
  exact_mod_cast h'

theorem card_union_biUnion_add_star_le {α ι : Type*} [DecidableEq α]
    (A : Finset α) (B : ι → Finset α) (s : Finset ι) :
    (A ∪ s.biUnion B).card + (∑ i ∈ s, (A ∩ B i).card) ≤
      A.card + ∑ i ∈ s, (B i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc := Finset.card_union_add_card_inter (A ∪ s.biUnion B) (B i)
    have hs : (A ∩ B i).card ≤ ((A ∪ s.biUnion B) ∩ B i).card := by
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_inter] at hz ⊢
      exact ⟨Finset.mem_union.mpr (Or.inl hz.1), hz.2⟩
    have h : ((A ∪ s.biUnion B) ∪ B i).card + (A ∩ B i).card +
        (∑ j ∈ s, (A ∩ B j).card) ≤ A.card + (B i).card + ∑ j ∈ s, (B j).card := by omega
    simpa [Finset.biUnion_insert, hi, Finset.union_left_comm, Finset.union_assoc,
      Finset.union_comm, add_assoc] using h

/-- Coprime subgroup indices make the coset coordinates jointly uniform. -/
theorem card_avoid_coprime_cosets {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} =
      (∏ i, ((K i).index - 1)) * Nat.card (⨅ i, K i : Subgroup G) := by
  classical
  let N : Subgroup G := ⨅ i, K i
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ N) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]
    exact coprime_index_intersection K hc
  let e₁ : (G ⧸ N) ≃ ((i : I) → G ⧸ K i) :=
    Equiv.ofBijective E ((Nat.bijective_iff_injective_and_card E).mpr ⟨E.injective, heq⟩)
  let e₀ : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  let e : G ≃ ((i : I) → G ⧸ K i) × N :=
    (Equiv.inv G).trans (e₀.trans (Equiv.prodCongr e₁ (Equiv.refl N)))
  have hp (g : G) : (∀ i, g * (a i)⁻¹ ∉ K i) ↔
      ∀ i, (e g).1 i ≠ (QuotientGroup.mk ((a i)⁻¹) : G ⧸ K i) := by
    change (∀ i, g * (a i)⁻¹ ∉ K i) ↔
      ∀ i, (QuotientGroup.mk g⁻¹ : G ⧸ K i) ≠ QuotientGroup.mk ((a i)⁻¹)
    simp only [ne_eq, QuotientGroup.eq, inv_inv]
  let split : {v : ((i : I) → G ⧸ K i) × N //
        ∀ i, v.1 i ≠ (QuotientGroup.mk ((a i)⁻¹) : G ⧸ K i)} ≃
      ((i : I) → {q : G ⧸ K i // q ≠ QuotientGroup.mk ((a i)⁻¹)}) × N :=
    { toFun := fun v => (fun i => ⟨v.val.1 i, v.property i⟩, v.val.2)
      invFun := fun v => ⟨(fun i => (v.1 i).val, v.2), fun i => (v.1 i).property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have card_one (i : I) : Nat.card {q : G ⧸ K i // q ≠ QuotientGroup.mk ((a i)⁻¹)} =
      (K i).index - 1 := by
    change Nat.card {q : G ⧸ K i // ¬ q = QuotientGroup.mk ((a i)⁻¹)} = Nat.card (G ⧸ K i) - 1
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr ((Equiv.subtypeEquiv e hp).trans split), Nat.card_prod, Nat.card_pi]
  simp only [card_one, N]

theorem avoid_coprime_cosets_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    (Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      (Nat.card G : ℚ) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
  let N : Subgroup G := ⨅ i, K i
  have sub_cast (i : I) : (((K i).index - 1 : ℕ) : ℚ) = ((K i).index : ℚ) - 1 :=
    Nat.cast_sub (Nat.pos_of_ne_zero (K i).index_ne_zero_of_finite)
  have count := congrArg (fun n : ℕ => (n : ℚ)) (card_avoid_coprime_cosets K hc a)
  simp only [Nat.cast_mul, Nat.cast_prod, sub_cast] at count
  have whole : (Nat.card N : ℚ) * (∏ i, ((K i).index : ℚ)) = (Nat.card G : ℚ) := by
    have h := N.card_mul_index
    change Nat.card N * (⨅ i, K i).index = Nat.card G at h
    rw [coprime_index_intersection K hc] at h
    exact_mod_cast h
  have product : (∏ i, (((K i).index : ℚ) - 1)) =
      (∏ i, ((K i).index : ℚ)) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : ((K i).index : ℚ) ≠ 0 := by exact_mod_cast (K i).index_ne_zero_of_finite
    field_simp
  rw [product] at count
  calc
    _ = (Nat.card N : ℚ) * ((∏ i, ((K i).index : ℚ)) * ∏ i, (1 - (1 : ℚ) / (K i).index)) := by
      simpa only [N, mul_comm] using count
    _ = _ := by rw [← mul_assoc, whole]

theorem union_coprime_cosets_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (K : I → Subgroup G) (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (a : I → G) :
    (Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} : ℚ) =
      (Nat.card G : ℚ) * (1 - ∏ i, (1 - (1 : ℚ) / (K i).index)) := by
  classical
  have part : Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} +
      Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} = Nat.card G := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : G => ∃ i, g * (a i)⁻¹ ∈ K i))
  have partq : (Nat.card {g : G // ∃ i, g * (a i)⁻¹ ∈ K i} : ℚ) +
      (Nat.card {g : G // ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) = (Nat.card G : ℚ) := by exact_mod_cast part
  have avoided := avoid_coprime_cosets_ratio K hc a
  rw [mul_sub, mul_one]
  linarith

theorem coprime_coset_union_finset_ratio {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (K : ℕ → Subgroup G) (a : ℕ → G)
    (hi : ∀ d ∈ s, (K d).index = d) (hc : (s : Set ℕ).Pairwise fun d e => d.Coprime e) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
      (Nat.card G : ℚ) * (1 - ∏ d ∈ s, (1 - (1 : ℚ) / d)) := by
  classical
  have pair : Pairwise fun i j : s => (K i.val).index.Coprime (K j.val).index := by
    intro i j hne
    rw [hi i.val i.property, hi j.val j.property]
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have h := union_coprime_cosets_ratio (fun i : s => K i.val) pair (fun i : s => a i.val)
  have hfin : (Finset.univ.filter (fun g : G => ∃ i : s, g * (a i.val)⁻¹ ∈ K i.val)) =
      s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d)) := by
    ext g
    simp
  have hcard : Nat.card {g : G // ∃ i : s, g * (a i.val)⁻¹ ∈ K i.val} =
      (s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfin]
  have hp : (∏ i : s, (1 - (1 : ℚ) / (K i.val).index)) =
      ∏ d ∈ s, (1 - (1 : ℚ) / d) := by
    calc
      _ = ∏ i : s, (1 - (1 : ℚ) / (i.val : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hi i.val i.property]
      _ = _ := Finset.prod_coe_sort s (fun d : ℕ => 1 - (1 : ℚ) / d)
  rw [hcard, hp] at h
  exact h

theorem coset_restriction_of_index_ratio {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G) (r : ℕ) (positive : 0 < r)
    (full : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ)) :
    ∃ c : L, (K.subgroupOf L).index = r ∧
      ∀ z : L, ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
  classical
  have kpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast positive
  have lpos : (0 : ℚ) < (L.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero L.index_ne_zero_of_finite
  have pos : (0 : ℚ) < (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) := by
    rw [full, Nat.cast_mul]
    exact div_pos (by exact_mod_cast (Nat.card_pos (α := G))) (mul_pos kpos lpos)
  have npos : 0 < Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} := by exact_mod_cast pos
  obtain ⟨⟨g, hgK, hgL⟩⟩ := (Nat.card_pos_iff.mp npos).1
  let c : L := ⟨g * b⁻¹, hgL⟩
  have pred (z : L) : ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
    change ((z : G) * b * a⁻¹ ∈ K) ↔ (z : G) * (g * b⁻¹)⁻¹ ∈ K
    constructor
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz (K.inv_mem hgK)
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using K.mul_mem hz hgK
  let e : {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} ≃
      {z : L // z * c⁻¹ ∈ K.subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.2⟩, (pred _).mp (by simpa [mul_assoc] using y.property.1)⟩
      invFun := fun z => ⟨z.val.val * b, by simpa using (pred z.val).mpr z.property,
        by simp [mul_assoc]⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have restricted : (Nat.card {z : L // z * c⁻¹ ∈ K.subgroupOf L} : ℚ) =
      (Nat.card L : ℚ) / (K.subgroupOf L).index := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      right_coset_card_ratio (K.subgroupOf L) c
  have cardL : (Nat.card G : ℚ) = (Nat.card L : ℚ) * (L.index : ℚ) := by
    exact_mod_cast L.card_mul_index.symm
  have eqrat : (Nat.card L : ℚ) / (K.subgroupOf L).index = (Nat.card L : ℚ) / r := by
    calc
      _ = (Nat.card G : ℚ) / ((r * L.index : ℕ) : ℚ) := by
        rw [← restricted, ← Nat.card_congr e]
        exact full
      _ = _ := by rw [cardL, Nat.cast_mul]; field_simp
  have nz : ((K.subgroupOf L).index : ℚ) ≠ 0 := by
    exact_mod_cast (K.subgroupOf L).index_ne_zero_of_finite
  have cardLne : (Nat.card L : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := L)).ne'
  have he := (div_eq_div_iff nz kpos.ne').mp eqrat
  have index_eq : (K.subgroupOf L).index = r := by
    exact_mod_cast (mul_left_cancel₀ cardLne he).symm
  exact ⟨c, index_eq, pred⟩


theorem coset_avoid_anchors_index_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (L : Subgroup G) (b : G) (K : I → Subgroup G) (a : I → G)
    (r : I → ℕ) (positive : ∀ i, 0 < r i)
    (hc : Pairwise fun i j => (r i).Coprime (r j))
    (full : ∀ i, (Nat.card {g : G // g * (a i)⁻¹ ∈ K i ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r i * L.index : ℕ) : ℚ)) :
    (Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      ((Nat.card G : ℚ) / L.index) * ∏ i, (1 - (1 : ℚ) / r i) := by
  classical
  choose c index_eq pred using fun i => coset_restriction_of_index_ratio (K i) L (a i) b (r i) (positive i) (full i)
  have pair : Pairwise fun i j => ((K i).subgroupOf L).index.Coprime ((K j).subgroupOf L).index := by
    intro i j hne
    rw [index_eq i, index_eq j]
    exact hc hne
  have ratio := avoid_coprime_cosets_ratio (fun i => (K i).subgroupOf L) pair c
  let e : {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} ≃
      {z : L // ∀ i, z * (c i)⁻¹ ∉ (K i).subgroupOf L} :=
    { toFun := fun y => ⟨⟨y.val * b⁻¹, y.property.1⟩, fun i hz => y.property.2 i
        (by simpa [mul_assoc] using (pred i _).mpr hz)⟩
      invFun := fun z => ⟨z.val.val * b, by simp [mul_assoc],
        fun i hz => z.property i ((pred i z.val).mp hz)⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp }
  have cardL : (Nat.card L : ℚ) = (Nat.card G : ℚ) / L.index := by
    apply (eq_div_iff (by exact_mod_cast L.index_ne_zero_of_finite : (L.index : ℚ) ≠ 0)).mpr
    exact_mod_cast L.card_mul_index
  rw [Nat.card_congr e, ratio, cardL]
  simp only [index_eq]




theorem coset_sdiff_anchors_index_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (K : ℕ → Subgroup G) (a : ℕ → G)
    (r : ℕ → ℕ) (positive : ∀ p ∈ C, 0 < r p)
    (hc : (C : Set ℕ).Pairwise fun p q => (r p).Coprime (r q))
    (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((r p * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / r p) := by
  classical
  let B (p : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a p)⁻¹ ∈ K p)
  let D : Finset G := Finset.univ.filter (fun g => g * b⁻¹ ∈ L)
  have pair : Pairwise fun i j : C => (r i.val).Coprime (r j.val) := by
    intro i j hne
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have ratio := coset_avoid_anchors_index_ratio L b (fun i : C => K i.val)
    (fun i : C => a i.val) (fun i : C => r i.val) (fun i : C => positive i.val i.property)
    pair (fun i : C => full i.val i.property)
  have seteq : Finset.univ.filter (fun g : G =>
      g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val) = D \ C.biUnion B := by
    ext g
    simp [D, B]
  have cardeq : Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val} =
      (D \ C.biUnion B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, seteq]
  have prod : (∏ i : C, (1 - (1 : ℚ) / r i.val)) =
      ∏ p ∈ C, (1 - (1 : ℚ) / r p) := Finset.prod_coe_sort C (fun p : ℕ => 1 - (1 : ℚ) / r p)
  rw [cardeq, prod] at ratio
  have subset : D \ A.biUnion B ⊆ D \ C.biUnion B := by
    intro g hg
    obtain ⟨hgD, hgA⟩ := Finset.mem_sdiff.mp hg
    apply Finset.mem_sdiff.mpr
    refine ⟨hgD, ?_⟩
    intro hgC
    obtain ⟨p, hp, hgB⟩ := Finset.mem_biUnion.mp hgC
    exact hgA (Finset.mem_biUnion.mpr ⟨p, hCA hp, hgB⟩)
  have cardle : ((D \ A.biUnion B).card : ℚ) ≤ ((D \ C.biUnion B).card : ℚ) := by
    exact_mod_cast Finset.card_le_card subset
  exact cardle.trans_eq ratio


set_option maxHeartbeats 1000000 in
/-- Replacing the factor at five by the stronger factor at three pays for omitting nine. -/
theorem five_swap_product_le (C : Finset ℕ) (h5 : 5 ∈ C)
    (lower : ∀ p ∈ C, 3 ≤ p) :
    (∏ p ∈ C.erase 9, (1 - (1 : ℚ) / (if p = 5 then 3 else p))) ≤
      ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  let E := C.erase 9
  let r (p : ℕ) := if p = 5 then 3 else p
  let q (p : ℕ) : ℚ := 1 - (1 : ℚ) / p
  have h5E : 5 ∈ E := by simp [E, h5]
  have nonneg : 0 ≤ ∏ p ∈ E.erase 5, q p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpC : p ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hp3 := lower p hpC
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hdiv : (1 : ℚ) / p ≤ 1 := (div_le_one (by positivity)).mpr hp1
    exact sub_nonneg.mpr hdiv
  have actual : (∏ p ∈ E, (1 - (1 : ℚ) / r p)) = (2 / 3) * ∏ p ∈ E.erase 5, q p := by
    rw [← Finset.mul_prod_erase E (fun p => 1 - (1 : ℚ) / r p) h5E]
    have coeff : (1 - (1 : ℚ) / r 5) = 2 / 3 := by norm_num [r]
    rw [coeff]
    apply congrArg (fun z : ℚ => (2 / 3) * z)
    apply Finset.prod_congr rfl
    intro p hp
    simp only [r, if_neg (Finset.mem_erase.mp hp).1, q]
  change (∏ p ∈ E, (1 - (1 : ℚ) / r p)) ≤ ∏ p ∈ C, q p
  rw [actual]
  by_cases h9 : 9 ∈ C
  · have whole : (∏ p ∈ C, q p) = (8 / 9) * (4 / 5) * ∏ p ∈ E.erase 5, q p := by
      calc
        _ = q 9 * ∏ p ∈ E, q p := by simpa only [E] using (Finset.mul_prod_erase C q h9).symm
        _ = q 9 * (q 5 * ∏ p ∈ E.erase 5, q p) := by rw [← Finset.mul_prod_erase E q h5E]
        _ = _ := by norm_num [q, mul_assoc]; ring
    rw [whole]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℚ) ≤ (8 / 9) * (4 / 5)) nonneg
  · have whole : (∏ p ∈ C, q p) = (4 / 5) * ∏ p ∈ E.erase 5, q p := by
      calc
        _ = ∏ p ∈ E, q p := by simp only [E, Finset.erase_eq_of_notMem h9]
        _ = q 5 * ∏ p ∈ E.erase 5, q p := (Finset.mul_prod_erase E q h5E).symm
        _ = _ := by norm_num [q]
    rw [whole]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℚ) ≤ 4 / 5) nonneg

set_option maxHeartbeats 1000000 in
/-- A relative index of three at anchor five still gives its desired product bound. -/
theorem coset_sdiff_five_swap_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (h5 : 5 ∈ C)
    (lower : ∀ p ∈ C, 3 ≤ p)
    (pair : (C : Set ℕ).Pairwise fun p q => p.Coprime q)
    (safe : ∀ p ∈ C, p ≠ 9 → Nat.Coprime 3 p)
    (K : ℕ → Subgroup G) (a : ℕ → G) (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, p ≠ 5 →
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / ((p * L.index : ℕ) : ℚ))
    (five : (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((3 * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  classical
  let E := C.erase 9
  let r (p : ℕ) := if p = 5 then 3 else p
  have hEC : E ⊆ C := Finset.erase_subset _ _
  have positive : ∀ p ∈ E, 0 < r p := by
    intro p hp
    have hp3 := lower p (hEC hp)
    dsimp [r]
    split_ifs <;> omega
  have cop : (E : Set ℕ).Pairwise fun p q => (r p).Coprime (r q) := by
    intro p hp q hq hpq
    have hp9 := (Finset.mem_erase.mp hp).1
    have hq9 := (Finset.mem_erase.mp hq).1
    by_cases hp5 : p = 5 <;> by_cases hq5 : q = 5
    · exact False.elim (hpq (hp5.trans hq5.symm))
    · simpa only [r, if_pos hp5, if_neg hq5] using safe q (hEC hq) hq9
    · simpa only [r, if_neg hp5, if_pos hq5] using (safe p (hEC hp) hp9).symm
    · simpa only [r, if_neg hp5, if_neg hq5] using pair (hEC hp) (hEC hq) hpq
  have counts : ∀ p ∈ E,
      (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / ((r p * L.index : ℕ) : ℚ) := by
    intro p hp
    by_cases hp5 : p = 5
    · subst p
      simpa only [r, if_pos rfl] using five
    · simpa only [r, if_neg hp5] using full p (hEC hp) hp5
  have bound := coset_sdiff_anchors_index_le A E (hEC.trans hCA) K a r positive cop L b counts
  have product : (∏ p ∈ E, (1 - (1 : ℚ) / r p)) ≤ ∏ p ∈ C, (1 - (1 : ℚ) / p) :=
    five_swap_product_le C h5 lower
  exact bound.trans (mul_le_mul_of_nonneg_left product (by positivity))


/-- The unchanged-index special case follows from the general restricted-index count. -/
theorem coset_sdiff_anchor_union_le {G : Type*} [Group G] [Fintype G]
    (A C : Finset ℕ) (hCA : C ⊆ A) (K : ℕ → Subgroup G) (a : ℕ → G)
    (hi : ∀ p ∈ C, (K p).index = p)
    (hc : (C : Set ℕ).Pairwise fun p q => p.Coprime q)
    (L : Subgroup G) (b : G)
    (full : ∀ p ∈ C, (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((p * L.index : ℕ) : ℚ)) :
    (((Finset.univ.filter (fun g : G => g * b⁻¹ ∈ L)) \
      A.biUnion (fun p => Finset.univ.filter (fun g : G => g * (a p)⁻¹ ∈ K p))).card : ℚ) ≤
      ((Nat.card G : ℚ) / L.index) * ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
  have positive : ∀ p ∈ C, 0 < p := by
    intro p hp
    rw [← hi p hp]
    exact Nat.pos_of_ne_zero (K p).index_ne_zero_of_finite
  exact coset_sdiff_anchors_index_le A C hCA K a (fun p => p) positive hc L b full



set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_0_0 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 28 else 23)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 28 else 23)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_0_3 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 38 else 33)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 38 else 33)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_0_9 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 29 else 24)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 0 = 0 then ∅ else {0}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11} : Finset ℕ) ∪ ({4} ∪ if 0 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 29 else 24)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_4_0 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 35 else 30)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 35 else 30)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_4_3 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13, 17} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13, 17} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 48 else 42)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13, 17} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13, 17} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 48 else 42)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_4_9 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 36 else 30)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 4 = 0 then ∅ else {4}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 4 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 36 else 30)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_8_0 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 30 else 24)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 0 = 0 then ∅ else {0})
    let F : Finset ℕ := ({5, 7, 11, 13} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 0 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 30 else 24)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_8_3 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13, 17, 19} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 43 else 36)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13, 17, 19} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 3 = 0 then ∅ else {3})
    let F : Finset ℕ := ({5, 7, 11, 13, 17, 19} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 3 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 43 else 36)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem five_numeric_8_9 (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11, 13, 17, 19} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 31 else 29)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  have check : ∀ Q : ({5, 7, 11, 13, 17, 19} : Finset ℕ).powerset,
      let P : Finset ℕ := Q.val
    let A : Finset ℕ := P ∪ (if 8 = 0 then ∅ else {8}) ∪ (if 9 = 0 then ∅ else {9})
    let F : Finset ℕ := ({5, 7, 11, 13, 17, 19} : Finset ℕ) ∪ ({4} ∪ if 8 = 4 then ∅ else {8}) ∪ ({3} ∪ if 9 = 3 then ∅ else {9})
    let cutoff : ℕ := (if 5 ∈ P then 31 else 29)
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
    intro Q
    fin_cases Q <;> decide +kernel
  exact check ⟨P, Finset.mem_powerset.mpr hP⟩

set_option maxHeartbeats 4000000 in
theorem fourteen_five_numeric_bound
    (p2 p3 : ℕ) (hp2 : p2 ∈ ({0, 4, 8} : Finset ℕ)) (hp3 : p3 ∈ ({0, 3, 9} : Finset ℕ))
    (primes : Finset ℕ) (hprimes : primes = if p2 = 0 then (if p3 = 0 then ({5, 7, 11} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13} : Finset ℕ) else ({5, 7, 11} : Finset ℕ)) else if p2 = 4 then (if p3 = 0 then ({5, 7, 11, 13} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13, 17} : Finset ℕ) else ({5, 7, 11, 13} : Finset ℕ)) else (if p3 = 0 then ({5, 7, 11, 13} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13, 17, 19} : Finset ℕ) else ({5, 7, 11, 13, 17, 19} : Finset ℕ)))
    (P : Finset ℕ) (hP : P ⊆ primes) :
    let A : Finset ℕ := P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
    let F : Finset ℕ := primes ∪ ({4} ∪ if p2 = 4 then ∅ else {8}) ∪ ({3} ∪ if p3 = 3 then ∅ else {9})
    let cutoff : ℕ := if p2 = 0 then (if p3 = 0 then (if 5 ∈ P then 28 else 23) else if p3 = 3 then (if 5 ∈ P then 38 else 33) else (if 5 ∈ P then 29 else 24)) else if p2 = 4 then (if p3 = 0 then (if 5 ∈ P then 35 else 30) else if p3 = 3 then (if 5 ∈ P then 48 else 42) else (if 5 ∈ P then 36 else 30)) else (if p3 = 0 then (if 5 ∈ P then 30 else 24) else if p3 = 3 then (if 5 ∈ P then 43 else 36) else (if 5 ∈ P then 31 else 29))
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (14 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ (Finset.Icc 3 47 \ F),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ (b = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime b d),
          (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0) ≤ 1999 / 2000 := by
  subst primes
  fin_cases hp2 <;> fin_cases hp3 <;> first
  | exact five_numeric_0_0 P hP
  | exact five_numeric_0_3 P hP
  | exact five_numeric_0_9 P hP
  | exact five_numeric_4_0 P hP
  | exact five_numeric_4_3 P hP
  | exact five_numeric_4_9 P hP
  | exact five_numeric_8_0 P hP
  | exact five_numeric_8_3 P hP
  | exact five_numeric_8_9 P hP

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem adaptive_five_anchors_pairwise
    (p2 p3 : ℕ) (hp2 : p2 ∈ ({0, 4, 8} : Finset ℕ)) (hp3 : p3 ∈ ({0, 3, 9} : Finset ℕ))
    (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
    (A : Set ℕ).Pairwise fun p q => p.Coprime q := by
  have check : ∀ p2 : ({0, 4, 8} : Finset ℕ), ∀ p3 : ({0, 3, 9} : Finset ℕ),
      let p2 : ℕ := p2.val
      let p3 : ℕ := p3.val
      let B : Finset ℕ := {5, 7, 11, 13, 17, 19} ∪
        (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
      (B : Set ℕ).Pairwise fun p q => p.Coprime q := by
    decide +kernel
  let A : Finset ℕ := P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
  let B : Finset ℕ := {5, 7, 11, 13, 17, 19} ∪
    (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
  have sub : A ⊆ B := Finset.union_subset_union (Finset.union_subset_union hP (by rfl)) (by rfl)
  have pair : (B : Set ℕ).Pairwise fun p q => p.Coprime q := check ⟨p2, hp2⟩ ⟨p3, hp3⟩
  exact fun _ hp _ hq hne => pair (sub hp) (sub hq) hne


set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem adaptive_five_anchors_safe
    (p2 p3 : ℕ) (hp2 : p2 ∈ ({0, 4, 8} : Finset ℕ)) (hp3 : p3 ∈ ({0, 3, 9} : Finset ℕ))
    (P : Finset ℕ) (hP : P ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ)) :
    let A : Finset ℕ := P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
    3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p := by
  have check : ∀ b2 : ({0, 4, 8} : Finset ℕ), ∀ b3 : ({0, 3, 9} : Finset ℕ),
      let p2 : ℕ := b2.val
      let p3 : ℕ := b3.val
      let B : Finset ℕ := {5, 7, 11, 13, 17, 19} ∪
        (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
      ∀ p ∈ B, p ≠ 3 → p ≠ 9 → Nat.Coprime 3 p := by
    decide +kernel
  let A : Finset ℕ := P ∪ (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
  let B : Finset ℕ := {5, 7, 11, 13, 17, 19} ∪
    (if p2 = 0 then ∅ else {p2}) ∪ (if p3 = 0 then ∅ else {p3})
  have sub : A ⊆ B := Finset.union_subset_union (Finset.union_subset_union hP (by rfl)) (by rfl)
  change 3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p
  intro h3 p hp hp9
  have hne3 : p ≠ 3 := by intro h; exact h3 (h ▸ hp)
  exact check ⟨p2, hp2⟩ ⟨p3, hp3⟩ p (sub hp) hne3 hp9

set_option maxHeartbeats 1000000 in
/-- A finite correction set and a reciprocal tail bound control a sum of costs. -/
theorem sum_cost_le_finite_corrections (R D : Finset ℕ) (f : ℕ → ℚ)
    (cutoff : ℕ) (positive : 0 < cutoff)
    (hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d)
    (tail : ∀ d ∈ R, d ∉ D → cutoff ≤ d) :
    (∑ d ∈ R, f d) ≤ (R.card : ℚ) / cutoff + ∑ d ∈ D, max (f d - 1 / cutoff) 0 := by
  have term (d : ℕ) (hd : d ∈ R) :
      f d ≤ 1 / cutoff + (if d ∈ D then max (f d - 1 / cutoff) 0 else 0) := by
    by_cases hD : d ∈ D
    · rw [if_pos hD]
      exact (sub_le_iff_le_add').mp (le_max_left (f d - 1 / cutoff) 0)
    · rw [if_neg hD, add_zero]
      exact (hf d hd).trans (one_div_le_one_div_of_le (by exact_mod_cast positive)
        (by exact_mod_cast tail d hd hD))
  have extra : (∑ d ∈ R, if d ∈ D then max (f d - 1 / cutoff) 0 else 0) ≤
      ∑ d ∈ D, max (f d - 1 / cutoff) 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ _
      exact le_max_right _ _
  calc
    _ ≤ ∑ d ∈ R, (1 / cutoff + (if d ∈ D then max (f d - 1 / cutoff) 0 else 0)) :=
      Finset.sum_le_sum term
    _ = (R.card : ℚ) / cutoff + (∑ d ∈ R, if d ∈ D then max (f d - 1 / cutoff) 0 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := add_le_add (le_refl ((R.card : ℚ) / cutoff)) extra


set_option maxHeartbeats 2000000 in
theorem coset_union_five_anchor_bound {G : Type*} [Group G] [Fintype G]
    (s A : Finset ℕ) (hAs : A ⊆ s) (lower_s : ∀ d ∈ s, 3 ≤ d)
    (pairA : (A : Set ℕ).Pairwise fun p q => p.Coprime q)
    (safe : 3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (Nat.card G : ℚ) * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) +
        ∑ d ∈ s \ A, (∏ p ∈ A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ p.Coprime d),
          (1 - (1 : ℚ) / p)) / d) := by
  classical
  let R := s \ A
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  let C (d : ℕ) := A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ Nat.Coprime p d)
  let f (d : ℕ) : ℚ := (∏ p ∈ C d, (1 - (1 : ℚ) / p)) / d
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hU : (U.card : ℚ) = Q * (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) := by
    simpa only [U, B, Q] using coprime_coset_union_finset_ratio A K a
      (fun d hd => hi d (hAs hd)) pairA
  have hAll : U ∪ R.biUnion B = s.biUnion B := by
    ext g
    simp only [U, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨d, hd, hg⟩ | ⟨d, hd, hg⟩)
      · exact ⟨d, hAs hd, hg⟩
      · exact ⟨d, hRs hd, hg⟩
    · rintro ⟨d, hd, hg⟩
      by_cases hA : d ∈ A
      · exact Or.inl ⟨d, hA, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, hA⟩, hg⟩
  have residual (d : ℕ) (hd : d ∈ R) : ((B d \ U).card : ℚ) ≤ Q * f d := by
    have hCA : C d ⊆ A := Finset.filter_subset _ _
    have pairC : (C d : Set ℕ).Pairwise fun p q => p.Coprime q :=
      fun _ hp _ hq hne => pairA (hCA hp) (hCA hq) hne
    have lowerC : ∀ p ∈ C d, 3 ≤ p := fun p hp => lower_s p (hAs (hCA hp))
    have standard (p : ℕ) (hp : p ∈ C d) (good : p = 3 ∨ p = 4 ∨ p.Coprime d) :
        (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
      have hps := hAs (hCA hp)
      rcases good with rfl | rfl | cop
      · have hd3 : d ≠ 3 := by
          intro he
          subst d
          exact (Finset.mem_sdiff.mp hd).2 (hCA hp)
        have h := uniform_three hps d (hRs hd) hd3
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi d (hRs hd)] using h
      · have hd4 : d ≠ 4 := by
          intro he
          subst d
          exact (Finset.mem_sdiff.mp hd).2 (hCA hp)
        have h := uniform_four hps d (hRs hd) hd4
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi d (hRs hd)] using h
      · have cop' : (K p).index.Coprime (K d).index := by
          rw [hi p hps, hi d (hRs hd)]
          exact cop
        have h := right_coset_inter_card_ratio (K p) (K d) cop' (a p) (a d)
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi p hps] using h
    have others (p : ℕ) (hp : p ∈ C d) (hp5 : p ≠ 5) :
        (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
      apply standard p hp
      rcases (Finset.mem_filter.mp hp).2 with h3 | h4 | h5 | cop
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)
      · exact False.elim (hp5 h5.1)
      · exact Or.inr (Or.inr cop)
    by_cases use_five : 5 ∈ C d ∧ (3 ∉ A ∨ d = 10)
    · have hd5 : d ≠ 5 := by
        intro he
        subst d
        exact (Finset.mem_sdiff.mp hd).2 (hCA use_five.1)
      obtain ⟨r, options, at_ten, ratio⟩ := uniform_five (hAs (hCA use_five.1)) d (hRs hd) hd5
      have ratio' : (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((r * (K d).index : ℕ) : ℚ) := by
        simpa only [hi d (hRs hd)] using ratio
      rcases options with rfl | rfl
      · have no_three : 3 ∉ A := by
          intro h3A
          rcases use_five.2 with h3 | hd10
          · exact h3 h3A
          · have bad := at_ten ⟨hAs h3A, hd10⟩
            omega
        have bound := coset_sdiff_five_swap_le A (C d) hCA use_five.1 lowerC pairC
          (fun p hp hp9 => safe no_three p (hCA hp) hp9) K a (K d) (a d) others ratio'
        simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
      · have full (p : ℕ) (hp : p ∈ C d) :
            (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
              (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
          by_cases hp5 : p = 5
          · subst p
            exact ratio'
          · exact others p hp hp5
        have bound := coset_sdiff_anchor_union_le A (C d) hCA K a
          (fun p hp => hi p (hAs (hCA hp))) pairC (K d) (a d) full
        simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
    · have full (p : ℕ) (hp : p ∈ C d) :
          (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
            (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
        apply standard p hp
        rcases (Finset.mem_filter.mp hp).2 with h3 | h4 | h5 | cop
        · exact Or.inl h3
        · exact Or.inr (Or.inl h4)
        · rcases h5 with ⟨rfl, extra⟩
          exact False.elim (use_five ⟨hp, extra⟩)
        · exact Or.inr (Or.inr cop)
      have bound := coset_sdiff_anchor_union_le A (C d) hCA K a
        (fun p hp => hi p (hAs (hCA hp))) pairC (K d) (a d) full
      simpa [B, U, Q, f, hi d (hRs hd), div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
  have star : ((s.biUnion B).card : ℚ) + (∑ d ∈ R, ((U ∩ B d).card : ℚ)) ≤
      (U.card : ℚ) + ∑ d ∈ R, ((B d).card : ℚ) := by
    have h := card_union_biUnion_add_star_le U B R
    rw [hAll] at h
    exact_mod_cast h
  have partition : (∑ d ∈ R, ((B d).card : ℚ)) =
      (∑ d ∈ R, ((B d \ U).card : ℚ)) + ∑ d ∈ R, ((U ∩ B d).card : ℚ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    exact_mod_cast (by simpa only [Finset.inter_comm] using (Finset.card_sdiff_add_card_inter (B d) U).symm)
  rw [partition] at star
  have residual_sum : (∑ d ∈ R, ((B d \ U).card : ℚ)) ≤ Q * ∑ d ∈ R, f d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum residual
  change ((s.biUnion B).card : ℚ) ≤
    Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + ∑ d ∈ R, f d)
  rw [mul_add, ← hU]
  linarith


set_option maxHeartbeats 2000000 in
theorem fourteen_coset_union_bound_of_five_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 14)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (1999 / 2000) * (Nat.card G : ℚ) := by
  classical
  let p2 : ℕ := if 4 ∈ s then 4 else if 8 ∈ s then 8 else 0
  let p3 : ℕ := if 3 ∈ s then 3 else if 9 ∈ s then 9 else 0
  let primes : Finset ℕ := if p2 = 0 then (if p3 = 0 then ({5, 7, 11} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13} : Finset ℕ) else ({5, 7, 11} : Finset ℕ)) else if p2 = 4 then (if p3 = 0 then ({5, 7, 11, 13} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13, 17} : Finset ℕ) else ({5, 7, 11, 13} : Finset ℕ)) else (if p3 = 0 then ({5, 7, 11, 13} : Finset ℕ) else if p3 = 3 then ({5, 7, 11, 13, 17, 19} : Finset ℕ) else ({5, 7, 11, 13, 17, 19} : Finset ℕ))
  let P := s ∩ primes
  let E2 : Finset ℕ := if p2 = 0 then ∅ else {p2}
  let E3 : Finset ℕ := if p3 = 0 then ∅ else {p3}
  let A := P ∪ E2 ∪ E3
  let F2 : Finset ℕ := {4} ∪ if p2 = 4 then ∅ else {8}
  let F3 : Finset ℕ := {3} ∪ if p3 = 3 then ∅ else {9}
  let F := primes ∪ F2 ∪ F3
  let R := s \ A
  let D := Finset.Icc 3 47 \ F
  let Q : ℚ := Nat.card G
  let f (d : ℕ) : ℚ := (∏ p ∈ A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ p.Coprime d),
    (1 - (1 : ℚ) / p)) / d
  let cutoff : ℕ := if p2 = 0 then (if p3 = 0 then (if 5 ∈ P then 28 else 23) else if p3 = 3 then (if 5 ∈ P then 38 else 33) else (if 5 ∈ P then 29 else 24)) else if p2 = 4 then (if p3 = 0 then (if 5 ∈ P then 35 else 30) else if p3 = 3 then (if 5 ∈ P then 48 else 42) else (if 5 ∈ P then 36 else 30)) else (if p3 = 0 then (if 5 ∈ P then 30 else 24) else if p3 = 3 then (if 5 ∈ P then 43 else 36) else (if 5 ∈ P then 31 else 29))
  have hp2 : p2 ∈ ({0, 4, 8} : Finset ℕ) := by dsimp [p2]; split_ifs <;> decide
  have hp3 : p3 ∈ ({0, 3, 9} : Finset ℕ) := by dsimp [p3]; split_ifs <;> decide
  have hP : P ⊆ primes := Finset.inter_subset_right
  have primes_sub : primes ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    dsimp [primes]
    split_ifs <;> decide
  have hPbig : P ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ) := hP.trans primes_sub
  have hE2 : E2 ⊆ s := by
    by_cases h4 : 4 ∈ s <;> by_cases h8 : 8 ∈ s <;> simp [E2, p2, h4, h8]
  have hE3 : E3 ⊆ s := by
    by_cases h3 : 3 ∈ s <;> by_cases h9 : 9 ∈ s <;> simp [E3, p3, h3, h9]
  have hAs : A ⊆ s := Finset.union_subset (Finset.union_subset Finset.inter_subset_left hE2) hE3
  have pairA : (A : Set ℕ).Pairwise fun p q => p.Coprime q :=
    adaptive_five_anchors_pairwise p2 p3 hp2 hp3 P hPbig
  have safeA : 3 ∉ A → ∀ p ∈ A, p ≠ 9 → Nat.Coprime 3 p :=
    adaptive_five_anchors_safe p2 p3 hp2 hp3 P hPbig
  have cover2 : ∀ d ∈ F2, d ∈ s → d ∈ E2 := by
    by_cases h4 : 4 ∈ s <;> by_cases h8 : 8 ∈ s <;> simp [F2, E2, p2, h4, h8]
  have cover3 : ∀ d ∈ F3, d ∈ s → d ∈ E3 := by
    by_cases h3 : 3 ∈ s <;> by_cases h9 : 9 ∈ s <;> simp [F3, E3, p3, h3, h9]
  have cover : ∀ d ∈ F, d ∈ s → d ∈ A := by
    intro d hd hs
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_union.mp hd with hp | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs, hp⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (cover2 d h2 hs))
    · exact Finset.mem_union_right _ (cover3 d hd hs)
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRout : ∀ d ∈ R, d ∉ F := by
    intro d hd hF
    exact (Finset.mem_sdiff.mp hd).2 (cover d hF (hRs hd))
  have hcard : (R.card : ℚ) ≤ 14 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s A
    rw [Finset.inter_eq_right.mpr hAs] at hpart
    have hn : A.card + R.card ≤ 14 := by rw [hpart]; exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 14 := by exact_mod_cast hn
    linarith
  have bound := coset_union_five_anchor_bound s A hAs hl pairA safeA K a hi uniform_three uniform_four uniform_five
  change ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
    Q * ((1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + ∑ d ∈ R, f d) at bound
  have hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d := by
    intro d hd
    have product : (∏ p ∈ A.filter (fun p => p = 3 ∨ p = 4 ∨ (p = 5 ∧ (3 ∉ A ∨ d = 10)) ∨ p.Coprime d), (1 - (1 : ℚ) / p)) ≤ 1 := by
      apply Finset.prod_le_one
      · intro p hp
        have hp3 := hl p (hAs (Finset.mem_filter.mp hp).1)
        have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
        have hdiv : (1 : ℚ) / p ≤ 1 := (div_le_one (by positivity)).mpr hp1
        linarith
      · intro p _
        have : (0 : ℚ) ≤ (1 : ℚ) / p := by positivity
        linarith
    exact div_le_div_of_nonneg_right product (Nat.cast_nonneg d)
  have positive : 0 < cutoff := by dsimp [cutoff]; split_ifs <;> decide
  have upper : cutoff ≤ 48 := by dsimp [cutoff]; split_ifs <;> decide
  have tail : ∀ d ∈ R, d ∉ D → cutoff ≤ d := by
    intro d hd hD
    have hd3 := hl d (hRs hd)
    have hd48 : 48 ≤ d := by
      by_contra hn
      apply hD
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hd3, by omega⟩, hRout d hd⟩
    exact upper.trans hd48
  have remaining := sum_cost_le_finite_corrections R D f cutoff positive hf tail
  have numeric := fourteen_five_numeric_bound p2 p3 hp2 hp3 primes rfl P hP
  change (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + (14 - (A.card : ℚ)) / cutoff +
    (∑ d ∈ D, max (f d - 1 / cutoff) 0) ≤ 1999 / 2000 at numeric
  have hdiv : (R.card : ℚ) / cutoff ≤ (14 - (A.card : ℚ)) / cutoff :=
    div_le_div_of_nonneg_right hcard (Nat.cast_nonneg cutoff)
  have total : (1 - ∏ p ∈ A, (1 - (1 : ℚ) / p)) + ∑ d ∈ R, f d ≤ 1999 / 2000 := by
    linarith
  exact bound.trans (by simpa only [Q, mul_comm] using
    mul_le_mul_of_nonneg_left total (show 0 ≤ Q from Nat.cast_nonneg _))


theorem fourteen_cosets_do_not_cover_of_five_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 14)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ))
    (uniform_five : 5 ∈ s → ∀ d ∈ s, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ s ∧ d = 10) → r = 5) ∧
      (Nat.card {g : G // g * (a 5)⁻¹ ∈ K 5 ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
        (Nat.card G : ℚ) / ((r * d : ℕ) : ℚ)) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := fourteen_coset_union_bound_of_five_overlap s hl hc K a hi uniform_three uniform_four uniform_five
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (1999 / 2000) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩




end CosetCover

open scoped BigOperators Classical


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Arxiv.2604.08040.solvable_of_cyc_lt_two_pow_succ.lean#L749-L824 (via LTS Wiki)
-- Credit: @kintonc (the counting lemma below).
lemma powCount_eq_sum_cycCount {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hd : 0 < d) :
    Fintype.card {x : G // x ^ d = 1} =
      ∑ k ∈ d.divisors, Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} * k.totient := by
  classical
  let A := Finset.univ.filter (fun x : G => x ^ d = 1)
  have hA : Fintype.card {x : G // x ^ d = 1} = A.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => by simp [A])
  rw [hA, Finset.card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
    (t := A.image Subgroup.zpowers) (fun x hx => Finset.mem_image_of_mem _ hx)]
  have himg : A.image Subgroup.zpowers =
      Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d) := by
    ext H
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hx
    · rintro ⟨hcyc, hdvd⟩
      obtain ⟨⟨x, hxH⟩, hxgen⟩ := IsCyclic.exists_generator (α := H)
      have hH_eq : Subgroup.zpowers x = H := by
        apply le_antisymm (Subgroup.zpowers_le_of_mem hxH)
        intro y hy
        obtain ⟨k, hk⟩ := hxgen ⟨y, hy⟩
        rw [Subgroup.mem_zpowers_iff]
        exact ⟨k, congrArg Subtype.val hk⟩
      refine ⟨x, ?_, hH_eq⟩
      rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.card_zpowers, hH_eq]
      exact hdvd
  rw [himg]
  have hfib : ∀ H ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d),
      (A.filter (fun x => Subgroup.zpowers x = H)).card = (Nat.card H).totient := by
    intro H hH
    obtain ⟨hcyc, hdvd⟩ := (Finset.mem_filter.mp hH).2
    have hset : (A.filter (fun x => Subgroup.zpowers x = H)).card =
        (Finset.univ.filter (fun x : H => orderOf x = Fintype.card H)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨⟨x, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            rw [← hzx]
            exact Subgroup.mem_zpowers x⟩, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            have hxH : x ∈ H := hzx ▸ Subgroup.mem_zpowers x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.card_eq_fintype_card]
            have hord : orderOf (⟨x, hxH⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hxH⟩).symm
            rw [hord, ← hzx, Nat.card_zpowers]⟩
          invFun := fun ⟨⟨x, hxH⟩, hxord⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
            have hxord' : orderOf x = Fintype.card H := by simpa [Subgroup.orderOf_coe] using hxord
            have hxord'' : orderOf x = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact hxord'
            refine ⟨orderOf_dvd_iff_pow_eq_one.mp (hxord'' ▸ hdvd), ?_⟩
            exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hxH)
              (by rw [Nat.card_zpowers, hxord''])⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : Subgroup G => Nat.card H)
    (t := d.divisors) (fun H hH => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hH).2.2, hd.ne'⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_const : ∀ H ∈ (Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d)).filter
      (fun H : Subgroup G => Nat.card H = k), (Nat.card H).totient = k.totient := by
    intro H hH
    rw [(Finset.mem_filter.mp hH).2]
  rw [Finset.sum_congr rfl hk_const, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv (Equiv.refl _) fun H => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (Nat.mem_divisors.mp hk).1⟩, rfl⟩

theorem cyclic_of_unique_card {G : Type*} [Group G] [Finite G]
    (unique : ∀ K L : Subgroup G, Nat.card K = Nat.card L → K = L) : IsCyclic G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  apply isCyclic_of_card_pow_eq_one_le
  intro d hd
  have count_le : Fintype.card {x : G // x ^ d = 1} ≤ d := by
    rw [powCount_eq_sum_cycCount (G := G) hd]
    calc
      _ ≤ ∑ k ∈ d.divisors, 1 * k.totient := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        have : Subsingleton {K : Subgroup G // IsCyclic K ∧ Nat.card K = k} :=
          ⟨fun A B => Subtype.ext (unique A.val B.val (A.property.2.trans B.property.2.symm))⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      _ = d := by simpa using Nat.sum_totient d
  simpa only [Fintype.card_subtype] using count_le

theorem unique_card_quotient {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∀ K L : Subgroup (G ⧸ N), Nat.card K = Nat.card L → K = L := by
  intro K L hcard
  let q := QuotientGroup.mk' N
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hi : K.index = L.index := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, hcard, L.card_mul_index]
  have hc : Nat.card (K.comap q) = Nat.card (L.comap q) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    rw [← K.index_comap_of_surjective surj, (K.comap q).card_mul_index,
      K.index_comap_of_surjective surj, hi, ← L.index_comap_of_surjective surj,
      (L.comap q).card_mul_index]
  have heq := unique (K.comap q) (L.comap q)
    (hHN.trans (by simpa [q] using K.ker_le_comap q))
    (hHN.trans (by simpa [q] using L.ker_le_comap q)) hc
  exact Subgroup.comap_injective surj heq

theorem relative_cyclic_of_normal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal]
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  have : IsCyclic (G ⧸ H) := cyclic_of_unique_card (unique_card_quotient H H le_rfl unique)
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ H))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
  refine ⟨g, ?_⟩
  have hmap : (H ⊔ Subgroup.zpowers g).map (QuotientGroup.mk' H) = ⊤ := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, hx, sup_top_eq]
  have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' H)) hmap
  have hk : (QuotientGroup.mk' H).ker ≤ H ⊔ Subgroup.zpowers g := by
    simpa only [QuotientGroup.ker_mk'] using (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g)
  simpa only [Subgroup.comap_map_eq_self hk, Subgroup.comap_top] using hcomap

theorem relIndex_eq_index_of_normal_sup {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (hsup : M ⊔ N = ⊤) : M.relIndex N = M.index := by
  have hn : N.relIndex M = N.index := by
    rw [← Subgroup.relIndex_sup_right M N, hsup, Subgroup.relIndex_top_right]
  have h₁ := Subgroup.relIndex_mul_index (H := M ⊓ N) (K := N) inf_le_right
  have h₂ := Subgroup.relIndex_mul_index (H := N ⊓ M) (K := M) inf_le_right
  rw [Subgroup.inf_relIndex_right] at h₁ h₂
  rw [hn] at h₂
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
  calc
    M.relIndex N * N.index = (M ⊓ N).index := h₁
    _ = (N ⊓ M).index := by rw [inf_comm]
    _ = N.index * M.index := h₂.symm
    _ = M.index * N.index := Nat.mul_comm _ _

/-- A maximal subgroup excludes at most the reciprocal of its index among generator lifts. -/
theorem card_bad_lifts_mul_index_le {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (x : G) (hM : IsCoatom M)
    (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    Nat.card {z : N // (z : G) * x ∈ M} * M.index ≤ Nat.card N := by
  classical
  by_cases he : Nonempty {z : N // (z : G) * x ∈ M}
  · let z₀ := Classical.choice he
    have hn : ¬ N ≤ M := by
      intro hNM
      have hxM : x ∈ M := by
        simpa [mul_assoc] using M.mul_mem (M.inv_mem (hNM z₀.val.property)) z₀.property
      apply hM.ne_top
      apply top_unique
      rw [← hx]
      exact sup_le hNM (Subgroup.zpowers_le.mpr hxM)
    have hsup : M ⊔ N = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm)))
    have hcard : Nat.card {z : N // (z : G) * x ∈ M} = Nat.card (M.subgroupOf N) := by
      apply Nat.card_congr
      exact
        { toFun := fun z => ⟨z.val * z₀.val⁻¹, by
            change (z.val : G) * (z₀.val : G)⁻¹ ∈ M
            simpa [mul_inv_rev, mul_assoc] using M.mul_mem z.property (M.inv_mem z₀.property)⟩
          invFun := fun w => ⟨w.val * z₀.val, by
            change (w.val : G) * (z₀.val : G) * x ∈ M
            simpa [mul_assoc] using M.mul_mem w.property z₀.property⟩
          left_inv := fun z => by apply Subtype.ext; simp
          right_inv := fun w => by apply Subtype.ext; simp }
    rw [hcard, ← relIndex_eq_index_of_normal_sup N M hsup]
    exact le_of_eq (M.subgroupOf N).card_mul_index
  · have : IsEmpty {z : N // (z : G) * x ∈ M} := not_nonempty_iff.mp he
    simp

theorem three_le_index_of_nonnormal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hn : ¬ M.Normal) : 3 ≤ M.index := by
  have h₀ := M.index_ne_zero_of_finite
  have h₁ : M.index ≠ 1 := by
    intro h
    have htop := Subgroup.index_eq_one.mp h
    subst M
    exact hn inferInstance
  have h₂ : M.index ≠ 2 := fun h => hn (M.normal_of_index_eq_two h)
  omega

theorem index_injective_over {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    {K L : Subgroup G} (hK : H ≤ K) (hL : H ≤ L) (hi : K.index = L.index) : K = L := by
  apply unique K L hK hL
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
  rw [K.card_mul_index, hi, L.card_mul_index]

theorem exists_generator_avoiding_of_reciprocal_lt {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, N ⊔ Subgroup.zpowers g = ⊤ ∧ ∀ M ∈ S, g ∉ M := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let B (M : Subgroup G) : Finset N := Finset.univ.filter (fun z => (z : G) * x ∈ M)
  have bound (M : Subgroup G) (hM : M ∈ S) :
      ((B M).card : ℚ) ≤ (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := by
    have h : (B M).card * M.index ≤ Nat.card N := by
      simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        card_bad_lifts_mul_index_le N M x (hS M hM) hx
    have hq : ((B M).card : ℚ) * (M.index : ℚ) ≤ (Nat.card N : ℚ) := by exact_mod_cast h
    have pos : (0 : ℚ) < M.index := by exact_mod_cast Nat.pos_of_ne_zero M.index_ne_zero_of_finite
    simpa [div_eq_mul_inv] using (le_div_iff₀ pos).mpr hq
  have hn : (0 : ℚ) < Nat.card N := by exact_mod_cast (Nat.card_pos (α := N))
  have hcard : ((S.biUnion B).card : ℚ) < (Nat.card N : ℚ) := by
    calc
      _ ≤ ∑ M ∈ S, ((B M).card : ℚ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := B))
      _ ≤ ∑ M ∈ S, (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := Finset.sum_le_sum bound
      _ = (Nat.card N : ℚ) * ∑ M ∈ S, (1 : ℚ) / M.index := by rw [Finset.mul_sum]
      _ < (Nat.card N : ℚ) * 1 := mul_lt_mul_of_pos_left small hn
      _ = (Nat.card N : ℚ) := mul_one _
  have hlt : (S.biUnion B).card < (Finset.univ : Finset N).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨(z : G) * x, ?_, ?_⟩
  · have hxmem : x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) := by
      have h₁ : (z : G)⁻¹ ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_left (N.inv_mem z.property)
      have h₂ : (z : G) * x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      simpa [mul_assoc] using (N ⊔ Subgroup.zpowers ((z : G) * x)).mul_mem h₁ h₂
    apply top_unique
    rw [← hx]
    exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
  · intro M hM hmem
    apply hz
    exact Finset.mem_biUnion.mpr ⟨M, hM, by simpa [B] using hmem⟩

theorem relative_cyclic_of_small_exceptional_sum {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (S : Finset (Subgroup G))
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hS : ∀ M ∈ S, IsCoatom M)
    (normal : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K ∉ S → K.Normal)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K =>
    normal K.val K.property.1 K.property.2.1 K.property.2.2
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨g, hg, avoid⟩ := exists_generator_avoiding_of_reciprocal_lt N S hS x hx small
  refine ⟨g, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · have hHK : H ≤ K := le_sup_left.trans hle
    have hgK : g ∈ K := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hKS : K ∉ S := fun hmem => avoid K hmem hgK
    have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKS⟩
    have htop : ⊤ ≤ K := by
      rw [← hg]
      exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
    exact False.elim (hK.ne_top (top_unique htop))

theorem bad_lifts_coset_data {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (x : G) (hM : IsCoatom M)
    (hx : N ⊔ Subgroup.zpowers x = ⊤) (s : N) (hs : (s : G) * x ∈ M) :
    (M.subgroupOf N).index = M.index ∧
      ∀ z : N, ((z : G) * x ∈ M ↔ z * s⁻¹ ∈ M.subgroupOf N) := by
  have hn : ¬ N ≤ M := by
    intro hNM
    have hxM : x ∈ M := by
      simpa [mul_assoc] using M.mul_mem (M.inv_mem (hNM s.property)) hs
    apply hM.ne_top
    apply top_unique
    rw [← hx]
    exact sup_le hNM (Subgroup.zpowers_le.mpr hxM)
  have hsup : M ⊔ N = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm)))
  refine ⟨relIndex_eq_index_of_normal_sup N M hsup, ?_⟩
  intro z
  change ((z : G) * x ∈ M ↔ (z : G) * (s : G)⁻¹ ∈ M)
  constructor
  · intro hz
    simpa [mul_inv_rev, mul_assoc] using M.mul_mem hz (M.inv_mem hs)
  · intro hz
    simpa [mul_assoc] using M.mul_mem hz hs

theorem normal_of_normal_intersection {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (not_le : ¬ L ≤ M)
    (normal : (M.subgroupOf L).Normal) : M.Normal := by
  have hLN : L ≤ Subgroup.normalizer (M : Set G) := by
    intro l hl
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    let f : G →* G := (MulAut.conj l).toMonoidHom
    have hmap : H ≤ M.map f := by
      intro h hh
      have hk : (⟨h, hHL hh⟩ : L) ∈ M.subgroupOf L := hHM hh
      have hpre := normal.conj_mem' (⟨h, hHL hh⟩ : L) hk (⟨l, hl⟩ : L)
      change l⁻¹ * h * l ∈ M at hpre
      exact Subgroup.mem_map.mpr ⟨l⁻¹ * h * l, hpre, by simp [f, MulAut.conj_apply, mul_assoc]⟩
    apply unique (M.map f) M hmap hHM
    exact Subgroup.card_map_of_injective (show Function.Injective f from (MulAut.conj l).injective)
  have hsup : M ⊔ L = ⊤ :=
    maximal.2 _ (lt_of_le_of_ne le_sup_left (fun h => not_le (sup_eq_left.mp h.symm)))
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hsup]
  exact sup_le Subgroup.le_normalizer hLN

theorem relIndex_three_of_unique {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_three : M.index = 3) (not_le : ¬ L ≤ M) : M.relIndex L = 3 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have upper : M.relIndex L ≤ 3 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_three] using h
  omega

/-- An index-three maximal overgroup has full relative index in every other maximal overgroup. -/
theorem index_inf_three_mul {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (nonnormal : ¬ M.Normal) (index_three : M.index = 3) (hne : M ≠ L) :
    (M ⊓ L).index = 3 * L.index := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_three_of_unique H M L unique hHM hHL hM nonnormal index_three not_le
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right, hr] at hi
  exact hi.symm

theorem normal_of_contains_cyclic_kernel {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (L : Subgroup G) (hNL : N ≤ L) : L.Normal := by
  let q := QuotientGroup.mk' N
  have hnormal : ((L.map q).comap q).Normal := inferInstance
  have heq : (L.map q).comap q = L :=
    Subgroup.comap_map_eq_self (by simpa only [q, QuotientGroup.ker_mk'] using hNL)
  exact heq ▸ hnormal

theorem maximal_sup_normal_of_cyclic {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (maximal : IsCoatom M) (nonnormal : ¬ M.Normal) : M ⊔ N = ⊤ := by
  have not_le : ¬ N ≤ M := fun h => nonnormal (normal_of_contains_cyclic_kernel N M h)
  exact maximal.2 _ (lt_of_le_of_ne le_sup_left (fun h => not_le (sup_eq_left.mp h.symm)))

theorem intersection_sup_normal_index_three {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_three : M.index = 3) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  let K := M ⊓ L
  let E := K ⊔ N
  have hMN : M ⊔ N = ⊤ := maximal_sup_normal_of_cyclic N M hM hMn
  have hLN : L ⊔ N = ⊤ := maximal_sup_normal_of_cyclic N L hL hLn
  have not_le : ¬ L ≤ M := fun h => hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr : K.relIndex L = 3 := by
    simpa only [K, Subgroup.inf_relIndex_right] using
      relIndex_three_of_unique H M L unique hHM hHL hM hMn index_three not_le
  have : E.Normal := normal_of_contains_cyclic_kernel N E le_sup_right
  have hLE : L ⊔ E = ⊤ := by
    apply top_unique
    rw [← hLN]
    exact sup_le le_sup_left ((show N ≤ E from le_sup_right).trans le_sup_right)
  have hrel : E.relIndex L = E.index := by
    rw [← Subgroup.relIndex_sup_right L E, hLE, Subgroup.relIndex_top_right]
  have hdvd : E.index ∣ 3 := by
    rw [← hrel, ← hr]
    exact Subgroup.relIndex_dvd_of_le_left (L := L) (show K ≤ E from le_sup_left)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact Subgroup.index_eq_one.mp h1
  · have hHE : H ≤ E := (le_inf hHM hHL).trans le_sup_left
    have hEM : E = M := index_injective_over H unique hHE hHM (h3.trans index_three.symm)
    have hNM : N ≤ M := by rw [← hEM]; exact le_sup_right
    have htop : ⊤ ≤ M := by rw [← hMN]; exact sup_le le_rfl hNM
    exact False.elim (hM.ne_top (top_unique htop))

theorem bad_lifts_ratio_of_sup {G : Type*} [Group G] [Finite G]
    (N E : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ E} : ℚ) = (Nat.card N : ℚ) / E.index := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hx : x ∈ N ⊔ E := by rw [sup_comm, hsup]; exact Subgroup.mem_top x
  obtain ⟨n, hn, k, hk, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  let s : N := ⟨n⁻¹, N.inv_mem hn⟩
  have hs : (s : G) * x ∈ E := by
    change n⁻¹ * x ∈ E
    rw [← he]
    simpa [mul_assoc] using hk
  have hpred (z : N) : ((z : G) * x ∈ E) ↔ z * s⁻¹ ∈ E.subgroupOf N := by
    change ((z : G) * x ∈ E) ↔ (z : G) * (s : G)⁻¹ ∈ E
    constructor
    · intro hz
      simpa [mul_inv_rev, mul_assoc] using E.mul_mem hz (E.inv_mem hs)
    · intro hz
      simpa [mul_assoc] using E.mul_mem hz hs
  have hcard : Nat.card {z : N // (z : G) * x ∈ E} =
      Nat.card {z : N // z * s⁻¹ ∈ E.subgroupOf N} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl N) hpred)
  have hidx : (E.subgroupOf N).index = E.index := relIndex_eq_index_of_normal_sup N E hsup
  have base : (Nat.card {z : N // z * s⁻¹ ∈ E.subgroupOf N} : ℚ) =
      (Nat.card N : ℚ) / E.index := by
    have h := CosetCover.right_coset_card_ratio (E.subgroupOf N) s
    rw [hidx] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  exact (congrArg (fun n : ℕ => (n : ℚ)) hcard).trans base

theorem bad_lifts_intersection_three_ratio {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_three : M.index = 3) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((3 * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_three H N M L unique hHM hHL hM hL hMn hLn index_three hne
  have hi := index_inf_three_mul H M L unique hHM hHL hM hL hMn index_three hne
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x





/-- An orbit whose complement has one point forces a fixed point. -/
theorem exists_fixed_of_orbit_add_one {P X : Type*} [Group P] [MulAction P X] [Finite X]
    (x : X) (hcard : Nat.card X = (MulAction.orbit P x).ncard + 1) :
    ∃ y : X, y ∉ MulAction.orbit P x ∧ ∀ p : P, p • y = y := by
  classical
  have hc : (MulAction.orbit P x)ᶜ.ncard = 1 := by
    rw [Set.ncard_compl, hcard]
    omega
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hc
  have hyout : y ∉ MulAction.orbit P x := by
    have : y ∈ (MulAction.orbit P x)ᶜ := by rw [hy]; simp
    exact this
  refine ⟨y, hyout, fun p => ?_⟩
  have hpout : p • y ∉ MulAction.orbit P x := by
    rintro ⟨q, hq⟩
    apply hyout
    refine ⟨p⁻¹ * q, ?_⟩
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z : X => p⁻¹ • z) hq
  have : p • y ∈ (MulAction.orbit P x)ᶜ := hpout
  rw [hy] at this
  exact Set.mem_singleton_iff.mp this

/-- Order uniqueness excludes a relative orbit missing exactly one coset. -/
theorem relIndex_add_one_ne_index_of_unique {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (not_le : ¬ L ≤ M) :
    M.relIndex L + 1 ≠ M.index := by
  intro he
  let q : G ⧸ M := (1 : G)
  have stab : MulAction.stabilizer L q = M.subgroupOf L := by
    calc
      _ = (MulAction.stabilizer G q).subgroupOf L := by ext; rfl
      _ = _ := by rw [show MulAction.stabilizer G q = M from MulAction.stabilizer_quotient M]
  have orbit_card : (MulAction.orbit L q).ncard = M.relIndex L := by
    rw [← MulAction.index_stabilizer L q, stab]
    rfl
  have card_space : Nat.card (G ⧸ M) = (MulAction.orbit L q).ncard + 1 := by
    rw [orbit_card]
    exact he.symm
  obtain ⟨y, _, hy⟩ := exists_fixed_of_orbit_add_one q card_space
  have hLS : L ≤ MulAction.stabilizer G y := by
    intro l hl
    exact hy ⟨l, hl⟩
  have hSM : MulAction.stabilizer G y = M :=
    index_injective_over H unique (hHL.trans hLS) hHM (MulAction.index_stabilizer_of_transitive G y)
  exact not_le (by rwa [hSM] at hLS)

/-- An index-four non-normal maximal overgroup has full relative index outside itself. -/
theorem relIndex_four_of_unique {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_four : M.index = 4) (not_le : ¬ L ≤ M) : M.relIndex L = 4 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have h3 : M.relIndex L ≠ 3 := by
    intro h
    apply relIndex_add_one_ne_index_of_unique H M L unique hHM hHL not_le
    omega
  have upper : M.relIndex L ≤ 4 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_four] using h
  omega



/-- A full relative index implies that the two subgroups generate the ambient group. -/
theorem sup_eq_top_of_full_relIndex {G : Type*} [Group G] [Finite G]
    (M N : Subgroup G) (full : M.relIndex N = M.index) : M ⊔ N = ⊤ := by
  have big : M.index ≤ M.relIndex (M ⊔ N) := by
    rw [← full]
    exact Subgroup.relIndex_le_of_le_right le_sup_right (M.subgroupOf (M ⊔ N)).index_ne_zero_of_finite
  have tower := Subgroup.relIndex_mul_index (H := M) (K := M ⊔ N) le_sup_left
  have pos : 0 < M.index := Nat.pos_of_ne_zero M.index_ne_zero_of_finite
  have epos : 0 < (M ⊔ N).index := Nat.pos_of_ne_zero (M ⊔ N).index_ne_zero_of_finite
  apply Subgroup.index_eq_one.mp
  nlinarith

/-- A cyclic quotient cannot collapse the intersection with another overgroup completely. -/
theorem not_le_inf_cyclic_kernel {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (not_le : ¬ L ≤ M) : ¬ L ⊓ N ≤ M := by
  intro collapse
  let E := N ⊔ (M ⊓ L)
  have : E.Normal := normal_of_contains_cyclic_kernel N E le_sup_left
  have normal : (E.subgroupOf L).Normal := inferInstance
  have eq_subgroups : E.subgroupOf L = M.subgroupOf L := by
    ext y
    change (y : G) ∈ E ↔ (y : G) ∈ M
    constructor
    · intro hy
      obtain ⟨n, hn, k, hk, he⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      have hnL : n ∈ L := by
        have h := L.mul_mem y.property (L.inv_mem hk.2)
        simpa [← he, mul_assoc] using h
      rw [← he]
      exact M.mul_mem (collapse ⟨hnL, hn⟩) hk.1
    · intro hy
      exact Subgroup.mem_sup_right ⟨hy, y.property⟩
  have hn : (M.subgroupOf L).Normal := eq_subgroups ▸ normal
  exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)

theorem index_inf_four_mul {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (nonnormal : ¬ M.Normal) (index_four : M.index = 4) (hne : M ≠ L) :
    (M ⊓ L).index = 4 * L.index := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_four_of_unique H M L unique hHM hHL hM nonnormal index_four not_le
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right, hr] at hi
  exact hi.symm

theorem intersection_sup_normal_index_four {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_four : M.index = 4) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have not_le' := not_le_inf_cyclic_kernel H N M L unique hHM hHL hM hMn not_le
  have hr := relIndex_four_of_unique H M (L ⊓ N) unique hHM (le_inf hHL hHN)
    hM hMn index_four not_le'
  have hLN := maximal_sup_normal_of_cyclic N L hL hLn
  have hLidx := relIndex_eq_index_of_normal_sup N L hLN
  have hrel := Subgroup.relIndex_inf_mul_relIndex M L N
  rw [hr, hLidx] at hrel
  have hi := index_inf_four_mul H M L unique hHM hHL hM hL hMn index_four hne
  apply sup_eq_top_of_full_relIndex (M ⊓ L) N
  exact hrel.symm.trans hi.symm



theorem bad_lifts_intersection_four_ratio {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_four : M.index = 4) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((4 * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_four H N M L hHN unique hHM hHL hM hL hMn hLn index_four hne
  have hi := index_inf_four_mul H M L unique hHM hHL hM hL hMn index_four hne
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x





-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/mo-441997.lean#L6-L18 (via LTS Wiki)
-- Credit: @xor2k.
lemma relIndex_sup_normal {G : Type*} [Group G] [Finite G] (M Q : Subgroup G) [Q.Normal] :
    M.relIndex (M ⊔ Q) = M.relIndex Q := by
  have h1 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) M (M ⊔ Q) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) Q (M ⊔ Q) inf_le_right le_sup_right
  rw [Subgroup.relIndex_sup_right, Subgroup.inf_relIndex_right] at h2
  have h3 : (M ⊓ Q).relIndex M = Q.relIndex M := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
  rw [h3] at h1
  have hpos : 0 < Q.relIndex M :=
    Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card Q M) Nat.card_pos
  rw [← h2] at h1
  rw [mul_comm (M.relIndex Q)] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

theorem relIndex_dvd_index_normal_right {G : Type*} [Group G] [Finite G]
    (M N : Subgroup G) [N.Normal] : M.relIndex N ∣ M.index := by
  rw [← relIndex_sup_normal M N]
  exact Subgroup.relIndex_dvd_index_of_le le_sup_left

theorem relIndex_inf_normal_dvd {G : Type*} [Group G] [Finite G]
    (M L N : Subgroup G) [N.Normal] : M.relIndex (L ⊓ N) ∣ M.relIndex L := by
  have eq_subgroups : (L ⊓ N).subgroupOf L = N.subgroupOf L := by ext x; simp
  have : ((L ⊓ N).subgroupOf L).Normal := by
    rw [eq_subgroups]
    infer_instance
  have h := relIndex_dvd_index_normal_right (M.subgroupOf L) ((L ⊓ N).subgroupOf L)
  change M.relIndex (L ⊓ N) ∣ (M.subgroupOf L).index
  simpa only [Subgroup.relIndex_subgroupOf inf_le_left] using h

theorem relIndex_five_options_of_unique {G : Type*} [Group G] [Finite G]
    (H M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_five : M.index = 5) (not_le : ¬ L ≤ M) :
    M.relIndex L = 3 ∨ M.relIndex L = 5 := by
  have h0 : M.relIndex L ≠ 0 := (M.subgroupOf L).index_ne_zero_of_finite
  have h1 : M.relIndex L ≠ 1 := fun h => not_le (Subgroup.relIndex_eq_one.mp h)
  have h2 : M.relIndex L ≠ 2 := by
    intro h
    have hn : (M.subgroupOf L).Normal := (M.subgroupOf L).normal_of_index_eq_two h
    exact nonnormal (normal_of_normal_intersection H M L unique hHM hHL maximal not_le hn)
  have h4 : M.relIndex L ≠ 4 := by
    intro h
    apply relIndex_add_one_ne_index_of_unique H M L unique hHM hHL not_le
    omega
  have upper : M.relIndex L ≤ 5 := by
    have h := Subgroup.relIndex_le_of_le_right (H := M) (K := L) (L := ⊤) le_top
      (by simpa only [Subgroup.relIndex_top_right] using M.index_ne_zero_of_finite)
    simpa only [Subgroup.relIndex_top_right, index_five] using h
  omega

theorem relIndex_five_stable_in_cyclic_kernel {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (maximal : IsCoatom M) (nonnormal : ¬ M.Normal)
    (index_five : M.index = 5) (not_le : ¬ L ≤ M) :
    M.relIndex (L ⊓ N) = M.relIndex L := by
  have original := relIndex_five_options_of_unique H M L unique hHM hHL maximal nonnormal index_five not_le
  have not_le' := not_le_inf_cyclic_kernel H N M L unique hHM hHL maximal nonnormal not_le
  have restricted := relIndex_five_options_of_unique H M (L ⊓ N) unique hHM (le_inf hHL hHN)
    maximal nonnormal index_five not_le'
  have divides := relIndex_inf_normal_dvd M L N
  rcases original with ho | ho <;> rcases restricted with hr | hr <;> simp_all

theorem intersection_sup_normal_index_five {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_five : M.index = 5) (hne : M ≠ L) :
    (M ⊓ L) ⊔ N = ⊤ := by
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hne.symm))
  have hr := relIndex_five_stable_in_cyclic_kernel H N M L hHN unique hHM hHL hM hMn index_five not_le
  have hLN := maximal_sup_normal_of_cyclic N L hL hLn
  have hLidx := relIndex_eq_index_of_normal_sup N L hLN
  have hrel := Subgroup.relIndex_inf_mul_relIndex M L N
  rw [hr, hLidx] at hrel
  have hi := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
  rw [Subgroup.inf_relIndex_right] at hi
  apply sup_eq_top_of_full_relIndex (M ⊓ L) N
  exact hrel.symm.trans hi



/-- An index-three overgroup excludes the deficient index-five intersection at index ten. -/
theorem relIndex_five_ten_of_three {G : Type*} [Group G] [Finite G]
    (H A M L : Subgroup G)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHA : H ≤ A) (hHM : H ≤ M) (hHL : H ≤ L)
    (hA : IsCoatom A) (hM : IsCoatom M) (hL : IsCoatom L)
    (hAn : ¬ A.Normal) (hMn : ¬ M.Normal) (hLn : ¬ L.Normal)
    (index_three : A.index = 3) (index_five : M.index = 5) (index_ten : L.index = 10) :
    M.relIndex L = 5 := by
  have hAM : A ≠ M := by intro h; have := congrArg Subgroup.index h; omega
  have hAL : A ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have hML : M ≠ L := by intro h; have := congrArg Subgroup.index h; omega
  have not_le : ¬ L ≤ M := by
    intro h
    exact hM.ne_top (hL.2 M (lt_of_le_of_ne h hML.symm))
  rcases relIndex_five_options_of_unique H M L unique hHM hHL hM hMn index_five not_le with hr | hr
  · exfalso
    have hI : (M ⊓ L).index = 30 := by
      have h := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
      rw [Subgroup.inf_relIndex_right, hr, index_ten] at h
      exact h.symm
    have hJ : (A ⊓ L).index = 30 := by
      simpa only [index_ten] using index_inf_three_mul H A L unique hHA hHL hA hL hAn index_three hAL
    have heq : M ⊓ L = A ⊓ L := index_injective_over H unique (le_inf hHM hHL)
      (le_inf hHA hHL) (hI.trans hJ.symm)
    let K := A ⊓ M
    have hK : K.index = 15 := by
      simpa only [K, index_five] using index_inf_three_mul H A M unique hHA hHM hA hM hAn index_three hAM
    have meet : L ⊓ K = M ⊓ L := by
      apply le_antisymm
      · exact le_inf (inf_le_right.trans inf_le_right) inf_le_left
      · apply le_inf inf_le_right
        apply le_inf ?_ inf_le_left
        rw [heq]
        exact inf_le_left
    have relative_two : L.relIndex K = 2 := by
      have h := Subgroup.relIndex_mul_index (H := L ⊓ K) (K := K) inf_le_right
      rw [Subgroup.inf_relIndex_right, meet, hI, hK] at h
      omega
    have not_le_K : ¬ K ≤ L := by
      intro h
      have h1 := Subgroup.relIndex_eq_one.mpr h
      omega
    have normal : (L.subgroupOf K).Normal := (L.subgroupOf K).normal_of_index_eq_two relative_two
    exact hLn (normal_of_normal_intersection H L K unique hHL (le_inf hHA hHM) hL not_le_K normal)
  · exact hr



theorem bad_lifts_intersection_five_ratio {G : Type*} [Group G] [Finite G]
    (H N M L : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (hHM : H ≤ M) (hHL : H ≤ L) (hM : IsCoatom M) (hL : IsCoatom L)
    (hMn : ¬ M.Normal) (hLn : ¬ L.Normal) (index_five : M.index = 5) (hne : M ≠ L)
    (x : G) :
    (Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} : ℚ) =
      (Nat.card N : ℚ) / ((M.relIndex L * L.index : ℕ) : ℚ) := by
  have hs := intersection_sup_normal_index_five H N M L hHN unique hHM hHL hM hL hMn hLn index_five hne
  have hi : (M ⊓ L).index = M.relIndex L * L.index := by
    have h := Subgroup.relIndex_mul_index (H := M ⊓ L) (K := L) inf_le_right
    rw [Subgroup.inf_relIndex_right] at h
    exact h.symm
  simpa only [Subgroup.mem_inf, hi] using bad_lifts_ratio_of_sup N (M ⊓ L) hs x

set_option maxHeartbeats 2000000 in
theorem exists_lift_avoiding_fourteen {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    (few : S.card ≤ 14) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : N, ∀ M ∈ S, (z : G) * x ∉ M := by
  classical
  have : IsCyclic (G ⧸ N) := cyclic_of_unique_card (unique_card_quotient H N hHN unique)
  have maximal : ∀ M ∈ S, IsCoatom M := fun M hM => (hS M hM).1
  have lower : ∀ M ∈ S, 3 ≤ M.index := fun M hM => three_le_index_of_nonnormal M (hS M hM).2.2
  have inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)) := by
    intro M hM L hL he
    exact index_injective_over H unique (hS M hM).2.1 (hS L hL).2.1 he
  let : Fintype G := Fintype.ofFinite G
  let : DecidableEq N := fun a b => Classical.propDecidable (a = b)
  let A := S.filter (fun M => ∃ z : N, (z : G) * x ∈ M)
  let D := A.image (fun M => M.index)
  have hcard : D.card ≤ 14 :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans few)
  have hl : ∀ d ∈ D, 3 ≤ d := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    exact lower M (Finset.mem_filter.mp hM).1
  have data (d : ℕ) : ∃ P : Subgroup N, ∃ b : N,
      d ∈ D → P.index = d ∧ ∀ M ∈ A, M.index = d →
        ∀ z : N, ((z : G) * x ∈ M ↔ z * b⁻¹ ∈ P) := by
    by_cases hd : d ∈ D
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hMS, b, hb⟩ := Finset.mem_filter.mp hM
      have hdata := bad_lifts_coset_data N M x (maximal M hMS) hx b hb
      refine ⟨M.subgroupOf N, b, fun _ => ⟨hdata.1, ?_⟩⟩
      intro L hL he z
      have hLM : L = M := inj (Finset.mem_filter.mp hL).1 hMS he
      subst L
      exact hdata.2 z
    · exact ⟨⊥, 1, fun h => False.elim (hd h)⟩
  choose P b hp using data
  have uniform : 3 ∈ D → ∀ d ∈ D, d ≠ 3 →
      (((Finset.univ.filter (fun z : N => z * (b 3)⁻¹ ∈ P 3)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d))).card : ℚ) =
        (Nat.card N : ℚ) / ((3 * d : ℕ) : ℚ) := by
    intro h3 d hd hd3
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h3
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd3 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have ratio := bad_lifts_intersection_three_ratio H N M L unique
      (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
      (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
    rw [hLi] at ratio
    have heq : (Finset.univ.filter (fun z : N => z * (b 3)⁻¹ ∈ P 3)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d)) =
        Finset.univ.filter (fun z : N => (z : G) * x ∈ M ∧ (z : G) * x ∈ L) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hp 3 h3).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm
    rw [heq]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ratio
  have uniform_four : 4 ∈ D → ∀ d ∈ D, d ≠ 4 →
      (((Finset.univ.filter (fun z : N => z * (b 4)⁻¹ ∈ P 4)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d))).card : ℚ) =
        (Nat.card N : ℚ) / ((4 * d : ℕ) : ℚ) := by
    intro h4 d hd hd4
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h4
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd4 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have ratio := bad_lifts_intersection_four_ratio H N M L hHN unique
      (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
      (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
    rw [hLi] at ratio
    have heq : (Finset.univ.filter (fun z : N => z * (b 4)⁻¹ ∈ P 4)) ∩
        (Finset.univ.filter (fun z : N => z * (b d)⁻¹ ∈ P d)) =
        Finset.univ.filter (fun z : N => (z : G) * x ∈ M ∧ (z : G) * x ∈ L) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hp 4 h4).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm
    rw [heq]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ratio
  have uniform_five : 5 ∈ D → ∀ d ∈ D, d ≠ 5 → ∃ r : ℕ,
      (r = 3 ∨ r = 5) ∧ ((3 ∈ D ∧ d = 10) → r = 5) ∧
      (Nat.card {z : N // z * (b 5)⁻¹ ∈ P 5 ∧ z * (b d)⁻¹ ∈ P d} : ℚ) =
        (Nat.card N : ℚ) / ((r * d : ℕ) : ℚ) := by
    intro h5 d hd hd5
    obtain ⟨M, hMA, hMi⟩ := Finset.mem_image.mp h5
    obtain ⟨L, hLA, hLi⟩ := Finset.mem_image.mp hd
    have hMS := (Finset.mem_filter.mp hMA).1
    have hLS := (Finset.mem_filter.mp hLA).1
    have hML : M ≠ L := by
      intro he
      exact hd5 (hLi.symm.trans ((congrArg Subgroup.index he).symm.trans hMi))
    have not_le : ¬ L ≤ M := by
      intro h
      exact (hS M hMS).1.ne_top ((hS L hLS).1.2 M (lt_of_le_of_ne h hML.symm))
    have options := relIndex_five_options_of_unique H M L unique (hS M hMS).2.1
      (hS L hLS).2.1 (hS M hMS).1 (hS M hMS).2.2 hMi not_le
    refine ⟨M.relIndex L, options, ?_, ?_⟩
    · rintro ⟨h3, hd10⟩
      obtain ⟨J, hJA, hJi⟩ := Finset.mem_image.mp h3
      have hJS := (Finset.mem_filter.mp hJA).1
      exact relIndex_five_ten_of_three H J M L unique
        (hS J hJS).2.1 (hS M hMS).2.1 (hS L hLS).2.1
        (hS J hJS).1 (hS M hMS).1 (hS L hLS).1
        (hS J hJS).2.2 (hS M hMS).2.2 (hS L hLS).2.2 hJi hMi (hLi.trans hd10)
    · have count := bad_lifts_intersection_five_ratio H N M L hHN unique
        (hS M hMS).2.1 (hS L hLS).2.1 (hS M hMS).1 (hS L hLS).1
        (hS M hMS).2.2 (hS L hLS).2.2 hMi hML x
      rw [hLi] at count
      have cardeq : Nat.card {z : N // z * (b 5)⁻¹ ∈ P 5 ∧ z * (b d)⁻¹ ∈ P d} =
          Nat.card {z : N // (z : G) * x ∈ M ∧ (z : G) * x ∈ L} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl N) (fun z =>
          ((hp 5 h5).2 M hMA hMi z).symm.and ((hp d hd).2 L hLA hLi z).symm)
      exact (congrArg (fun n : ℕ => (n : ℚ)) cardeq).trans count
  obtain ⟨z, hz⟩ := CosetCover.fourteen_cosets_do_not_cover_of_five_overlap D hl hcard P b
    (fun d hd => (hp d hd).1) uniform uniform_four uniform_five
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)


/-- The full fourteen-exception case, using the index-three and index-four structural overlaps. -/
theorem relative_cyclic_of_at_most_fourteen_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 14) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 14 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_fourteen H N hHN unique S
    (fun M hM => (mem M).mp hM) hcard x hx
  let g : G := (z : G) * x
  have hg : N ⊔ Subgroup.zpowers g = ⊤ := by
    have hxmem : x ∈ N ⊔ Subgroup.zpowers g := by
      have h₁ : (z : G)⁻¹ ∈ N ⊔ Subgroup.zpowers g := Subgroup.mem_sup_left (N.inv_mem z.property)
      have h₂ : g ∈ N ⊔ Subgroup.zpowers g := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
      simpa [g, mul_assoc] using (N ⊔ Subgroup.zpowers g).mul_mem h₁ h₂
    apply top_unique
    rw [← hx]
    exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
  refine ⟨g, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · have hHK : H ≤ K := le_sup_left.trans hle
    have hgK : g ∈ K := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hKS : K ∉ S := fun hmem => avoid K hmem hgK
    have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKS⟩
    have htop : ⊤ ≤ K := by
      rw [← hg]
      exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
    exact False.elim (hK.ne_top (top_unique htop))









theorem relative_cyclic_of_at_most_thirteen_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 13) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_fourteen_nonnormal H unique (few.trans (by decide))

theorem relative_cyclic_of_at_most_twelve_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 12) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_fourteen_nonnormal H unique (few.trans (by decide))


theorem relative_cyclic_of_nilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  apply relative_cyclic_of_at_most_fourteen_nonnormal H unique
  have normal (M : Subgroup G) (hM : IsCoatom M) : M.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 rfl rfl).mp inferInstance M hM
  have empty : IsEmpty {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} :=
    ⟨fun M => M.property.2.2 (normal M.val M.property.1)⟩
  have zero : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl empty)
  rw [zero]
  decide


/-- Exactly fifteen non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    bad.card = 15 → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- At least sixteen non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    16 ≤ bad.card → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro fifteen sixteen G _ _ H hH unique
  classical
  let : Fintype G := Fintype.ofFinite G
  let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ bad ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [bad]
  by_cases hsum : (∑ M ∈ bad, (1 : ℚ) / M.index) < 1
  · apply relative_cyclic_of_small_exceptional_sum H bad unique
      (fun M hM => ((mem M).mp hM).1)
    · intro K hK hHK hKb
      by_contra hn
      exact hKb ((mem K).mpr ⟨hK, hHK, hn⟩)
    · exact hsum
  · have hge : (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index := le_of_not_gt hsum
    by_cases few : bad.card ≤ 14
    · apply relative_cyclic_of_at_most_fourteen_nonnormal H unique
      simpa [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
    · by_cases exact_fifteen : bad.card = 15
      · exact fifteen G H hH unique exact_fifteen hge
      · exact sixteen G H hH unique (by change 16 ≤ bad.card; omega) hge

end OMA.R_mo_206188_R1_H2_R1
