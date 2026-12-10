import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity with twelve non-normal maximal overgroups

Reduction of mo-206188.R1.H2. Credit: @istamenkovic.

Intersect the normal maximal overgroups of H to obtain a normal subgroup N containing H.
Order uniqueness makes G/N cyclic. Nonempty bad-generator-lift sets are cosets in N,
with distinct maximal-overgroup indices at least three.

For an index-three or index-four non-normal maximal overgroup M, order uniqueness forces
full relative index in every overgroup of H not contained in M. Relative index two is
excluded by normality and a normalizer argument. An orbit missing exactly one coset gives
a fixed point whose stabilizer has the same order as M, excluding relative index three
in the index-four case. Cyclic-quotient structure transfers these exact intersections
to the generator-lift fiber.

Count the present anchor indices among {3,4,5,7,11,13,17} jointly. Within each residual
coset, restrict all compatible anchors to its subgroup and use their pairwise coprime
indices to count the joint complement. Indices three and four are always compatible
by the structural results. A certificate over all 128 anchor subsets uses tail denominators
24,34,30,40 according to the presence of three and four. It bounds the union of twelve
bad-lift cosets by 1329/1330 of the fiber, leaving a generator outside every exception.

The coset theorem requires the index-three and index-four overlap conditions. The full
relative-cyclicity theorem derives them from the original group hypotheses. The reciprocal
sum criterion also handles arbitrary families with sum less than one. H1 leaves exactly
thirteen exceptions and H2 at least fourteen, both with reciprocal-index sum at least one.
The unrestricted finite-group conjecture remains open unless both residual cases are proved.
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

theorem reciprocal_sum_five_bound (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 5) :
    (∑ d ∈ s, (1 : ℚ) / d) ≤ 5 / 7 + (if 3 ∈ s then 4 / 21 else 0) +
      (if 4 ∈ s then 3 / 28 else 0) + (if 5 ∈ s then 2 / 35 else 0) + 1 / 42 := by
  have term (d : ℕ) (hd : 3 ≤ d) :
      (1 : ℚ) / d ≤ 1 / 7 + (if d = 3 then 4 / 21 else 0) +
        (if d = 4 then 3 / 28 else 0) + (if d = 5 then 2 / 35 else 0) +
        (if d = 6 then 1 / 42 else 0) := by
    rcases lt_or_ge d 7 with h | h
    · interval_cases d <;> norm_num
    · have hq : (7 : ℚ) ≤ d := by exact_mod_cast h
      simp only [if_neg (show d ≠ 3 by omega), if_neg (show d ≠ 4 by omega),
        if_neg (show d ≠ 5 by omega), if_neg (show d ≠ 6 by omega), add_zero]
      exact one_div_le_one_div_of_le (by norm_num) hq
  have hcq : (s.card : ℚ) ≤ 5 := by exact_mod_cast hc
  calc
    _ ≤ ∑ d ∈ s, (1 / 7 + (if d = 3 then 4 / 21 else 0) +
        (if d = 4 then 3 / 28 else 0) + (if d = 5 then 2 / 35 else 0) +
        (if d = 6 then 1 / 42 else 0) : ℚ) := Finset.sum_le_sum (fun d hd => term d (hl d hd))
    _ = (s.card : ℚ) / 7 + (if 3 ∈ s then 4 / 21 else 0) + (if 4 ∈ s then 3 / 28 else 0) +
        (if 5 ∈ s then 2 / 35 else 0) + (if 6 ∈ s then 1 / 42 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := by split_ifs <;> linarith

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

theorem card_biUnion_add_star_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset α) {a : ι} (ha : a ∈ s) :
    (s.biUnion B).card + (∑ i ∈ s.erase a, (B a ∩ B i).card) ≤ ∑ i ∈ s, (B i).card := by
  classical
  have h := card_union_biUnion_add_star_le (B a) B (s.erase a)
  rw [← Finset.biUnion_insert, Finset.insert_erase ha,
    Finset.add_sum_erase s (fun i => (B i).card) ha] at h
  exact h

/-- Five cosets with distinct indices at least three cannot cover a finite group. -/
theorem five_cosets_do_not_cover {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 5)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let Q : ℚ := Nat.card G
  have hQ : 0 < Q := by
    change (0 : ℚ) < (Nat.card G : ℚ)
    exact_mod_cast (Nat.card_pos (α := G))
  have hB (d : ℕ) (hd : d ∈ s) : ((B d).card : ℚ) = Q * (1 / (d : ℚ)) := by
    simpa [B, Q, hi d hd, div_eq_mul_inv] using right_coset_card_ratio (K d) (a d)
  have hsum : (∑ d ∈ s, ((B d).card : ℚ)) = Q * ∑ d ∈ s, (1 : ℚ) / d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hB
  have hu : ((s.biUnion B).card : ℚ) ≤ Q * ∑ d ∈ s, (1 : ℚ) / d := by
    rw [← hsum]
    exact_mod_cast (Finset.card_biUnion_le (s := s) (t := B))
  have bound := mul_le_mul_of_nonneg_left (reciprocal_sum_five_bound s hl hc) hQ.le
  have hlt : ((s.biUnion B).card : ℚ) < Q := by
    by_cases h3 : 3 ∈ s
    · have overlap (d : ℕ) (hd : d ∈ s.erase 3) :
          (if d = 4 then Q / 12 else 0) + (if d = 5 then Q / 15 else 0) ≤
            ((B 3 ∩ B d).card : ℚ) := by
        by_cases h4 : d = 4
        · subst d
          have h4s : 4 ∈ s := (Finset.mem_erase.mp hd).2
          have cop : (K 3).index.Coprime (K 4).index := by rw [hi 3 h3, hi 4 h4s]; decide
          have he : ((B 3 ∩ B 4).card : ℚ) = Q / 12 := by
            simpa [B, Q, hi 3 h3, hi 4 h4s] using
              right_coset_inter_card_ratio (K 3) (K 4) cop (a 3) (a 4)
          simpa using he.ge
        · by_cases h5 : d = 5
          · subst d
            have h5s : 5 ∈ s := (Finset.mem_erase.mp hd).2
            have cop : (K 3).index.Coprime (K 5).index := by rw [hi 3 h3, hi 5 h5s]; decide
            have he : ((B 3 ∩ B 5).card : ℚ) = Q / 15 := by
              simpa [B, Q, hi 3 h3, hi 5 h5s] using
                right_coset_inter_card_ratio (K 3) (K 5) cop (a 3) (a 5)
            simpa using he.ge
          · simp only [if_neg h4, if_neg h5, zero_add]
            positivity
      have lower : (if 4 ∈ s then Q / 12 else 0) + (if 5 ∈ s then Q / 15 else 0) ≤
          ∑ d ∈ s.erase 3, ((B 3 ∩ B d).card : ℚ) := by
        calc
          _ = ∑ d ∈ s.erase 3, ((if d = 4 then Q / 12 else 0) +
              (if d = 5 then Q / 15 else 0)) := by simp [Finset.sum_add_distrib]
          _ ≤ _ := Finset.sum_le_sum overlap
      have star : ((s.biUnion B).card : ℚ) + (∑ d ∈ s.erase 3, ((B 3 ∩ B d).card : ℚ)) ≤
          Q * ∑ d ∈ s, (1 : ℚ) / d := by
        rw [← hsum]
        exact_mod_cast (card_biUnion_add_star_le s B h3)
      simp only [if_pos h3] at bound
      split_ifs at bound lower <;> nlinarith
    · simp only [if_neg h3] at bound
      split_ifs at bound <;> nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    change ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) at hlt
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c173e4e6616713a672f06e1692f6e6f13864a246/reductions/Erdos564.erdos_564.R1.H1.R1.H2.R2.lean#L78-L111 (via LTS Wiki)
-- Credit: @William7743.
theorem finset_card_biUnion_add_sum_parent_inter_le
    {β Ω : Type*} [DecidableEq β] [DecidableEq Ω]
    (I : Finset β) (E : β → Finset Ω) (par : β → Option β) (rank : β → ℕ)
    (hpar : ∀ j ∈ I, ∀ i, par j = some i → i ∈ I ∧ rank i < rank j) :
    (I.biUnion E).card +
      (∑ j ∈ I, (par j).elim 0 (fun i => (E j ∩ E i).card)) ≤
      ∑ j ∈ I, (E j).card := by
  let overlap (j : β) := (par j).elim 0 (fun i => (E j ∩ E i).card)
  change (I.biUnion E).card + (∑ j ∈ I, overlap j) ≤ ∑ j ∈ I, (E j).card
  induction I using Finset.induction_on_max_value rank with
  | empty => simp
  | insert j I hj hmax ih =>
    have hsmall : ∀ k ∈ I, ∀ i, par k = some i → i ∈ I ∧ rank i < rank k := by
      intro k hk i hki
      obtain ⟨hi, hlt⟩ := hpar k (Finset.mem_insert_of_mem hk) i hki
      refine ⟨?_, hlt⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (not_lt_of_ge (hmax k hk) hlt).elim
      · exact hi
    have hjover : overlap j ≤ (E j ∩ I.biUnion E).card := by
      cases h : par j with
      | none => simp [overlap, h]
      | some i =>
        obtain ⟨hi, hlt⟩ := hpar j (Finset.mem_insert_self j I) i h
        have hiI : i ∈ I := by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (lt_irrefl _ hlt).elim
          · exact hi
        simpa [overlap, h] using Finset.card_le_card
          (Finset.inter_subset_inter_left (s := E j) (Finset.subset_biUnion_of_mem E hiI))
    have hcard := Finset.card_union_add_card_inter (E j) (I.biUnion E)
    have hprev := ih hsmall
    rw [Finset.biUnion_insert, Finset.sum_insert hj, Finset.sum_insert hj]
    omega

theorem card_biUnion_add_parent_le {α : Type*} [DecidableEq α]
    (s : Finset ℕ) (B : ℕ → Finset α) (p : ℕ → ℕ)
    (decrease : ∀ d ∈ s, p d < d) :
    (s.biUnion B).card + (∑ d ∈ s, if p d ∈ s then (B (p d) ∩ B d).card else 0) ≤
      ∑ d ∈ s, (B d).card := by
  classical
  have h := finset_card_biUnion_add_sum_parent_inter_le s B
    (fun d => if p d ∈ s then some (p d) else none) id (by
      intro j hj i hi
      split_ifs at hi with hp
      · have he : p j = i := Option.some.inj hi
        subst i
        exact ⟨hp, decrease j hj⟩)
  have he (d : ℕ) :
      (if p d ∈ s then some (p d) else none).elim 0 (fun i => (B d ∩ B i).card) =
        if p d ∈ s then (B (p d) ∩ B d).card else 0 := by
    split_ifs <;> simp_all [Finset.inter_comm]
  simpa only [he] using h

theorem six_adjusted_reciprocal_bound (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d)
    (hc : s.card ≤ 6) (p : ℕ → ℕ)
    (hp : ∀ d, p d = if d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8 then 3
      else if d = 6 then 5 else if d = 9 then 4 else 0) :
    (∑ d ∈ s, ((1 : ℚ) / d - if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0)) ≤ 29 / 30 := by
  have h0 : 0 ∉ s := by intro h; have := hl 0 h; omega
  let c4 : ℚ := if 3 ∈ s then 1 / 15 else 3 / 20
  let c5 : ℚ := if 3 ∈ s then 1 / 30 else 1 / 10
  let c6 : ℚ := if 5 ∈ s then 1 / 30 else 1 / 15
  let c7 : ℚ := if 3 ∈ s then 0 else 3 / 70
  let c8 : ℚ := if 3 ∈ s then 0 else 1 / 40
  let c9 : ℚ := if 4 ∈ s then 0 else 1 / 90
  have term (d : ℕ) (hd : 3 ≤ d) :
      (1 : ℚ) / d - (if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0) ≤
        1 / 10 + (if d = 3 then 7 / 30 else 0) + (if d = 4 then c4 else 0) +
        (if d = 5 then c5 else 0) + (if d = 6 then c6 else 0) +
        (if d = 7 then c7 else 0) + (if d = 8 then c8 else 0) + (if d = 9 then c9 else 0) := by
    rcases lt_or_ge d 10 with h | h
    · interval_cases d <;> norm_num [hp, h0, c4, c5, c6, c7, c8, c9] <;>
        split_ifs <;> norm_num
    · have hp0 : p d = 0 := by rw [hp]; split_ifs <;> omega
      simp only [hp0, if_neg h0, sub_zero, if_neg (show d ≠ 3 by omega),
        if_neg (show d ≠ 4 by omega), if_neg (show d ≠ 5 by omega),
        if_neg (show d ≠ 6 by omega), if_neg (show d ≠ 7 by omega),
        if_neg (show d ≠ 8 by omega), if_neg (show d ≠ 9 by omega), add_zero]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have hcq : (s.card : ℚ) ≤ 6 := by exact_mod_cast hc
  calc
    _ ≤ ∑ d ∈ s, (1 / 10 + (if d = 3 then 7 / 30 else 0) + (if d = 4 then c4 else 0) +
        (if d = 5 then c5 else 0) + (if d = 6 then c6 else 0) +
        (if d = 7 then c7 else 0) + (if d = 8 then c8 else 0) + (if d = 9 then c9 else 0) : ℚ) :=
      Finset.sum_le_sum (fun d hd => term d (hl d hd))
    _ = (s.card : ℚ) / 10 + (if 3 ∈ s then 7 / 30 else 0) + (if 4 ∈ s then c4 else 0) +
        (if 5 ∈ s then c5 else 0) + (if 6 ∈ s then c6 else 0) +
        (if 7 ∈ s then c7 else 0) + (if 8 ∈ s then c8 else 0) + (if 9 ∈ s then c9 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ 6 / 10 + (if 3 ∈ s then 7 / 30 else 0) + (if 4 ∈ s then c4 else 0) +
        (if 5 ∈ s then c5 else 0) + c6 + c7 + c8 + c9 := by
      gcongr <;> first | exact hc | exact hcq |
        (dsimp [c6, c7, c8, c9]; split_ifs <;> norm_num)
    _ ≤ 29 / 30 := by
      dsimp [c4, c5, c6, c7, c8, c9]
      split_ifs <;> norm_num

theorem coset_union_parent_bound {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (K : ℕ → Subgroup G) (a : ℕ → G)
    (hi : ∀ d ∈ s, (K d).index = d) (p : ℕ → ℕ)
    (decrease : ∀ d ∈ s, p d < d)
    (cop : ∀ d ∈ s, p d ∈ s → (p d).Coprime d) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (Nat.card G : ℚ) * ∑ d ∈ s, ((1 : ℚ) / d - if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0) := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let Q : ℚ := Nat.card G
  have hB (d : ℕ) (hd : d ∈ s) : ((B d).card : ℚ) = Q * (1 / (d : ℚ)) := by
    simpa [B, Q, hi d hd, div_eq_mul_inv] using right_coset_card_ratio (K d) (a d)
  have hsum : (∑ d ∈ s, ((B d).card : ℚ)) = Q * ∑ d ∈ s, (1 : ℚ) / d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hB
  have hedge (d : ℕ) (hd : d ∈ s) :
      (if p d ∈ s then ((B (p d) ∩ B d).card : ℚ) else 0) =
        Q * (if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0) := by
    by_cases hpd : p d ∈ s
    · have hcop : (K (p d)).index.Coprime (K d).index := by
        simpa only [hi (p d) hpd, hi d hd] using cop d hd hpd
      simp only [if_pos hpd]
      simpa [B, Q, hi (p d) hpd, hi d hd, div_eq_mul_inv] using
        right_coset_inter_card_ratio (K (p d)) (K d) hcop (a (p d)) (a d)
    · simp [hpd]
  have hedges : (∑ d ∈ s, if p d ∈ s then ((B (p d) ∩ B d).card : ℚ) else 0) =
      Q * ∑ d ∈ s, (if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0 : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hedge
  have forest : ((s.biUnion B).card : ℚ) +
      (∑ d ∈ s, if p d ∈ s then ((B (p d) ∩ B d).card : ℚ) else 0) ≤
        ∑ d ∈ s, ((B d).card : ℚ) := by
    exact_mod_cast (card_biUnion_add_parent_le s B p decrease)
  rw [hsum, hedges] at forest
  have h : ((s.biUnion B).card : ℚ) ≤ Q * (∑ d ∈ s, (1 : ℚ) / d) -
      Q * (∑ d ∈ s, (if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0 : ℚ)) := by linarith
  simpa [B, Q, Finset.sum_sub_distrib, mul_sub] using h

/-- Six distinct subgroup indices at least three give a covering proportion at most 29/30. -/
theorem six_coset_union_bound {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 6)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (29 / 30) * (Nat.card G : ℚ) := by
  let p (d : ℕ) := if d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8 then 3
    else if d = 6 then 5 else if d = 9 then 4 else 0
  have decrease : ∀ d ∈ s, p d < d := by
    intro d hd
    have h := hl d hd
    dsimp [p]
    split_ifs <;> omega
  have cop : ∀ d ∈ s, p d ∈ s → (p d).Coprime d := by
    intro d hd hpd
    have hd3 := hl d hd
    have hp3 := hl (p d) hpd
    have small : ∀ d : Fin 10, 3 ≤ d.val → 3 ≤ p d.val → (p d.val).Coprime d.val := by decide
    rcases lt_or_ge d 10 with h | h
    · exact small ⟨d, h⟩ hd3 hp3
    · have hp0 : p d = 0 := by dsimp [p]; split_ifs <;> omega
      rw [hp0] at hp3
      omega
  calc
    _ ≤ (Nat.card G : ℚ) * ∑ d ∈ s, ((1 : ℚ) / d - if p d ∈ s then 1 / ((p d * d : ℕ) : ℚ) else 0) :=
      coset_union_parent_bound s K a hi p decrease cop
    _ ≤ (Nat.card G : ℚ) * (29 / 30) :=
      mul_le_mul_of_nonneg_left (six_adjusted_reciprocal_bound s hl hc p (fun _ => rfl)) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem six_cosets_do_not_cover {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 6)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := six_coset_union_bound s hl hc K a hi
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (29 / 30) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem seven_anchor_numeric_bound (A : Finset ℕ) (hA : A ⊆ ({3, 4, 5, 7} : Finset ℕ))
    (p : ℕ → ℕ)
    (hp : ∀ d, p d = if 3 ∈ A ∧ Nat.Coprime 3 d then 3
      else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
      else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
      else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0) :
    (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) + (7 - (A.card : ℚ)) / 15 +
      (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
        max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) ≤ 59 / 60 := by
  have hpFun : p = fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
      else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
      else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
      else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0 := funext hp
  subst p
  have check : ∀ A ∈ ({3, 4, 5, 7} : Finset ℕ).powerset,
      let p : ℕ → ℕ := fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
        else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
        else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
        else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0
      (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) + (7 - (A.card : ℚ)) / 15 +
        (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
          max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) ≤ 59 / 60 := by
    intro A hmem
    fin_cases hmem <;> norm_num [Finset.sum_insert, Finset.prod_insert,
      Nat.coprime_iff_gcd_eq_one]
  exact check A (Finset.mem_powerset.mpr hA)

set_option maxHeartbeats 1000000 in
theorem sum_remaining_cost_le (R : Finset ℕ) (lower : ∀ d ∈ R, 3 ≤ d)
    (outside : ∀ d ∈ R, d ∉ ({3, 4, 5, 7} : Finset ℕ)) (p : ℕ → ℕ) :
    (∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ))) ≤
      (R.card : ℚ) / 15 + (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
        max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) := by
  let small : Finset ℕ := {6, 8, 9, 10, 11, 12, 13, 14}
  have term (d : ℕ) (hd : d ∈ R) :
      (1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) ≤ 1 / 15 +
        (if d ∈ small then max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0 else 0) := by
    have hd3 := lower d hd
    have hout := outside d hd
    rcases lt_or_ge d 15 with h | h
    · have hs : d ∈ small := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hout
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_pos hs]
      have hm := le_max_left ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0
      exact (sub_le_iff_le_add').mp hm
    · have hs : d ∉ small := by
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hs, add_zero]
      calc
        _ ≤ (1 : ℚ) / d := sub_le_self _ (by positivity)
        _ ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have extra : (∑ d ∈ R, if d ∈ small then
      max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0 else 0) ≤
      ∑ d ∈ small, max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ _
      exact le_max_right _ _
  calc
    _ ≤ ∑ d ∈ R, (1 / 15 + (if d ∈ small then
        max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0 else 0)) :=
      Finset.sum_le_sum term
    _ = (R.card : ℚ) / 15 + (∑ d ∈ R, if d ∈ small then
        max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := by simpa only [small] using add_le_add (le_refl ((R.card : ℚ) / 15)) extra

set_option maxHeartbeats 1000000 in
theorem seven_coset_union_bound {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 7)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (59 / 60) * (Nat.card G : ℚ) := by
  classical
  let T : Finset ℕ := {3, 4, 5, 7}
  let A := s ∩ T
  let R := s \ T
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hAs : A ⊆ s := Finset.inter_subset_left
  have hAT : A ⊆ T := Finset.inter_subset_right
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRlow : ∀ d ∈ R, 3 ≤ d := fun d hd => hl d (hRs hd)
  have hRout : ∀ d ∈ R, d ∉ T := fun _ hd => (Finset.mem_sdiff.mp hd).2
  have hcard : (R.card : ℚ) ≤ 7 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s T
    have hn : A.card + R.card ≤ 7 := by
      change (s ∩ T).card + (s \ T).card ≤ 7
      rw [hpart]
      exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 7 := by exact_mod_cast hn
    linarith
  have pairT : (T : Set ℕ).Pairwise fun d e => d.Coprime e := by
    change ∀ d ∈ T, ∀ e ∈ T, d ≠ e → d.Coprime e
    decide
  have pairA : (A : Set ℕ).Pairwise fun d e => d.Coprime e :=
    fun _ hd _ he hne => pairT (hAT hd) (hAT he) hne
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
      by_cases ht : d ∈ T
      · exact Or.inl ⟨d, Finset.mem_inter.mpr ⟨hd, ht⟩, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, ht⟩, hg⟩
  let p : ℕ → ℕ := fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
    else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
    else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
    else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0
  have parent (d : ℕ) : p d = 0 ∨ (p d ∈ A ∧ (p d).Coprime d) := by
    dsimp [p]
    split_ifs with h3 h4 h5 h7
    · exact Or.inr h3
    · exact Or.inr h4
    · exact Or.inr h5
    · exact Or.inr h7
    · exact Or.inl rfl
  have overlap (d : ℕ) (hd : d ∈ R) :
      Q * (1 / ((p d * d : ℕ) : ℚ)) ≤ ((U ∩ B d).card : ℚ) := by
    rcases parent d with hz | ⟨hpA, hcop⟩
    · simp only [hz, zero_mul, Nat.cast_zero, div_zero, mul_zero]
      positivity
    · have hpidx := hi (p d) (hAs hpA)
      have hdidx := hi d (hRs hd)
      have hcop' : (K (p d)).index.Coprime (K d).index := by
        simpa only [hpidx, hdidx] using hcop
      have he : ((B (p d) ∩ B d).card : ℚ) = Q * (1 / ((p d * d : ℕ) : ℚ)) := by
        simpa [B, Q, hpidx, hdidx, div_eq_mul_inv] using
          right_coset_inter_card_ratio (K (p d)) (K d) hcop' (a (p d)) (a d)
      have sub : (B (p d) ∩ B d).card ≤ (U ∩ B d).card := by
        apply Finset.card_le_card
        intro g hg
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨p d, hpA, (Finset.mem_inter.mp hg).1⟩,
            (Finset.mem_inter.mp hg).2⟩
      have subq : ((B (p d) ∩ B d).card : ℚ) ≤ ((U ∩ B d).card : ℚ) := by exact_mod_cast sub
      rwa [he] at subq
  have star : ((s.biUnion B).card : ℚ) + (∑ d ∈ R, ((U ∩ B d).card : ℚ)) ≤
      (U.card : ℚ) + ∑ d ∈ R, ((B d).card : ℚ) := by
    have h := card_union_biUnion_add_star_le U B R
    rw [hAll] at h
    exact_mod_cast h
  have overlaps : (∑ d ∈ R, Q * (1 / ((p d * d : ℕ) : ℚ))) ≤
      ∑ d ∈ R, ((U ∩ B d).card : ℚ) := Finset.sum_le_sum overlap
  have bound : ((s.biUnion B).card : ℚ) ≤ (U.card : ℚ) +
      ∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((p d * d : ℕ) : ℚ))) := by
    rw [Finset.sum_sub_distrib, ← add_sub_assoc]
    apply (le_sub_iff_add_le).mpr
    exact (add_le_add le_rfl overlaps).trans star
  have rest : (∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((p d * d : ℕ) : ℚ)))) =
      Q * ∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hb : ((B d).card : ℚ) = Q * (1 / (d : ℚ)) := by
      simpa [B, Q, hi d (hRs hd), div_eq_mul_inv] using right_coset_card_ratio (K d) (a d)
    rw [hb]
    ring
  rw [hU, rest] at bound
  have cost := sum_remaining_cost_le R hRlow hRout p
  have numeric := seven_anchor_numeric_bound A hAT p (fun _ => rfl)
  have total : (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
      (∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ))) ≤ 59 / 60 := by
    calc
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (R.card : ℚ) / 15 +
          (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
            max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) := by
        simpa only [add_assoc] using add_le_add (le_refl (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d))) cost
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (7 - (A.card : ℚ)) / 15 +
          (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
            max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) := by gcongr
      _ ≤ 59 / 60 := numeric
  calc
    _ ≤ Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
        ∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ))) := by
      simpa only [mul_add] using bound
    _ ≤ Q * (59 / 60) := mul_le_mul_of_nonneg_left total hQ
    _ = _ := by simp only [Q, mul_comm]

theorem seven_cosets_do_not_cover {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 7)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := seven_coset_union_bound s hl hc K a hi
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (59 / 60) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem eight_anchor_numeric_bound_missing (A : Finset ℕ) (hA : A ⊆ ({3, 4, 5, 7} : Finset ℕ))
    (missing : ¬ (3 ∈ A ∧ 4 ∈ A))
    (p : ℕ → ℕ)
    (hp : ∀ d, p d = if 3 ∈ A ∧ Nat.Coprime 3 d then 3
      else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
      else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
      else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0) :
    (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) + (8 - (A.card : ℚ)) / 15 +
      (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
        max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) ≤ 59 / 60 := by
  have hpFun : p = fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
      else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
      else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
      else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0 := funext hp
  subst p
  have check : ∀ A ∈ ({3, 4, 5, 7} : Finset ℕ).powerset,
      ¬ (3 ∈ A ∧ 4 ∈ A) →
      let p : ℕ → ℕ := fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
        else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
        else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
        else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0
      (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) + (8 - (A.card : ℚ)) / 15 +
        (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
          max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) ≤ 59 / 60 := by
    intro A hmem
    fin_cases hmem <;> norm_num [Finset.sum_insert, Finset.prod_insert,
      Nat.coprime_iff_gcd_eq_one]
  exact check A (Finset.mem_powerset.mpr hA) missing


set_option maxHeartbeats 1000000 in
theorem eight_coset_union_bound_missing {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 8)
    (missing : ¬ (3 ∈ s ∧ 4 ∈ s))
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (59 / 60) * (Nat.card G : ℚ) := by
  classical
  let T : Finset ℕ := {3, 4, 5, 7}
  let A := s ∩ T
  let R := s \ T
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hAs : A ⊆ s := Finset.inter_subset_left
  have hAT : A ⊆ T := Finset.inter_subset_right
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRlow : ∀ d ∈ R, 3 ≤ d := fun d hd => hl d (hRs hd)
  have hRout : ∀ d ∈ R, d ∉ T := fun _ hd => (Finset.mem_sdiff.mp hd).2
  have hcard : (R.card : ℚ) ≤ 8 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s T
    have hn : A.card + R.card ≤ 8 := by
      change (s ∩ T).card + (s \ T).card ≤ 8
      rw [hpart]
      exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 8 := by exact_mod_cast hn
    linarith
  have pairT : (T : Set ℕ).Pairwise fun d e => d.Coprime e := by
    change ∀ d ∈ T, ∀ e ∈ T, d ≠ e → d.Coprime e
    decide
  have pairA : (A : Set ℕ).Pairwise fun d e => d.Coprime e :=
    fun _ hd _ he hne => pairT (hAT hd) (hAT he) hne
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
      by_cases ht : d ∈ T
      · exact Or.inl ⟨d, Finset.mem_inter.mpr ⟨hd, ht⟩, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, ht⟩, hg⟩
  let p : ℕ → ℕ := fun d => if 3 ∈ A ∧ Nat.Coprime 3 d then 3
    else if 4 ∈ A ∧ Nat.Coprime 4 d then 4
    else if 5 ∈ A ∧ Nat.Coprime 5 d then 5
    else if 7 ∈ A ∧ Nat.Coprime 7 d then 7 else 0
  have parent (d : ℕ) : p d = 0 ∨ (p d ∈ A ∧ (p d).Coprime d) := by
    dsimp [p]
    split_ifs with h3 h4 h5 h7
    · exact Or.inr h3
    · exact Or.inr h4
    · exact Or.inr h5
    · exact Or.inr h7
    · exact Or.inl rfl
  have overlap (d : ℕ) (hd : d ∈ R) :
      Q * (1 / ((p d * d : ℕ) : ℚ)) ≤ ((U ∩ B d).card : ℚ) := by
    rcases parent d with hz | ⟨hpA, hcop⟩
    · simp only [hz, zero_mul, Nat.cast_zero, div_zero, mul_zero]
      positivity
    · have hpidx := hi (p d) (hAs hpA)
      have hdidx := hi d (hRs hd)
      have hcop' : (K (p d)).index.Coprime (K d).index := by
        simpa only [hpidx, hdidx] using hcop
      have he : ((B (p d) ∩ B d).card : ℚ) = Q * (1 / ((p d * d : ℕ) : ℚ)) := by
        simpa [B, Q, hpidx, hdidx, div_eq_mul_inv] using
          right_coset_inter_card_ratio (K (p d)) (K d) hcop' (a (p d)) (a d)
      have sub : (B (p d) ∩ B d).card ≤ (U ∩ B d).card := by
        apply Finset.card_le_card
        intro g hg
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨p d, hpA, (Finset.mem_inter.mp hg).1⟩,
            (Finset.mem_inter.mp hg).2⟩
      have subq : ((B (p d) ∩ B d).card : ℚ) ≤ ((U ∩ B d).card : ℚ) := by exact_mod_cast sub
      rwa [he] at subq
  have star : ((s.biUnion B).card : ℚ) + (∑ d ∈ R, ((U ∩ B d).card : ℚ)) ≤
      (U.card : ℚ) + ∑ d ∈ R, ((B d).card : ℚ) := by
    have h := card_union_biUnion_add_star_le U B R
    rw [hAll] at h
    exact_mod_cast h
  have overlaps : (∑ d ∈ R, Q * (1 / ((p d * d : ℕ) : ℚ))) ≤
      ∑ d ∈ R, ((U ∩ B d).card : ℚ) := Finset.sum_le_sum overlap
  have bound : ((s.biUnion B).card : ℚ) ≤ (U.card : ℚ) +
      ∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((p d * d : ℕ) : ℚ))) := by
    rw [Finset.sum_sub_distrib, ← add_sub_assoc]
    apply (le_sub_iff_add_le).mpr
    exact (add_le_add le_rfl overlaps).trans star
  have rest : (∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((p d * d : ℕ) : ℚ)))) =
      Q * ∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hb : ((B d).card : ℚ) = Q * (1 / (d : ℚ)) := by
      simpa [B, Q, hi d (hRs hd), div_eq_mul_inv] using right_coset_card_ratio (K d) (a d)
    rw [hb]
    ring
  rw [hU, rest] at bound
  have cost := sum_remaining_cost_le R hRlow hRout p
  have numeric := eight_anchor_numeric_bound_missing A hAT
    (fun h => missing ⟨hAs h.1, hAs h.2⟩) p (fun _ => rfl)
  have total : (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
      (∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ))) ≤ 59 / 60 := by
    calc
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (R.card : ℚ) / 15 +
          (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
            max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) := by
        simpa only [add_assoc] using add_le_add (le_refl (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d))) cost
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (8 - (A.card : ℚ)) / 15 +
          (∑ d ∈ ({6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ),
            max ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ) - 1 / 15) 0) := by gcongr
      _ ≤ 59 / 60 := numeric
  calc
    _ ≤ Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
        ∑ d ∈ R, ((1 : ℚ) / d - 1 / ((p d * d : ℕ) : ℚ))) := by
      simpa only [mul_add] using bound
    _ ≤ Q * (59 / 60) := mul_le_mul_of_nonneg_left total hQ
    _ = _ := by simp only [Q, mul_comm]


theorem sum_remaining_reciprocal_eleven (R : Finset ℕ) (lower : ∀ d ∈ R, 3 ≤ d)
    (outside : ∀ d ∈ R, d ∉ ({3, 4, 5, 7} : Finset ℕ)) :
    (∑ d ∈ R, (1 : ℚ) / d) ≤ (R.card : ℚ) / 11 + 5 / 66 + 3 / 88 + 2 / 99 + 1 / 110 := by
  have term (d : ℕ) (hd : d ∈ R) : (1 : ℚ) / d ≤ 1 / 11 +
      (if d = 6 then 5 / 66 else 0) + (if d = 8 then 3 / 88 else 0) +
      (if d = 9 then 2 / 99 else 0) + (if d = 10 then 1 / 110 else 0) := by
    have hd3 := lower d hd
    have hout := outside d hd
    rcases lt_or_ge d 11 with h | h
    · have cases : d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hout
        omega
      rcases cases with rfl | rfl | rfl | rfl <;> norm_num
    · simp only [if_neg (show d ≠ 6 by omega), if_neg (show d ≠ 8 by omega),
        if_neg (show d ≠ 9 by omega), if_neg (show d ≠ 10 by omega), add_zero]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  calc
    _ ≤ ∑ d ∈ R, (1 / 11 + (if d = 6 then 5 / 66 else 0) +
        (if d = 8 then 3 / 88 else 0) + (if d = 9 then 2 / 99 else 0) +
        (if d = 10 then 1 / 110 else 0) : ℚ) := Finset.sum_le_sum term
    _ = (R.card : ℚ) / 11 + (if 6 ∈ R then 5 / 66 else 0) +
        (if 8 ∈ R then 3 / 88 else 0) + (if 9 ∈ R then 2 / 99 else 0) +
        (if 10 ∈ R then 1 / 110 else 0) := by simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := by split_ifs <;> linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem eight_uniform_three_numeric_bound (A : Finset ℕ)
    (hA : A ⊆ ({3, 4, 5, 7} : Finset ℕ)) (h3 : 3 ∈ A) (h4 : 4 ∈ A) :
    (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) +
      (2 / 3) * ((8 - (A.card : ℚ)) / 11 + 5 / 66 + 3 / 88 + 2 / 99 + 1 / 110) ≤ 1183 / 1188 := by
  have check : ∀ A ∈ ({3, 4, 5, 7} : Finset ℕ).powerset, 3 ∈ A → 4 ∈ A →
      (1 - (∏ b ∈ A, (1 - (1 : ℚ) / b))) +
        (2 / 3) * ((8 - (A.card : ℚ)) / 11 + 5 / 66 + 3 / 88 + 2 / 99 + 1 / 110) ≤ 1183 / 1188 := by
    intro A hmem
    fin_cases hmem <;> norm_num [Finset.prod_insert]
  exact check A (Finset.mem_powerset.mpr hA) h3 h4


set_option maxHeartbeats 1000000 in
theorem eight_coset_union_bound_uniform_three {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 8)
    (h3 : 3 ∈ s) (h4 : 4 ∈ s)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform : ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (1183 / 1188) * (Nat.card G : ℚ) := by
  classical
  let T : Finset ℕ := {3, 4, 5, 7}
  let A := s ∩ T
  let R := s \ T
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hAs : A ⊆ s := Finset.inter_subset_left
  have hAT : A ⊆ T := Finset.inter_subset_right
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRlow : ∀ d ∈ R, 3 ≤ d := fun d hd => hl d (hRs hd)
  have hRout : ∀ d ∈ R, d ∉ T := fun _ hd => (Finset.mem_sdiff.mp hd).2
  have hcard : (R.card : ℚ) ≤ 8 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s T
    have hn : A.card + R.card ≤ 8 := by
      change (s ∩ T).card + (s \ T).card ≤ 8
      rw [hpart]
      exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 8 := by exact_mod_cast hn
    linarith
  have pairT : (T : Set ℕ).Pairwise fun d e => d.Coprime e := by
    change ∀ d ∈ T, ∀ e ∈ T, d ≠ e → d.Coprime e
    decide
  have pairA : (A : Set ℕ).Pairwise fun d e => d.Coprime e :=
    fun _ hd _ he hne => pairT (hAT hd) (hAT he) hne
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
      by_cases ht : d ∈ T
      · exact Or.inl ⟨d, Finset.mem_inter.mpr ⟨hd, ht⟩, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, ht⟩, hg⟩
  have h3A : 3 ∈ A := Finset.mem_inter.mpr ⟨h3, by simp [T]⟩
  have h4A : 4 ∈ A := Finset.mem_inter.mpr ⟨h4, by simp [T]⟩
  have overlap (d : ℕ) (hd : d ∈ R) :
      Q * (1 / ((3 * d : ℕ) : ℚ)) ≤ ((U ∩ B d).card : ℚ) := by
    have hd3 : d ≠ 3 := by
      intro h
      subst d
      exact hRout 3 hd (by simp [T])
    have he : ((B 3 ∩ B d).card : ℚ) = Q * (1 / ((3 * d : ℕ) : ℚ)) := by
      simpa [B, Q, div_eq_mul_inv] using uniform d (hRs hd) hd3
    have sub : (B 3 ∩ B d).card ≤ (U ∩ B d).card := by
      apply Finset.card_le_card
      intro g hg
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨3, h3A, (Finset.mem_inter.mp hg).1⟩,
          (Finset.mem_inter.mp hg).2⟩
    have subq : ((B 3 ∩ B d).card : ℚ) ≤ ((U ∩ B d).card : ℚ) := by exact_mod_cast sub
    rwa [he] at subq
  have star : ((s.biUnion B).card : ℚ) + (∑ d ∈ R, ((U ∩ B d).card : ℚ)) ≤
      (U.card : ℚ) + ∑ d ∈ R, ((B d).card : ℚ) := by
    have h := card_union_biUnion_add_star_le U B R
    rw [hAll] at h
    exact_mod_cast h
  have overlaps : (∑ d ∈ R, Q * (1 / ((3 * d : ℕ) : ℚ))) ≤
      ∑ d ∈ R, ((U ∩ B d).card : ℚ) := Finset.sum_le_sum overlap
  have bound : ((s.biUnion B).card : ℚ) ≤ (U.card : ℚ) +
      ∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((3 * d : ℕ) : ℚ))) := by
    rw [Finset.sum_sub_distrib, ← add_sub_assoc]
    apply (le_sub_iff_add_le).mpr
    exact (add_le_add le_rfl overlaps).trans star
  have rest : (∑ d ∈ R, (((B d).card : ℚ) - Q * (1 / ((3 * d : ℕ) : ℚ)))) =
      Q * (2 / 3) * ∑ d ∈ R, (1 : ℚ) / d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hb : ((B d).card : ℚ) = Q * (1 / (d : ℚ)) := by
      simpa [B, Q, hi d (hRs hd), div_eq_mul_inv] using right_coset_card_ratio (K d) (a d)
    rw [hb]
    simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hU, rest] at bound
  have cost := sum_remaining_reciprocal_eleven R hRlow hRout
  have numeric := eight_uniform_three_numeric_bound A hAT h3A h4A
  have total : (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
      (2 / 3) * (∑ d ∈ R, (1 : ℚ) / d) ≤ 1183 / 1188 := by
    calc
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
          (2 / 3) * ((R.card : ℚ) / 11 + 5 / 66 + 3 / 88 + 2 / 99 + 1 / 110) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (by norm_num))
      _ ≤ (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) +
          (2 / 3) * ((8 - (A.card : ℚ)) / 11 + 5 / 66 + 3 / 88 + 2 / 99 + 1 / 110) := by gcongr
      _ ≤ 1183 / 1188 := numeric
  calc
    _ ≤ Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (2 / 3) * ∑ d ∈ R, (1 : ℚ) / d) := by
      simpa only [mul_add, mul_assoc] using bound
    _ ≤ Q * (1183 / 1188) := mul_le_mul_of_nonneg_left total hQ
    _ = _ := by simp only [Q, mul_comm]

theorem eight_coset_union_bound_of_three_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 8)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (1183 / 1188) * (Nat.card G : ℚ) := by
  by_cases both : 3 ∈ s ∧ 4 ∈ s
  · exact eight_coset_union_bound_uniform_three s hl hc both.1 both.2 K a hi (uniform both.1)
  · exact (eight_coset_union_bound_missing s hl hc both K a hi).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (59 / 60 : ℚ) ≤ 1183 / 1188) (Nat.cast_nonneg _))

theorem eight_cosets_do_not_cover_of_three_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 8)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ)) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := eight_coset_union_bound_of_three_overlap s hl hc K a hi uniform
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (1183 / 1188) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩


/-- A full pairwise intersection gives a coset of the same index inside the second subgroup. -/
theorem coset_restriction_of_full_intersection {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) (a b : G)
    (full : (Nat.card {g : G // g * a⁻¹ ∈ K ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / ((K.index * L.index : ℕ) : ℚ)) :
    ∃ c : L, (K.subgroupOf L).index = K.index ∧
      ∀ z : L, ((z : G) * b * a⁻¹ ∈ K ↔ z * c⁻¹ ∈ K.subgroupOf L) := by
  classical
  have kpos : (0 : ℚ) < (K.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero K.index_ne_zero_of_finite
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
  have eqrat : (Nat.card L : ℚ) / (K.subgroupOf L).index = (Nat.card L : ℚ) / K.index := by
    calc
      _ = (Nat.card G : ℚ) / ((K.index * L.index : ℕ) : ℚ) := by
        rw [← restricted, ← Nat.card_congr e]
        exact full
      _ = _ := by rw [cardL, Nat.cast_mul]; field_simp
  have nz : ((K.subgroupOf L).index : ℚ) ≠ 0 := by
    exact_mod_cast (K.subgroupOf L).index_ne_zero_of_finite
  have cardLne : (Nat.card L : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := L)).ne'
  have he := (div_eq_div_iff nz kpos.ne').mp eqrat
  have index_eq : (K.subgroupOf L).index = K.index := by
    exact_mod_cast (mul_left_cancel₀ cardLne he).symm
  exact ⟨c, index_eq, pred⟩

/-- Jointly exclude coprime anchor cosets within a residual coset. -/
theorem coset_avoid_coprime_anchors_ratio {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (L : Subgroup G) (b : G) (K : I → Subgroup G) (a : I → G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (full : ∀ i, (Nat.card {g : G // g * (a i)⁻¹ ∈ K i ∧ g * b⁻¹ ∈ L} : ℚ) =
      (Nat.card G : ℚ) / (((K i).index * L.index : ℕ) : ℚ)) :
    (Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i, g * (a i)⁻¹ ∉ K i} : ℚ) =
      ((Nat.card G : ℚ) / L.index) * ∏ i, (1 - (1 : ℚ) / (K i).index) := by
  classical
  choose c index_eq pred using fun i => coset_restriction_of_full_intersection (K i) L (a i) b (full i)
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


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem nine_joint_anchor_numeric_bound (A : Finset ℕ)
    (hA : A ⊆ ({3, 4, 5, 7, 11} : Finset ℕ)) :
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (9 - (A.card : ℚ)) / 18 +
      (∑ d ∈ ({6, 8, 9, 10, 12, 13, 14, 15, 16, 17} : Finset ℕ),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ Nat.Coprime b d), (1 - (1 : ℚ) / b)) / d) - 1 / 18) 0)
      ≤ 21839 / 21840 := by
  have check : ∀ A ∈ ({3, 4, 5, 7, 11} : Finset ℕ).powerset,
      (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (9 - (A.card : ℚ)) / 18 +
        (∑ d ∈ ({6, 8, 9, 10, 12, 13, 14, 15, 16, 17} : Finset ℕ),
          max (((∏ b ∈ A.filter (fun b => b = 3 ∨ Nat.Coprime b d), (1 - (1 : ℚ) / b)) / d) - 1 / 18) 0)
        ≤ 21839 / 21840 := by
    intro A hmem
    fin_cases hmem <;> norm_num [Finset.prod_filter, Finset.prod_insert,
      Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  exact check A (Finset.mem_powerset.mpr hA)

set_option maxHeartbeats 1000000 in
theorem sum_remaining_joint_cost_le (R : Finset ℕ) (lower : ∀ d ∈ R, 3 ≤ d)
    (outside : ∀ d ∈ R, d ∉ ({3, 4, 5, 7, 11} : Finset ℕ))
    (f : ℕ → ℚ) (hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d) :
    (∑ d ∈ R, f d) ≤ (R.card : ℚ) / 18 +
      ∑ d ∈ ({6, 8, 9, 10, 12, 13, 14, 15, 16, 17} : Finset ℕ), max (f d - 1 / 18) 0 := by
  let small : Finset ℕ := {6, 8, 9, 10, 12, 13, 14, 15, 16, 17}
  have term (d : ℕ) (hd : d ∈ R) :
      f d ≤ 1 / 18 + (if d ∈ small then max (f d - 1 / 18) 0 else 0) := by
    have hd3 := lower d hd
    have hout := outside d hd
    rcases lt_or_ge d 18 with h | h
    · have hs : d ∈ small := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hout
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_pos hs]
      exact (sub_le_iff_le_add').mp (le_max_left (f d - 1 / 18) 0)
    · have hs : d ∉ small := by
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hs, add_zero]
      exact (hf d hd).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h))
  have extra : (∑ d ∈ R, if d ∈ small then max (f d - 1 / 18) 0 else 0) ≤
      ∑ d ∈ small, max (f d - 1 / 18) 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ _
      exact le_max_right _ _
  calc
    _ ≤ ∑ d ∈ R, (1 / 18 + (if d ∈ small then max (f d - 1 / 18) 0 else 0)) :=
      Finset.sum_le_sum term
    _ = (R.card : ℚ) / 18 + (∑ d ∈ R, if d ∈ small then max (f d - 1 / 18) 0 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := by simpa only [small] using add_le_add (le_refl ((R.card : ℚ) / 18)) extra


/-- Excluding more anchors can only reduce the residual part of a coset. -/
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
  classical
  let B (p : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a p)⁻¹ ∈ K p)
  let D : Finset G := Finset.univ.filter (fun g => g * b⁻¹ ∈ L)
  have pair : Pairwise fun i j : C => (K i.val).index.Coprime (K j.val).index := by
    intro i j hne
    rw [hi i.val i.property, hi j.val j.property]
    exact hc i.property j.property (fun h => hne (Subtype.ext h))
  have all_full (i : C) :
      (Nat.card {g : G // g * (a i.val)⁻¹ ∈ K i.val ∧ g * b⁻¹ ∈ L} : ℚ) =
        (Nat.card G : ℚ) / (((K i.val).index * L.index : ℕ) : ℚ) := by
    simpa only [hi i.val i.property] using full i.val i.property
  have ratio := coset_avoid_coprime_anchors_ratio L b (fun i : C => K i.val)
    (fun i : C => a i.val) pair all_full
  have seteq : Finset.univ.filter (fun g : G =>
      g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val) = D \ C.biUnion B := by
    ext g
    simp [D, B]
  have cardeq : Nat.card {g : G // g * b⁻¹ ∈ L ∧ ∀ i : C, g * (a i.val)⁻¹ ∉ K i.val} =
      (D \ C.biUnion B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, seteq]
  have prod : (∏ i : C, (1 - (1 : ℚ) / (K i.val).index)) =
      ∏ p ∈ C, (1 - (1 : ℚ) / p) := by
    calc
      _ = ∏ i : C, (1 - (1 : ℚ) / (i.val : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hi i.val i.property]
      _ = _ := Finset.prod_coe_sort C (fun p : ℕ => 1 - (1 : ℚ) / p)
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

set_option maxHeartbeats 2000000 in
theorem nine_coset_union_bound_of_three_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 9)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (21839 / 21840) * (Nat.card G : ℚ) := by
  classical
  let T : Finset ℕ := {3, 4, 5, 7, 11}
  let A := s ∩ T
  let R := s \ T
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  let C (d : ℕ) := A.filter (fun p => p = 3 ∨ Nat.Coprime p d)
  let f (d : ℕ) : ℚ := (∏ p ∈ C d, (1 - (1 : ℚ) / p)) / d
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hAs : A ⊆ s := Finset.inter_subset_left
  have hAT : A ⊆ T := Finset.inter_subset_right
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRlow : ∀ d ∈ R, 3 ≤ d := fun d hd => hl d (hRs hd)
  have hRout : ∀ d ∈ R, d ∉ T := fun _ hd => (Finset.mem_sdiff.mp hd).2
  have hcard : (R.card : ℚ) ≤ 9 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s T
    have hn : A.card + R.card ≤ 9 := by
      change (s ∩ T).card + (s \ T).card ≤ 9
      rw [hpart]
      exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 9 := by exact_mod_cast hn
    linarith
  have pairT : (T : Set ℕ).Pairwise fun d e => d.Coprime e := by
    change ∀ d ∈ T, ∀ e ∈ T, d ≠ e → d.Coprime e
    decide
  have pairA : (A : Set ℕ).Pairwise fun d e => d.Coprime e :=
    fun _ hd _ he hne => pairT (hAT hd) (hAT he) hne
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
      by_cases ht : d ∈ T
      · exact Or.inl ⟨d, Finset.mem_inter.mpr ⟨hd, ht⟩, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, ht⟩, hg⟩
  have residual (d : ℕ) (hd : d ∈ R) : ((B d \ U).card : ℚ) ≤ Q * f d := by
    have hCA : C d ⊆ A := Finset.filter_subset _ _
    have pairC : (C d : Set ℕ).Pairwise fun p q => p.Coprime q :=
      fun _ hp _ hq hne => pairA (hCA hp) (hCA hq) hne
    have full (p : ℕ) (hp : p ∈ C d) :
        (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
      have hps := hAs (hCA hp)
      obtain ⟨_, good⟩ := Finset.mem_filter.mp hp
      rcases good with rfl | cop
      · have hd3 : d ≠ 3 := by
          intro he
          have ho := hRout d hd
          subst d
          exact ho (by simp [T])
        have h := uniform hps d (hRs hd) hd3
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi d (hRs hd)] using h
      · have cop' : (K p).index.Coprime (K d).index := by
          rw [hi p hps, hi d (hRs hd)]
          exact cop
        have h := right_coset_inter_card_ratio (K p) (K d) cop' (a p) (a d)
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi p hps] using h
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
  have bound : ((s.biUnion B).card : ℚ) ≤
      Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + ∑ d ∈ R, f d) := by
    rw [mul_add, ← hU]
    linarith
  have hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d := by
    intro d hd
    have product : (∏ p ∈ C d, (1 - (1 : ℚ) / p)) ≤ 1 := by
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
  have remaining := sum_remaining_joint_cost_le R hRlow hRout f hf
  have numeric := nine_joint_anchor_numeric_bound A hAT
  have total : (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + ∑ d ∈ R, f d ≤ 21839 / 21840 := by
    change (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (9 - (A.card : ℚ)) / 18 +
      (∑ d ∈ ({6, 8, 9, 10, 12, 13, 14, 15, 16, 17} : Finset ℕ), max (f d - 1 / 18) 0)
      ≤ 21839 / 21840 at numeric
    linarith
  exact bound.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left total hQ)

theorem nine_cosets_do_not_cover_of_three_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 9)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ)) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := nine_coset_union_bound_of_three_overlap s hl hc K a hi uniform
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (21839 / 21840) * (Nat.card G : ℚ) at bound
    nlinarith
  have hnat : (s.biUnion B).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hnat
  refine ⟨g, ?_⟩
  intro d hd hmem
  apply hg
  exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [B] using hmem⟩



set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem twelve_joint_anchor_numeric_bound (A : Finset ℕ)
    (hA : A ⊆ ({3, 4, 5, 7, 11, 13, 17} : Finset ℕ)) (cutoff : ℕ)
    (hcutoff : cutoff = if 3 ∈ A then (if 4 ∈ A then 40 else 34) else (if 4 ∈ A then 30 else 24)) :
    (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (12 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Finset ℕ),
        max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ Nat.Coprime b d), (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0)
      ≤ 1329 / 1330 := by
  subst cutoff
  have check : ∀ A ∈ ({3, 4, 5, 7, 11, 13, 17} : Finset ℕ).powerset,
      let cutoff : ℕ := if 3 ∈ A then (if 4 ∈ A then 40 else 34) else (if 4 ∈ A then 30 else 24)
      (1 - ∏ b ∈ A, (1 - (1 : ℚ) / b)) + (12 - (A.card : ℚ)) / cutoff +
        (∑ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Finset ℕ),
          max (((∏ b ∈ A.filter (fun b => b = 3 ∨ b = 4 ∨ Nat.Coprime b d), (1 - (1 : ℚ) / b)) / d) - 1 / cutoff) 0)
        ≤ 1329 / 1330 := by
    intro A hmem
    fin_cases hmem <;> norm_num [Finset.prod_filter, Finset.prod_insert,
      Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  exact check A (Finset.mem_powerset.mpr hA)

set_option maxHeartbeats 1000000 in
theorem sum_remaining_twelve_cost_le (R : Finset ℕ) (lower : ∀ d ∈ R, 3 ≤ d)
    (outside : ∀ d ∈ R, d ∉ ({3, 4, 5, 7, 11, 13, 17} : Finset ℕ))
    (f : ℕ → ℚ) (hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d)
    (cutoff : ℕ) (positive : 0 < cutoff) (upper : cutoff ≤ 40) :
    (∑ d ∈ R, f d) ≤ (R.card : ℚ) / cutoff +
      ∑ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Finset ℕ), max (f d - 1 / cutoff) 0 := by
  let small : Finset ℕ := {6, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39}
  have term (d : ℕ) (hd : d ∈ R) :
      f d ≤ 1 / cutoff + (if d ∈ small then max (f d - 1 / cutoff) 0 else 0) := by
    have hd3 := lower d hd
    have hout := outside d hd
    rcases lt_or_ge d 40 with h | h
    · have hs : d ∈ small := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hout
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_pos hs]
      exact (sub_le_iff_le_add').mp (le_max_left (f d - 1 / cutoff) 0)
    · have hs : d ∉ small := by
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [if_neg hs, add_zero]
      exact (hf d hd).trans (one_div_le_one_div_of_le (by exact_mod_cast positive)
        (by exact_mod_cast upper.trans h))
  have extra : (∑ d ∈ R, if d ∈ small then max (f d - 1 / cutoff) 0 else 0) ≤
      ∑ d ∈ small, max (f d - 1 / cutoff) 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ _
      exact le_max_right _ _
  calc
    _ ≤ ∑ d ∈ R, (1 / cutoff + (if d ∈ small then max (f d - 1 / cutoff) 0 else 0)) :=
      Finset.sum_le_sum term
    _ = (R.card : ℚ) / cutoff + (∑ d ∈ R, if d ∈ small then max (f d - 1 / cutoff) 0 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ _ := by simpa only [small] using add_le_add (le_refl ((R.card : ℚ) / cutoff)) extra


set_option maxHeartbeats 2000000 in
theorem twelve_coset_union_bound_of_small_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 12)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ)) :
    ((s.biUnion (fun d => Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) ≤
      (1329 / 1330) * (Nat.card G : ℚ) := by
  classical
  let T : Finset ℕ := {3, 4, 5, 7, 11, 13, 17}
  let A := s ∩ T
  let R := s \ T
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  let U := A.biUnion B
  let Q : ℚ := Nat.card G
  let C (d : ℕ) := A.filter (fun p => p = 3 ∨ p = 4 ∨ Nat.Coprime p d)
  let f (d : ℕ) : ℚ := (∏ p ∈ C d, (1 - (1 : ℚ) / p)) / d
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hAs : A ⊆ s := Finset.inter_subset_left
  have hAT : A ⊆ T := Finset.inter_subset_right
  have hRs : R ⊆ s := Finset.sdiff_subset
  have hRlow : ∀ d ∈ R, 3 ≤ d := fun d hd => hl d (hRs hd)
  have hRout : ∀ d ∈ R, d ∉ T := fun _ hd => (Finset.mem_sdiff.mp hd).2
  have hcard : (R.card : ℚ) ≤ 12 - (A.card : ℚ) := by
    have hpart := Finset.card_inter_add_card_sdiff s T
    have hn : A.card + R.card ≤ 12 := by
      change (s ∩ T).card + (s \ T).card ≤ 12
      rw [hpart]
      exact hc
    have hq : (A.card : ℚ) + (R.card : ℚ) ≤ 12 := by exact_mod_cast hn
    linarith
  have pairT : (T : Set ℕ).Pairwise fun d e => d.Coprime e := by
    change ∀ d ∈ T, ∀ e ∈ T, d ≠ e → d.Coprime e
    decide
  have pairA : (A : Set ℕ).Pairwise fun d e => d.Coprime e :=
    fun _ hd _ he hne => pairT (hAT hd) (hAT he) hne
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
      by_cases ht : d ∈ T
      · exact Or.inl ⟨d, Finset.mem_inter.mpr ⟨hd, ht⟩, hg⟩
      · exact Or.inr ⟨d, Finset.mem_sdiff.mpr ⟨hd, ht⟩, hg⟩
  have residual (d : ℕ) (hd : d ∈ R) : ((B d \ U).card : ℚ) ≤ Q * f d := by
    have hCA : C d ⊆ A := Finset.filter_subset _ _
    have pairC : (C d : Set ℕ).Pairwise fun p q => p.Coprime q :=
      fun _ hp _ hq hne => pairA (hCA hp) (hCA hq) hne
    have full (p : ℕ) (hp : p ∈ C d) :
        (Nat.card {g : G // g * (a p)⁻¹ ∈ K p ∧ g * (a d)⁻¹ ∈ K d} : ℚ) =
          (Nat.card G : ℚ) / ((p * (K d).index : ℕ) : ℚ) := by
      have hps := hAs (hCA hp)
      obtain ⟨_, good⟩ := Finset.mem_filter.mp hp
      rcases good with rfl | rfl | cop
      · have hd3 : d ≠ 3 := by
          intro he
          have ho := hRout d hd
          subst d
          exact ho (by simp [T])
        have h := uniform_three hps d (hRs hd) hd3
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi d (hRs hd)] using h
      · have hd4 : d ≠ 4 := by
          intro he
          have ho := hRout d hd
          subst d
          exact ho (by simp [T])
        have h := uniform_four hps d (hRs hd) hd4
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi d (hRs hd)] using h
      · have cop' : (K p).index.Coprime (K d).index := by
          rw [hi p hps, hi d (hRs hd)]
          exact cop
        have h := right_coset_inter_card_ratio (K p) (K d) cop' (a p) (a d)
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_and,
          hi p hps] using h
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
  have bound : ((s.biUnion B).card : ℚ) ≤
      Q * ((1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + ∑ d ∈ R, f d) := by
    rw [mul_add, ← hU]
    linarith
  have hf : ∀ d ∈ R, f d ≤ (1 : ℚ) / d := by
    intro d hd
    have product : (∏ p ∈ C d, (1 - (1 : ℚ) / p)) ≤ 1 := by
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
  let cutoff : ℕ := if 3 ∈ A then (if 4 ∈ A then 40 else 34) else (if 4 ∈ A then 30 else 24)
  have positive : 0 < cutoff := by dsimp [cutoff]; split_ifs <;> decide
  have upper : cutoff ≤ 40 := by dsimp [cutoff]; split_ifs <;> decide
  have remaining := sum_remaining_twelve_cost_le R hRlow hRout f hf cutoff positive upper
  have numeric := twelve_joint_anchor_numeric_bound A hAT cutoff rfl
  have hdiv : (R.card : ℚ) / cutoff ≤ (12 - (A.card : ℚ)) / cutoff :=
    div_le_div_of_nonneg_right hcard (Nat.cast_nonneg cutoff)
  have total : (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + ∑ d ∈ R, f d ≤ 1329 / 1330 := by
    change (1 - ∏ d ∈ A, (1 - (1 : ℚ) / d)) + (12 - (A.card : ℚ)) / cutoff +
      (∑ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Finset ℕ), max (f d - 1 / cutoff) 0)
      ≤ 1329 / 1330 at numeric
    linarith
  exact bound.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left total hQ)

theorem twelve_cosets_do_not_cover_of_small_overlap {G : Type*} [Group G] [Fintype G]
    (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 12)
    (K : ℕ → Subgroup G) (a : ℕ → G) (hi : ∀ d ∈ s, (K d).index = d)
    (uniform_three : 3 ∈ s → ∀ d ∈ s, d ≠ 3 →
      (((Finset.univ.filter (fun g : G => g * (a 3)⁻¹ ∈ K 3)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((3 * d : ℕ) : ℚ))
    (uniform_four : 4 ∈ s → ∀ d ∈ s, d ≠ 4 →
      (((Finset.univ.filter (fun g : G => g * (a 4)⁻¹ ∈ K 4)) ∩
        (Finset.univ.filter (fun g : G => g * (a d)⁻¹ ∈ K d))).card : ℚ) =
        (Nat.card G : ℚ) / ((4 * d : ℕ) : ℚ)) :
    ∃ g : G, ∀ d ∈ s, g * (a d)⁻¹ ∉ K d := by
  classical
  let B (d : ℕ) : Finset G := Finset.univ.filter (fun g => g * (a d)⁻¹ ∈ K d)
  have bound := twelve_coset_union_bound_of_small_overlap s hl hc K a hi uniform_three uniform_four
  have pos : (0 : ℚ) < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hlt : ((s.biUnion B).card : ℚ) < (Nat.card G : ℚ) := by
    change ((s.biUnion B).card : ℚ) ≤ (1329 / 1330) * (Nat.card G : ℚ) at bound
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

theorem generator_avoiding_subgroup {G : Type*} [Group G]
    (N M : Subgroup G) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) (hM : M ≠ ⊤) :
    ∃ g : G, N ⊔ Subgroup.zpowers g = ⊤ ∧ g ∉ M := by
  classical
  by_cases hxM : x ∈ M
  · have hn : ¬ N ≤ M := by
      intro h
      apply hM
      apply top_unique
      rw [← hx]
      exact sup_le h (Subgroup.zpowers_le.mpr hxM)
    obtain ⟨z, hzN, hzM⟩ := Set.not_subset.mp hn
    refine ⟨z * x, ?_, ?_⟩
    · have hxmem : x ∈ N ⊔ Subgroup.zpowers (z * x) := by
        have h₁ : z⁻¹ ∈ N ⊔ Subgroup.zpowers (z * x) :=
          (show N ≤ N ⊔ Subgroup.zpowers (z * x) from le_sup_left) (N.inv_mem hzN)
        have h₂ : z * x ∈ N ⊔ Subgroup.zpowers (z * x) :=
          (show Subgroup.zpowers (z * x) ≤ N ⊔ Subgroup.zpowers (z * x) from le_sup_right)
            (Subgroup.mem_zpowers _)
        simpa [mul_assoc] using (N ⊔ Subgroup.zpowers (z * x)).mul_mem h₁ h₂
      apply top_unique
      rw [← hx]
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
    · intro h
      apply hzM
      simpa [mul_assoc] using M.mul_mem h (M.inv_mem hxM)
  · exact ⟨x, hx, hxM⟩

/-- One exceptional non-normal maximal overgroup can be avoided by changing a quotient generator. -/
theorem relative_cyclic_of_normal_maximals_except {G : Type*} [Group G] [Finite G]
    (H M : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (normal : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K ≠ M → K.Normal) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ≠ M}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K =>
    normal K.val K.property.1 K.property.2.1 K.property.2.2
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  have finish (g : G) (hg : N ⊔ Subgroup.zpowers g = ⊤)
      (avoid : M ≠ ⊤ → g ∉ M) : H ⊔ Subgroup.zpowers g = ⊤ := by
    rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
    · exact h
    · have hHK : H ≤ K := le_sup_left.trans hle
      have hgK : g ∈ K := hle
        ((show Subgroup.zpowers g ≤ H ⊔ Subgroup.zpowers g from le_sup_right)
          (Subgroup.mem_zpowers g))
      have hKM : K ≠ M := by
        rintro rfl
        exact avoid hK.ne_top hgK
      have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKM⟩
      have htop : ⊤ ≤ K := by
        rw [← hg]
        exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
      exact False.elim (hK.ne_top (top_unique htop))
  by_cases hM : M = ⊤
  · exact ⟨x, finish x hx (by simp [hM])⟩
  · obtain ⟨g, hg, avoid⟩ := generator_avoiding_subgroup N M x hx hM
    exact ⟨g, finish g hg (fun _ => avoid)⟩

theorem relative_cyclic_of_at_most_one_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (one : ∀ K L : Subgroup G, IsCoatom K → IsCoatom L → H ≤ K → H ≤ L →
      ¬ K.Normal → ¬ L.Normal → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  by_cases hex : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal
  · obtain ⟨M, hM, hHM, hMn⟩ := hex
    apply relative_cyclic_of_normal_maximals_except H M unique
    intro K hK hHK hKM
    by_contra hKn
    exact hKM (one K M hK hM hHK hHM hKn hMn)
  · apply relative_cyclic_of_normal_maximals_except H ⊤ unique
    intro K hK hHK _
    by_contra hKn
    exact hex ⟨K, hK, hHK, hKn⟩

theorem relative_cyclic_of_nilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  apply relative_cyclic_of_normal_maximals_except H ⊤ unique
  intro K hK _ _
  exact ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 rfl rfl).mp inferInstance K hK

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

theorem reciprocal_sum_le_four (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 4) :
    (∑ d ∈ s, (1 : ℚ) / d) ≤ 19 / 20 := by
  have term (d : ℕ) (hd : 3 ≤ d) :
      (1 : ℚ) / d ≤ 1 / 6 + (if d = 3 then 1 / 6 else 0) +
        (if d = 4 then 1 / 12 else 0) + (if d = 5 then 1 / 30 else 0) := by
    rcases lt_or_ge d 6 with h | h
    · interval_cases d <;> norm_num
    · have hq : (6 : ℚ) ≤ d := by exact_mod_cast h
      simp only [if_neg (show d ≠ 3 by omega), if_neg (show d ≠ 4 by omega),
        if_neg (show d ≠ 5 by omega), add_zero]
      exact one_div_le_one_div_of_le (by norm_num) hq
  have hcq : (s.card : ℚ) ≤ 4 := by exact_mod_cast hc
  calc
    _ ≤ ∑ d ∈ s, (1 / 6 + (if d = 3 then 1 / 6 else 0) +
        (if d = 4 then 1 / 12 else 0) + (if d = 5 then 1 / 30 else 0) : ℚ) :=
      Finset.sum_le_sum (fun d hd => term d (hl d hd))
    _ = (s.card : ℚ) / 6 + (if 3 ∈ s then 1 / 6 else 0) +
        (if 4 ∈ s then 1 / 12 else 0) + (if 5 ∈ s then 1 / 30 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ 4 / 6 + 1 / 6 + 1 / 12 + 1 / 30 := by split_ifs <;> linarith
    _ = 19 / 20 := by norm_num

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

/-- Under the order-uniqueness hypothesis, four non-normal maximal overgroups still suffice. -/
theorem relative_cyclic_of_at_most_four_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 4) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 4 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  have inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)) := by
    intro K hK L hL h
    exact index_injective_over H unique ((mem K).mp hK).2.1 ((mem L).mp hL).2.1 h
  have lower : ∀ d ∈ S.image (fun M => M.index), 3 ≤ d := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    exact three_le_index_of_nonnormal M ((mem M).mp hM).2.2
  have bound : (∑ M ∈ S, (1 : ℚ) / M.index) ≤ 19 / 20 := by
    have h := reciprocal_sum_le_four (S.image (fun M => M.index)) lower
      (Finset.card_image_le.trans hcard)
    rwa [Finset.sum_image inj] at h
  apply relative_cyclic_of_small_exceptional_sum H S unique
    (fun M hM => ((mem M).mp hM).1)
  · intro K hK hHK hKS
    by_contra hn
    exact hKS ((mem K).mpr ⟨hK, hHK, hn⟩)
  · linarith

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

theorem exists_lift_avoiding_seven {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Finset (Subgroup G))
    (maximal : ∀ M ∈ S, IsCoatom M)
    (inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)))
    (lower : ∀ M ∈ S, 3 ≤ M.index) (few : S.card ≤ 7)
    (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : N, ∀ M ∈ S, (z : G) * x ∉ M := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let A := S.filter (fun M => ∃ z : N, (z : G) * x ∈ M)
  let D := A.image (fun M => M.index)
  have hcard : D.card ≤ 7 :=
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
  obtain ⟨z, hz⟩ := CosetCover.seven_cosets_do_not_cover D hl hcard P b
    (fun d hd => (hp d hd).1)
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)

/-- The order-uniqueness conjecture holds with at most seven non-normal maximal overgroups. -/
theorem relative_cyclic_of_at_most_seven_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 7) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 7 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  have inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)) := by
    intro K hK L hL h
    exact index_injective_over H unique ((mem K).mp hK).2.1 ((mem L).mp hL).2.1 h
  have lower : ∀ M ∈ S, 3 ≤ M.index := fun M hM =>
    three_le_index_of_nonnormal M ((mem M).mp hM).2.2
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_seven N S (fun M hM => ((mem M).mp hM).1)
    inj lower hcard x hx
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


/-- The five-overgroup corollary of the seven-overgroup theorem. -/
theorem relative_cyclic_of_at_most_five_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 5) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_seven_nonnormal H unique (few.trans (by decide))


/-- The six-overgroup corollary of the seven-overgroup theorem. -/
theorem relative_cyclic_of_at_most_six_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 6) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_seven_nonnormal H unique (few.trans (by decide))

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


set_option maxHeartbeats 1000000 in
theorem exists_lift_avoiding_eight {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    (few : S.card ≤ 8) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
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
  have hcard : D.card ≤ 8 :=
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
  obtain ⟨z, hz⟩ := CosetCover.eight_cosets_do_not_cover_of_three_overlap D hl hcard P b
    (fun d hd => (hp d hd).1) uniform
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)


/-- The full eight-exception case, using the index-three and index-four structural overlaps. -/
theorem relative_cyclic_of_at_most_eight_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 8) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 8 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_eight H N hHN unique S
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




set_option maxHeartbeats 1000000 in
theorem exists_lift_avoiding_nine {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    (few : S.card ≤ 9) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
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
  have hcard : D.card ≤ 9 :=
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
  obtain ⟨z, hz⟩ := CosetCover.nine_cosets_do_not_cover_of_three_overlap D hl hcard P b
    (fun d hd => (hp d hd).1) uniform
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)


/-- The full nine-exception case, using the index-three and index-four structural overlaps. -/
theorem relative_cyclic_of_at_most_nine_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 9) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 9 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_nine H N hHN unique S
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

set_option maxHeartbeats 1000000 in
theorem exists_lift_avoiding_twelve {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K J : Subgroup G, H ≤ K → H ≤ J → Nat.card K = Nat.card J → K = J)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    (few : S.card ≤ 12) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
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
  have hcard : D.card ≤ 12 :=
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
  obtain ⟨z, hz⟩ := CosetCover.twelve_cosets_do_not_cover_of_small_overlap D hl hcard P b
    (fun d hd => (hp d hd).1) uniform uniform_four
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)


/-- The full twelve-exception case, using the index-three and index-four structural overlaps. -/
theorem relative_cyclic_of_at_most_twelve_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 12) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 12 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K => by
    by_contra hn
    exact K.property.2.2 ((mem K.val).mpr ⟨K.property.1, K.property.2.1, hn⟩)
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_twelve H N hHN unique S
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






/-- Exactly thirteen non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    bad.card = 13 → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- At least fourteen non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    14 ≤ bad.card → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro thirteen fourteen G _ _ H hH unique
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
    by_cases few : bad.card ≤ 12
    · apply relative_cyclic_of_at_most_twelve_nonnormal H unique
      simpa [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
    · by_cases exact_thirteen : bad.card = 13
      · exact thirteen G H hH unique exact_thirteen hge
      · exact fourteen G H hH unique (by change 14 ≤ bad.card; omega) hge

end OMA.R_mo_206188_R1_H2_R1
