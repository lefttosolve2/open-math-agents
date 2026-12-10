import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity with six non-normal maximal overgroups

Reduction of mo-206188.R1.H2. Credit: @istamenkovic.

Intersect the normal maximal overgroups of H to obtain a normal subgroup N containing H.
Order uniqueness makes G/N cyclic. Every nonempty set of bad generator lifts is a coset
in N, with the index of the corresponding maximal overgroup. Those indices are distinct
and at least three.

The lemmas prove that up to six cosets with distinct indices at least three cover at most
29/30 of a finite group. A forest of coprime-index pairs allows their intersections to be
subtracted from the union bound. The chosen pairs are (3,4), (3,5), (5,6), (3,7), (3,8),
and (4,9), whenever both indices occur. The parent relation strictly decreases the index.
This proves relative cyclicity with at most six non-normal maximal overgroups, including
every finite nilpotent group.

The reciprocal-index criterion also handles arbitrary families whose reciprocal indices
sum to less than one. The remaining cases have reciprocal sum at least one: H1 isolates
exactly seven non-normal maximal overgroups, and H2 at least eight.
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

theorem exists_lift_avoiding_six {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Finset (Subgroup G))
    (maximal : ∀ M ∈ S, IsCoatom M)
    (inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)))
    (lower : ∀ M ∈ S, 3 ≤ M.index) (few : S.card ≤ 6)
    (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : N, ∀ M ∈ S, (z : G) * x ∉ M := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let A := S.filter (fun M => ∃ z : N, (z : G) * x ∈ M)
  let D := A.image (fun M => M.index)
  have hcard : D.card ≤ 6 :=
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
  obtain ⟨z, hz⟩ := CosetCover.six_cosets_do_not_cover D hl hcard P b
    (fun d hd => (hp d hd).1)
  refine ⟨z, ?_⟩
  intro M hM hmem
  have hMA : M ∈ A := Finset.mem_filter.mpr ⟨hM, z, hmem⟩
  have hd : M.index ∈ D := Finset.mem_image.mpr ⟨M, hMA, rfl⟩
  exact hz M.index hd (((hp M.index hd).2 M hMA rfl z).mp hmem)

/-- The order-uniqueness conjecture holds with at most six non-normal maximal overgroups. -/
theorem relative_cyclic_of_at_most_six_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 6) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 6 := by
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
  obtain ⟨z, avoid⟩ := exists_lift_avoiding_six N S (fun M hM => ((mem M).mp hM).1)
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


/-- The five-overgroup corollary of the six-overgroup theorem. -/
theorem relative_cyclic_of_at_most_five_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 5) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ :=
  relative_cyclic_of_at_most_six_nonnormal H unique (few.trans (by decide))


/-- Exactly seven non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    bad.card = 7 → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- At least eight non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    8 ≤ bad.card → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro seven eight G _ _ H hH unique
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
    by_cases few : bad.card ≤ 6
    · apply relative_cyclic_of_at_most_six_nonnormal H unique
      simpa [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
    · by_cases exact_seven : bad.card = 7
      · exact seven G H hH unique exact_seven hge
      · exact eight G H hH unique (by change 8 ≤ bad.card; omega) hge

end OMA.R_mo_206188_R1_H2_R1
