import OMAStatements.S_mo_136499
import Mathlib

namespace OMA.X_mo_136499
open Equiv Finset

theorem exists_sub_map {β γ : Type*} (g : β → γ) :
    ∀ (s : Multiset β) (m : Multiset γ), m ≤ s.map g → ∃ t ≤ s, t.map g = m := by
  classical
  intro s
  induction s using Multiset.induction_on with
  | empty => intro m hm; exact ⟨0, le_rfl, by simp at hm; simp [hm]⟩
  | cons b s ih =>
    intro m hm
    rw [Multiset.map_cons] at hm
    by_cases hb : g b ∈ m
    · have hm' : m.erase (g b) ≤ s.map g := by
        have := Multiset.erase_le_erase (g b) hm
        rwa [Multiset.erase_cons_head] at this
      obtain ⟨t, ht, htm⟩ := ih _ hm'
      refine ⟨b ::ₘ t, Multiset.cons_le_cons b ht, ?_⟩
      rw [Multiset.map_cons, htm, Multiset.cons_erase hb]
    · have hm' : m ≤ s.map g := (Multiset.le_cons_of_notMem hb).mp hm
      obtain ⟨t, ht, htm⟩ := ih _ hm'
      exact ⟨t, ht.trans (Multiset.le_cons_self s b), htm⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem forward (σ : Perm α) (a : Finset α) (ha : a.image σ = a) :
    ∃ m ≤ σ.cycleType + Multiset.replicate (Fintype.card α - (Finset.card σ.support)) 1, m.sum = (Finset.card a) := by
  have hmaps : ∀ x ∈ a, σ x ∈ a := fun x hx => ha ▸ mem_image_of_mem σ hx
  have hpow : ∀ x ∈ a, ∀ i : ℕ, (σ ^ i) x ∈ a := by
    intro x hx i
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hmaps _ ih
  set T := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ a) with hT
  have claim1 : a.filter (· ∈ σ.support) = T.biUnion Perm.support := by
    ext x
    simp only [mem_filter, mem_biUnion, hT]
    constructor
    · rintro ⟨hxa, hxs⟩
      refine ⟨σ.cycleOf x, ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨hsc, _⟩ := Perm.mem_support_cycleOf_iff.mp hy
        obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
        rw [← hi]; exact hpow x hxa i
      · exact Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl _ _, hxs⟩
    · rintro ⟨c, ⟨hc, hca⟩, hxc⟩
      exact ⟨hca hxc, Perm.mem_cycleFactorsFinset_support_le hc hxc⟩
  have claim2 : (Finset.card (T.biUnion Perm.support)) = ∑ c ∈ T, (Finset.card c.support) := by
    apply card_biUnion
    intro c hc d hd hcd
    have hc' := (mem_filter.mp hc).1
    have hd' := (mem_filter.mp hd).1
    exact (Perm.cycleFactorsFinset_pairwise_disjoint σ hc' hd' hcd).disjoint_support
  have claim3 : (Finset.card (a.filter (· ∉ σ.support))) ≤ Fintype.card α - (Finset.card σ.support) := by
    rw [← card_compl]
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx
    simpa using hx.2
  refine ⟨T.val.map (Finset.card ∘ Perm.support) +
    Multiset.replicate (Finset.card (a.filter (· ∉ σ.support))) 1, ?_, ?_⟩
  · apply add_le_add
    · rw [Perm.cycleType_def]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    · exact (Multiset.replicate_le_replicate 1).mpr claim3
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : (T.val.map (Finset.card ∘ Perm.support)).sum = ∑ c ∈ T, (Finset.card c.support) := rfl
    rw [this, ← claim2, ← claim1]
    exact card_filter_add_card_filter_not _


theorem backward (σ : Perm α) (m : Multiset ℕ)
    (hm : m ≤ σ.cycleType + Multiset.replicate (Fintype.card α - (Finset.card σ.support)) 1) :
    ∃ a : Finset α, a.image σ = a ∧ (Finset.card a) = m.sum := by
  set F := Fintype.card α - (Finset.card σ.support)
  have hcT : σ.cycleType.filter (fun k => 2 ≤ k) = σ.cycleType :=
    Multiset.filter_eq_self.mpr (fun k hk => Perm.two_le_of_mem_cycleType hk)
  have hR : (Multiset.replicate F 1).filter (fun k => 2 ≤ k) = 0 :=
    Multiset.filter_eq_nil.mpr (fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; omega)
  have hcT' : σ.cycleType.filter (fun k => ¬ 2 ≤ k) = 0 :=
    Multiset.filter_eq_nil.mpr (fun k hk => by have := Perm.two_le_of_mem_cycleType hk; omega)
  have hR' : (Multiset.replicate F 1).filter (fun k => ¬ 2 ≤ k) = Multiset.replicate F 1 :=
    Multiset.filter_eq_self.mpr (fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; omega)
  have hm1 : m.filter (fun k => 2 ≤ k) ≤ σ.cycleType := by
    have := Multiset.filter_le_filter (fun k => 2 ≤ k) hm
    rwa [Multiset.filter_add, hcT, hR, add_zero] at this
  have hm2 : m.filter (fun k => ¬ 2 ≤ k) ≤ Multiset.replicate F 1 := by
    have := Multiset.filter_le_filter (fun k => ¬ 2 ≤ k) hm
    rwa [Multiset.filter_add, hcT', hR', zero_add] at this
  obtain ⟨j, hjF, hj⟩ := Multiset.le_replicate_iff.mp hm2
  rw [Perm.cycleType_def] at hm1
  obtain ⟨t, ht, htm⟩ := exists_sub_map _ _ _ hm1
  set T : Finset (Perm α) := ⟨t, Multiset.nodup_of_le ht σ.cycleFactorsFinset.nodup⟩
  have hTsub : ∀ c ∈ T, c ∈ σ.cycleFactorsFinset := fun c hc => Multiset.mem_of_le ht hc
  have hFc : j ≤ (Finset.card σ.supportᶜ) := by rw [card_compl]; exact hjF
  obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq hFc
  refine ⟨T.biUnion Perm.support ∪ B, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
        apply mem_union_left
        refine mem_biUnion.mpr ⟨c, hc, ?_⟩
        have := (Perm.mem_cycleFactorsFinset_iff.mp (hTsub c hc)).2 x hxc
        rw [← this]
        exact Perm.apply_mem_support.mpr hxc
      · apply mem_union_right
        have : σ x = x := Perm.notMem_support.mp (mem_compl.mp (hB hx))
        rw [this]; exact hx
    · rw [card_image_of_injective _ σ.injective]
  · have hdisj : Disjoint (T.biUnion Perm.support) B := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      exact mem_compl.mp (hB hxB) (Perm.mem_cycleFactorsFinset_support_le (hTsub c hc) hxc)
    rw [card_union_of_disjoint hdisj, hBcard]
    have h2 : (Finset.card (T.biUnion Perm.support)) = ∑ c ∈ T, (Finset.card c.support) := by
      apply card_biUnion
      intro c hc d hd hcd
      exact (Perm.cycleFactorsFinset_pairwise_disjoint σ (hTsub c hc) (hTsub d hd) hcd).disjoint_support
    rw [h2]
    have h3 : (∑ c ∈ T, (Finset.card c.support)) = (t.map (Finset.card ∘ Perm.support)).sum := rfl
    have hsplit : m.sum = (m.filter (fun k => 2 ≤ k)).sum + (m.filter (fun k => ¬ 2 ≤ k)).sum := by
      rw [← Multiset.sum_add, Multiset.filter_add_not]
    rw [h3, htm, hsplit, hj, Multiset.sum_replicate, smul_eq_mul, mul_one]


open OMA.S_mo_136499

def Pm {n : ℕ} (σ : Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (n - (Finset.card σ.support)) 1

theorem supp_le {n : ℕ} (σ : Perm (Fin n)) : (Finset.card σ.support) ≤ n := by
  simpa using card_le_univ σ.support

def P {n : ℕ} (σ : Perm (Fin n)) : Nat.Partition n where
  parts := Pm σ
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · have := Perm.two_le_of_mem_cycleType h; omega
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  parts_sum := by
    simp only [Pm, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Perm.sum_cycleType]
    have := supp_le σ; omega

theorem inv_iff {n : ℕ} (σ : Perm (Fin n)) (c : ℕ) :
    (∃ a : Finset (Fin n), a.image σ = a ∧ (Finset.card a) = c) ↔ ∃ m ≤ (P σ).parts, m.sum = c := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have := forward σ a ha
    simpa [Fintype.card_fin, P, Pm] using this
  · rintro ⟨m, hm, rfl⟩
    have hm' : m ≤ σ.cycleType + Multiset.replicate (Fintype.card (Fin n) - (Finset.card σ.support)) 1 := by
      simpa [Fintype.card_fin, P, Pm] using hm
    exact backward σ m hm'

theorem share_iff {n : ℕ} (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (P σ) (P τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hn, hab⟩
    obtain ⟨m1, hm1, hs1⟩ := (inv_iff σ (Finset.card a)).mp ⟨a, ha, rfl⟩
    obtain ⟨m2, hm2, hs2⟩ := (inv_iff τ (Finset.card b)).mp ⟨b, hb, rfl⟩
    exact ⟨m1, m2, hm1, hm2, by omega, by omega, by omega⟩
  · rintro ⟨m1, m2, hm1, hm2, h0, hn, h12⟩
    obtain ⟨a, ha, hac⟩ := (inv_iff σ m1.sum).mpr ⟨m1, hm1, rfl⟩
    obtain ⟨b, hb, hbc⟩ := (inv_iff τ m2.sum).mpr ⟨m2, hm2, rfl⟩
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

theorem ones {n : ℕ} (p : Nat.Partition n) :
    p.parts.filter (fun k => ¬ 2 ≤ k) = Multiset.replicate (p.parts.count 1) 1 := by
  rw [← Multiset.filter_eq']
  apply Multiset.filter_congr
  intro k hk
  have := p.parts_pos hk
  omega

theorem split_sum {n : ℕ} (p : Nat.Partition n) :
    (p.parts.filter (fun k => 2 ≤ k)).sum + p.parts.count 1 = n := by
  have h := p.parts_sum
  rw [← Multiset.filter_add_not (fun k => 2 ≤ k) p.parts, Multiset.sum_add, ones,
    Multiset.sum_replicate, smul_eq_mul, mul_one] at h
  exact h

theorem P_eq_iff {n : ℕ} (σ : Perm (Fin n)) (p : Nat.Partition n) :
    P σ = p ↔ σ.cycleType = p.parts.filter (fun k => 2 ≤ k) := by
  have hcT : σ.cycleType.filter (fun k => 2 ≤ k) = σ.cycleType :=
    Multiset.filter_eq_self.mpr (fun k hk => Perm.two_le_of_mem_cycleType hk)
  have hR : ∀ F, (Multiset.replicate F 1).filter (fun k => 2 ≤ k) = 0 := fun F =>
    Multiset.filter_eq_nil.mpr (fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; omega)
  constructor
  · rintro rfl
    simp only [P, Pm, Multiset.filter_add, hcT, hR, add_zero]
  · intro h
    apply Nat.Partition.ext
    show Pm σ = p.parts
    have hs := split_sum p
    have h2 : (Finset.card σ.support) = (p.parts.filter (fun k => 2 ≤ k)).sum := by
      rw [← Perm.sum_cycleType, h]
    rw [Pm, h, h2]
    have e : n - (p.parts.filter (fun k => 2 ≤ k)).sum = p.parts.count 1 := by omega
    rw [e]
    conv_rhs => rw [← Multiset.filter_add_not (fun k => 2 ≤ k) p.parts, ones]

noncomputable def z {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial

theorem z_eq {n : ℕ} (p : Nat.Partition n) :
    z p = (n - (p.parts.filter (fun k => 2 ≤ k)).sum).factorial *
      (p.parts.filter (fun k => 2 ≤ k)).prod *
      ∏ k ∈ (p.parts.filter (fun k => 2 ≤ k)).toFinset,
        ((p.parts.filter (fun k => 2 ≤ k)).count k).factorial := by
  set m := p.parts.filter (fun k => 2 ≤ k) with hm
  have hn : n - m.sum = p.parts.count 1 := by
    have := split_sum p; rw [← hm] at this; omega
  rw [hn]
  unfold z
  rw [← Finset.prod_filter_mul_prod_filter_not p.parts.toFinset (fun k => 2 ≤ k)]
  have hA : ∏ k ∈ p.parts.toFinset.filter (fun k => 2 ≤ k),
      k ^ p.parts.count k * (p.parts.count k).factorial =
      m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial := by
    rw [← Multiset.toFinset_filter, ← hm, Finset.prod_mul_distrib, Finset.prod_multiset_count m]
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      rw [hm, Multiset.count_filter_of_pos]
      exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hk)).2
    · apply Finset.prod_congr rfl
      intro k hk
      rw [hm, Multiset.count_filter_of_pos]
      exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hk)).2
  have hB : ∏ k ∈ p.parts.toFinset.filter (fun k => ¬ 2 ≤ k),
      k ^ p.parts.count k * (p.parts.count k).factorial = (p.parts.count 1).factorial := by
    rw [Finset.prod_subset (s₂ := {1})]
    · simp
    · intro k hk
      have := (Finset.mem_filter.mp hk)
      have hpos := p.parts_pos (Multiset.mem_toFinset.mp this.1)
      simp only [Finset.mem_singleton]; omega
    · intro k hk hk'
      simp only [Finset.mem_singleton] at hk
      subst hk
      have : (1:ℕ) ∉ p.parts.toFinset := by
        intro h1; exact hk' (Finset.mem_filter.mpr ⟨h1, by norm_num⟩)
      rw [Multiset.count_eq_zero.mpr (fun h => this (Multiset.mem_toFinset.mpr h))]
      simp
  rw [hA, hB]
  ring

theorem count_mul {n : ℕ} (p : Nat.Partition n) :
    (Finset.card ({σ | P σ = p} : Finset (Perm (Fin n)))) * z p = n.factorial := by
  have hfilt : ({σ | P σ = p} : Finset (Perm (Fin n))) =
      ({σ | σ.cycleType = p.parts.filter (fun k => 2 ≤ k)} : Finset (Perm (Fin n))) := by
    apply Finset.filter_congr
    intro σ _
    exact P_eq_iff σ p
  rw [hfilt, z_eq]
  have := Perm.card_of_cycleType_mul_eq (Fin n) (p.parts.filter (fun k => 2 ≤ k))
  rw [Fintype.card_fin] at this
  rw [this, if_pos]
  refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
  have := split_sum p; omega


theorem N_eq {n : ℕ} (p : Nat.Partition n) :
    ((Finset.card ({σ | P σ = p} : Finset (Perm (Fin n)))) : ℚ) = n.factorial * cycleTypeWeight p := by
  have h := count_mul p
  have hz : (z p : ℚ) ≠ 0 := by
    intro h0
    have : z p = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at h
    exact (Nat.factorial_pos n).ne' h.symm
  have hw : cycleTypeWeight p = 1 / (z p : ℚ) := rfl
  rw [hw, ← h]
  push_cast
  field_simp

theorem sum_P {n : ℕ} (h : Nat.Partition n → ℚ) :
    ∑ σ : Perm (Fin n), h (P σ) =
      ∑ p : Nat.Partition n, ((Finset.card ({σ | P σ = p} : Finset (Perm (Fin n)))) : ℚ) * h p := by
  rw [← Fintype.sum_fiberwise' P h]
  apply Fintype.sum_congr
  intro p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]

end OMA.X_mo_136499

open OMA.X_mo_136499 OMA.S_mo_136499 in
theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n _
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp_rw [share_iff]
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), (if ¬ ShareSubsum (P σ) (P τ) then (1:ℚ) else 0)) =
      ∑ q : Nat.Partition n, ((Finset.card ({τ | P τ = q} : Finset (Equiv.Perm (Fin n)))) : ℚ) *
        (if ¬ ShareSubsum (P σ) q then (1:ℚ) else 0) :=
    fun σ => sum_P (fun q => if ¬ ShareSubsum (P σ) q then (1:ℚ) else 0)
  simp_rw [h1]
  rw [sum_P (fun p => ∑ q : Nat.Partition n, ((Finset.card ({τ | P τ = q} : Finset (Equiv.Perm (Fin n)))) : ℚ) *
        (if ¬ ShareSubsum p q then (1:ℚ) else 0))]
  simp_rw [N_eq]
  unfold partitionProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  split_ifs with hs
  · simp
  · field_simp
