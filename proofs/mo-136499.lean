import OMAStatements.S_mo_136499
import Mathlib

/-!
# mo-136499: partial sums of partitions (two random permutations with no common invariant-set size)

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/136499

Proof. Write `ct σ` for the full cycle type of `σ` (cycle lengths, with a `1` for each
fixed point); it is a partition `partOf σ` of `n`.

* A finset `a` is `σ`-invariant iff it is closed under `σ`; then it is the union of the cycles
  of `σ` it contains together with the fixed points it contains, so its size is the sum of a
  sub-multiset of `ct σ`. Conversely each sub-multiset of `ct σ` is realised by a union of
  distinct cycles and fixed points. Hence `ShareFixedSize σ τ ↔ ShareSubsum (partOf σ) (partOf τ)`.
* The number of `σ` with `partOf σ = p` times `z_p = ∏ k ^ m_k * m_k !` is `n !`
  (Mathlib's `Equiv.Perm.card_of_cycleType_mul_eq`, after separating the parts equal to `1`).
* Summing over the fibres of `partOf` twice and dividing by `(n !) ^ 2` gives the identity.
-/

open Equiv Equiv.Perm
open scoped BigOperators

namespace OMA.P136499

open OMA.S_mo_136499

variable {n : ℕ}

/-- The full cycle type, with a `1` for each fixed point. -/
def ct (σ : Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (n - σ.support.card) 1

lemma supp_le (σ : Perm (Fin n)) : σ.support.card ≤ n := by
  simpa using σ.support.card_le_univ

lemma ct_sum (σ : Perm (Fin n)) : (ct σ).sum = n := by
  unfold ct
  rw [Multiset.sum_add, sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have := supp_le σ
  omega

/-- The cycle type as a partition of `n`. -/
def partOf (σ : Perm (Fin n)) : Nat.Partition n where
  parts := ct σ
  parts_pos := fun {i} hi => by
    rcases Multiset.mem_add.mp hi with h | h
    · exact lt_of_lt_of_le (by norm_num) (two_le_of_mem_cycleType h)
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  parts_sum := ct_sum σ

lemma inv_iff (σ : Perm (Fin n)) (a : Finset (Fin n)) :
    a.image σ = a ↔ ∀ x ∈ a, σ x ∈ a := by
  constructor
  · intro h x hx
    rw [← h]
    exact Finset.mem_image_of_mem _ hx
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact h x hx
    · rw [Finset.card_image_of_injective _ σ.injective]

lemma pow_mem {σ : Perm (Fin n)} {a : Finset (Fin n)} (h : ∀ x ∈ a, σ x ∈ a) (k : ℕ) :
    ∀ x ∈ a, (σ ^ k) x ∈ a := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', Perm.mul_apply]
    exact h _ (ih x hx)

lemma sub_of_inv (σ : Perm (Fin n)) (a : Finset (Fin n)) (h : ∀ x ∈ a, σ x ∈ a) :
    ∃ m : Multiset ℕ, m ≤ ct σ ∧ m.sum = a.card := by
  classical
  set C := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ a) with hC
  refine ⟨C.val.map (Finset.card ∘ support) +
    Multiset.replicate (a \ σ.support).card 1, ?_, ?_⟩
  · unfold ct
    apply add_le_add
    · rw [cycleType_def]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _))
    · rw [Multiset.replicate_le_replicate]
      have h1 : (a \ σ.support).card ≤ (σ.supportᶜ).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_compl.mpr hx.2
      rwa [Finset.card_compl, Fintype.card_fin] at h1
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have h1 : (C.val.map (Finset.card ∘ support)).sum =
        (C.biUnion fun c => c.support).card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro c hc d hd hcd
        exact (σ.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc).1
          (Finset.mem_filter.mp hd).1 hcd).disjoint_support
    have h2 : (C.biUnion fun c => c.support) = a ∩ σ.support := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter, hC, Finset.mem_filter]
      constructor
      · rintro ⟨c, ⟨hc, hca⟩, hx⟩
        exact ⟨hca hx, mem_cycleFactorsFinset_support_le hc hx⟩
      · rintro ⟨hxa, hxs⟩
        refine ⟨σ.cycleOf x, ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, ?_⟩, ?_⟩
        · intro y hy
          rw [mem_support_cycleOf_iff] at hy
          obtain ⟨i, -, rfl⟩ := hy.1.exists_pow_eq'
          exact pow_mem h i x hxa
        · rw [mem_support_cycleOf_iff]
          exact ⟨SameCycle.refl _ _, hxs⟩
    rw [h1, h2, Finset.card_inter_add_card_sdiff]

lemma exists_le_map {α β : Type*} [DecidableEq β] (f : α → β) (s : Multiset α) :
    ∀ m : Multiset β, m ≤ s.map f → ∃ t, t ≤ s ∧ t.map f = m := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m hm
    refine ⟨0, le_rfl, ?_⟩
    simp at hm
    simp [hm]
  | cons a s ih =>
    intro m hm
    rw [Multiset.map_cons] at hm
    by_cases h : f a ∈ m
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem h
      rw [Multiset.cons_le_cons_iff] at hm
      obtain ⟨t, ht, rfl⟩ := ih m' hm
      exact ⟨a ::ₘ t, (Multiset.cons_le_cons_iff a).mpr ht, by simp⟩
    · rw [Multiset.le_cons_of_notMem h] at hm
      obtain ⟨t, ht, rfl⟩ := ih m hm
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), rfl⟩

lemma inv_of_sub (σ : Perm (Fin n)) (m : Multiset ℕ) (hm : m ≤ ct σ) :
    ∃ a : Finset (Fin n), (∀ x ∈ a, σ x ∈ a) ∧ a.card = m.sum := by
  classical
  have h1 : m.filter (fun a => 2 ≤ a) ≤ σ.cycleType := by
    have := Multiset.filter_le_filter (fun a => 2 ≤ a) hm
    unfold ct at this
    rwa [Multiset.filter_add, (Multiset.filter_eq_self (s := σ.cycleType)).2 (fun _ => two_le_of_mem_cycleType),
      (Multiset.filter_eq_nil (s := Multiset.replicate (n - σ.support.card) 1)).2 (fun a h => by rw [Multiset.eq_of_mem_replicate h]; decide),
      add_zero] at this
  have h2 : m.filter (fun a => ¬ 2 ≤ a) ≤ Multiset.replicate (n - σ.support.card) 1 := by
    have := Multiset.filter_le_filter (fun a => ¬ 2 ≤ a) hm
    unfold ct at this
    rwa [Multiset.filter_add,
      (Multiset.filter_eq_nil (s := σ.cycleType)).2 (fun a h => not_not.mpr (two_le_of_mem_cycleType h)),
      (Multiset.filter_eq_self (s := Multiset.replicate (n - σ.support.card) 1)).2 (fun a h => by rw [Multiset.eq_of_mem_replicate h]; decide),
      zero_add] at this
  rw [cycleType_def] at h1
  obtain ⟨t, ht, htm⟩ := exists_le_map _ _ _ h1
  obtain ⟨j, hjle, hj⟩ := Multiset.le_replicate_iff.mp h2
  have hnd : t.Nodup := Multiset.nodup_of_le ht σ.cycleFactorsFinset.nodup
  set C : Finset (Perm (Fin n)) := ⟨t, hnd⟩ with hCdef
  have hCsub : ∀ c ∈ C, c ∈ σ.cycleFactorsFinset := fun c hc => Multiset.mem_of_le ht hc
  have hcard : (σ.supportᶜ).card = n - σ.support.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq (s := σ.supportᶜ) (n := j)
    (by rw [hcard]; exact hjle)
  have hU : ∀ x ∈ C.biUnion (fun c => c.support), x ∈ σ.support := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    exact mem_cycleFactorsFinset_support_le (hCsub c hc) hxc
  have hd : Disjoint (C.biUnion (fun c => c.support)) F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    exact (Finset.mem_compl.mp (hF hxF)) (hU x hx)
  have hb : (C.biUnion (fun c => c.support)).card = ∑ c ∈ C, c.support.card := by
    apply Finset.card_biUnion
    intro c hc d hd hcd
    exact (σ.cycleFactorsFinset_pairwise_disjoint (hCsub c hc) (hCsub d hd) hcd).disjoint_support
  have hs : ∑ c ∈ C, c.support.card = (m.filter (fun a => 2 ≤ a)).sum := by
    rw [← htm]; rfl
  refine ⟨C.biUnion (fun c => c.support) ∪ F, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      have := (mem_cycleFactorsFinset_iff.mp (hCsub c hc)).2 x hxc
      apply Finset.mem_union_left
      rw [← this]
      exact Finset.mem_biUnion.mpr ⟨c, hc, Perm.apply_mem_support.mpr hxc⟩
    · have : σ x = x := by simpa using hF hx
      rw [this]
      exact Finset.mem_union_right _ hx
  · rw [Finset.card_union_of_disjoint hd, hb, hFc, hs]
    conv_rhs => rw [← Multiset.filter_add_not (fun a => 2 ≤ a) m]
    rw [Multiset.sum_add, hj, Multiset.sum_replicate, smul_eq_mul, mul_one]

lemma share_iff (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (partOf σ) (partOf τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hlt, hab⟩
    obtain ⟨ma, hma, hsa⟩ := sub_of_inv σ a ((inv_iff σ a).mp ha)
    obtain ⟨mb, hmb, hsb⟩ := sub_of_inv τ b ((inv_iff τ b).mp hb)
    exact ⟨ma, mb, hma, hmb, by omega, by omega, by omega⟩
  · rintro ⟨ma, mb, hma, hmb, h0, hlt, hab⟩
    obtain ⟨a, ha, hsa⟩ := inv_of_sub σ ma hma
    obtain ⟨b, hb, hsb⟩ := inv_of_sub τ mb hmb
    exact ⟨a, b, (inv_iff σ a).mpr ha, (inv_iff τ b).mpr hb, by omega, by omega, by omega⟩

lemma parts_decomp (p : Nat.Partition n) :
    p.parts = p.parts.filter (fun a => 2 ≤ a) +
      Multiset.replicate (n - (p.parts.filter (fun a => 2 ≤ a)).sum) 1 := by
  have h := Multiset.filter_add_not (fun a => 2 ≤ a) p.parts
  have h1 : p.parts.filter (fun a => ¬ 2 ≤ a) =
      Multiset.replicate (p.parts.filter (fun a => ¬ 2 ≤ a)).card 1 := by
    rw [Multiset.eq_replicate_card]
    intro b hb
    have h3 := p.parts_pos (Multiset.mem_filter.mp hb).1
    have h4 := (Multiset.mem_filter.mp hb).2
    omega
  have h3 : (p.parts.filter (fun a => ¬ 2 ≤ a)).sum =
      (p.parts.filter (fun a => ¬ 2 ≤ a)).card := by
    conv_lhs => rw [h1]
    simp
  have h2 : (p.parts.filter (fun a => ¬ 2 ≤ a)).card =
      n - (p.parts.filter (fun a => 2 ≤ a)).sum := by
    have hs := congrArg Multiset.sum h
    rw [Multiset.sum_add, p.parts_sum, h3] at hs
    omega
  rw [← h2, ← h1]
  exact h.symm

lemma partOf_eq_iff (σ : Perm (Fin n)) (p : Nat.Partition n) :
    partOf σ = p ↔ σ.cycleType = p.parts.filter (fun a => 2 ≤ a) := by
  constructor
  · rintro rfl
    show σ.cycleType = (ct σ).filter (fun a => 2 ≤ a)
    unfold ct
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 (fun _ => two_le_of_mem_cycleType),
      Multiset.filter_eq_nil.2 (fun a h => by rw [Multiset.eq_of_mem_replicate h]; decide),
      add_zero]
  · intro h
    apply Nat.Partition.ext
    show ct σ = p.parts
    rw [parts_decomp p, ← h]
    unfold ct
    rw [sum_cycleType]

lemma z_eq (m : Multiset ℕ) (h1 : (1 : ℕ) ∉ m) (c : ℕ) :
    (∏ k ∈ (m + Multiset.replicate c 1).toFinset,
        k ^ (m + Multiset.replicate c 1).count k *
          ((m + Multiset.replicate c 1).count k).factorial)
      = c.factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial := by
  set P := m + Multiset.replicate c 1 with hP
  rw [Finset.prod_mul_distrib, ← Finset.prod_multiset_count]
  have hprod : P.prod = m.prod := by simp [hP]
  have hsub : P.toFinset ⊆ insert 1 m.toFinset := by
    intro k hk
    simp only [hP, Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_insert] at hk ⊢
    rcases hk with hk | hk
    · exact Or.inr hk
    · exact Or.inl (Multiset.eq_of_mem_replicate hk)
  have hc1 : P.count 1 = c := by simp [hP, Multiset.count_eq_zero_of_notMem h1]
  have hck : ∀ k ∈ m.toFinset, P.count k = m.count k := by
    intro k hk
    have hk1 : (1 : ℕ) ≠ k := by
      rintro rfl
      exact h1 (Multiset.mem_toFinset.mp hk)
    simp [hP, Multiset.count_replicate, hk1]
  rw [hprod, Finset.prod_subset hsub (fun k _ hk => by
      rw [Multiset.mem_toFinset] at hk
      rw [Multiset.count_eq_zero_of_notMem hk]; rfl),
    Finset.prod_insert (by simpa using h1), hc1,
    Finset.prod_congr rfl (fun k hk => by rw [hck k hk])]
  ring

/-- The centraliser order `z_p`. -/
def zz (p : Nat.Partition n) : ℕ :=
  ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial

lemma weight_eq (p : Nat.Partition n) : cycleTypeWeight p = 1 / (zz p : ℚ) := rfl

lemma card_mul (p : Nat.Partition n) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => partOf σ = p)).card * zz p = n.factorial := by
  classical
  have hdec := parts_decomp p
  have hmem : ∀ a ∈ p.parts.filter (fun a => 2 ≤ a), 2 ≤ a :=
    fun a ha => (Multiset.mem_filter.mp ha).2
  have h1 : (1 : ℕ) ∉ p.parts.filter (fun a => 2 ≤ a) := fun h => by
    have := hmem 1 h
    omega
  have hsum : (p.parts.filter (fun a => 2 ≤ a)).sum ≤ n := by
    have hs := congrArg Multiset.sum (Multiset.filter_add_not (fun a => 2 ≤ a) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at hs
    omega
  have hfilt : (Finset.univ.filter (fun σ : Perm (Fin n) => partOf σ = p)) =
      Finset.univ.filter
        (fun σ : Perm (Fin n) => σ.cycleType = p.parts.filter (fun a => 2 ≤ a)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact partOf_eq_iff σ p
  have key := card_of_cycleType_mul_eq (Fin n) (p.parts.filter (fun a => 2 ≤ a))
  rw [if_pos ⟨by simpa using hsum, hmem⟩] at key
  simp only [Fintype.card_fin] at key
  have hz := z_eq (p.parts.filter (fun a => 2 ≤ a)) h1
    (n - (p.parts.filter (fun a => 2 ≤ a)).sum)
  rw [← hdec] at hz
  unfold zz
  rw [hfilt, hz]
  exact key

theorem main_proof (n : ℕ) (_hn : 0 < n) :
    (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) / (n.factorial : ℚ) ^ 2 =
      partitionProbability n := by
  classical
  have hn0 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hw : ∀ p : Nat.Partition n,
      ((Finset.univ.filter (fun σ : Perm (Fin n) => partOf σ = p)).card : ℚ) =
        n.factorial * cycleTypeWeight p := by
    intro p
    have h := card_mul p
    have hz : zz p ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact (Nat.factorial_pos n).ne' h.symm
    have hz' : (zz p : ℚ) ≠ 0 := by exact_mod_cast hz
    have hq : ((Finset.univ.filter (fun σ : Perm (Fin n) => partOf σ = p)).card : ℚ) * zz p =
        n.factorial := by exact_mod_cast h
    rw [weight_eq, eq_comm, mul_one_div, div_eq_iff hz']
    exact hq.symm
  have hcount : (Nat.card { pair : Perm (Fin n) × Perm (Fin n) //
        ¬ ShareFixedSize pair.1 pair.2 } : ℚ) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        (if ShareSubsum (partOf σ) (partOf τ) then (0 : ℚ) else 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ShareSubsum (partOf σ) (partOf τ) <;> simp [share_iff, h]
  have hfib : ∀ F : Nat.Partition n → ℚ, ∑ σ : Perm (Fin n), F (partOf σ) =
      ∑ p : Nat.Partition n, (n.factorial : ℚ) * cycleTypeWeight p * F p := by
    intro F
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := partOf) (f := fun σ => F (partOf σ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hw p, Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2] :
      ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => partOf σ = p), F (partOf σ) = F p),
      Finset.sum_const, nsmul_eq_mul]
  have e1 : (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        (if ShareSubsum (partOf σ) (partOf τ) then (0 : ℚ) else 1)) =
      ∑ p : Nat.Partition n, (n.factorial : ℚ) * cycleTypeWeight p *
        ∑ q : Nat.Partition n, (n.factorial : ℚ) * cycleTypeWeight q *
          (if ShareSubsum p q then (0 : ℚ) else 1) :=
    (hfib (fun p => ∑ τ : Perm (Fin n),
      (if ShareSubsum p (partOf τ) then (0 : ℚ) else 1))).trans
      (Finset.sum_congr rfl fun p _ => by
        rw [hfib (fun q => if ShareSubsum p q then (0 : ℚ) else 1)])
  rw [hcount, e1]
  unfold partitionProbability
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : ShareSubsum p q
  · simp [h]
  · simp only [h, if_false]
    field_simp

end OMA.P136499

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := fun n hn =>
  OMA.P136499.main_proof n hn
