import OMAStatements.S_mo_447325

-- Problem: Ordered vector space that can be embedded into its bidual (mo-447325)

namespace OMA.Sol447325

open OMA.S_mo_447325

lemma arch {a b : ℝ} (h : ∀ n : ℕ, (n : ℝ) * a ≤ b) : a ≤ 0 := by
  by_contra ha
  push_neg at ha
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  have := h n
  rw [div_lt_iff₀ ha] at hn
  linarith

theorem part1 (V : Type) [AddCommGroup V] [Module ℝ V] (C : Cone V)
    (hD : Determines C) : Regular C := by
  refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
  · apply hD x
    intro f hf
    have h : ∀ n : ℕ, (n : ℝ) * (-f x) ≤ f y := by
      intro n
      have := hf _ (hxy n)
      rw [map_add, map_smul, smul_eq_mul] at this
      linarith
    linarith [arch h]
  · have h1 : x ∈ C.carrier := hD x (fun f hf => (hx f hf).ge)
    have h2 : -x ∈ C.carrier := hD (-x) (fun f hf => by rw [map_neg, hx f hf]; simp)
    exact C.pointed h1 h2

/-- the superlinear functional -/
noncomputable def psi (w : ℝ →₀ ℝ) : ℝ :=
  ∑ p ∈ w.support ×ˢ w.support, min (w p.1) (w p.2)

lemma psi_eq (w : ℝ →₀ ℝ) (hw : ∀ s, 0 ≤ w s) (S : Finset ℝ) (hS : w.support ⊆ S) :
    psi w = ∑ p ∈ S ×ˢ S, min (w p.1) (w p.2) := by
  unfold psi
  apply Finset.sum_subset (Finset.product_subset_product hS hS)
  intro p _hp0 hp
  rw [Finset.mem_product, not_and_or] at hp
  rcases hp with hp | hp
  · rw [Finsupp.notMem_support_iff] at hp
    rw [hp]; exact min_eq_left (hw _)
  · rw [Finsupp.notMem_support_iff] at hp
    rw [hp]; exact min_eq_right (hw _)

lemma psi_nonneg (w : ℝ →₀ ℝ) (hw : ∀ s, 0 ≤ w s) : 0 ≤ psi w :=
  Finset.sum_nonneg (fun p _ => le_min (hw _) (hw _))

lemma psi_add (w w' : ℝ →₀ ℝ) (hw : ∀ s, 0 ≤ w s) (hw' : ∀ s, 0 ≤ w' s) :
    psi w + psi w' ≤ psi (w + w') := by
  have hS : (w + w').support ⊆ w.support ∪ w'.support := Finsupp.support_add
  rw [psi_eq w hw _ Finset.subset_union_left, psi_eq w' hw' _ Finset.subset_union_right,
    psi_eq (w + w') (fun s => by simp only [Finsupp.add_apply]; linarith [hw s, hw' s]) _ hS,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  simp only [Finsupp.add_apply]
  exact min_add_min_le_min_add_add

lemma psi_smul (c : ℝ) (hc : 0 ≤ c) (w : ℝ →₀ ℝ) (hw : ∀ s, 0 ≤ w s) :
    psi (c • w) = c * psi w := by
  rw [psi_eq (c • w) (fun s => by simp only [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hw s)) _ Finsupp.support_smul,
    psi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact (mul_min_of_nonneg _ _ hc).symm

def Cset : Set ExampleSpace :=
  {x | (∀ s, 0 ≤ x.2 s) ∧ 0 ≤ x.1 ∧ x.1 ≤ psi x.2}

noncomputable def C0 : Cone ExampleSpace where
  carrier := Cset
  zero_mem := by
    refine ⟨fun s => by simp, le_refl _, ?_⟩
    simp [psi]
  add_mem := by
    rintro ⟨a, w⟩ ⟨a', w'⟩ ⟨hw, ha, ha2⟩ ⟨hw', ha', ha2'⟩
    refine ⟨fun s => ?_, ?_, ?_⟩
    · simp only [Prod.snd_add, Finsupp.add_apply]; linarith [hw s, hw' s]
    · simp only [Prod.fst_add]; linarith
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [psi_add w w' hw hw']
  smul_mem := by
    rintro c ⟨a, w⟩ hc ⟨hw, ha, ha2⟩
    refine ⟨fun s => ?_, ?_, ?_⟩
    · simp only [Prod.smul_snd, Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hw s)
    · simp only [Prod.smul_fst, smul_eq_mul]; exact mul_nonneg hc ha
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [psi_smul c hc w hw]
      exact mul_le_mul_of_nonneg_left ha2 hc
  pointed := by
    rintro ⟨a, w⟩ ⟨hw, ha, _⟩ ⟨hw', ha', _⟩
    simp only [Prod.snd_neg, Prod.fst_neg, Finsupp.neg_apply] at hw' ha'
    have h1 : a = 0 := by linarith
    have h2 : w = 0 := by
      ext s; simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith [hw s, hw' s]
    simp [h1, h2]

lemma mem_C0 (x : ExampleSpace) :
    x ∈ C0.carrier ↔ (∀ s, 0 ≤ x.2 s) ∧ 0 ≤ x.1 ∧ x.1 ≤ psi x.2 := Iff.rfl

lemma psi_bound (u w : ℝ →₀ ℝ) (hu : ∀ s, 0 ≤ u s) (hw : ∀ s, 0 ≤ w s) (n : ℝ) (hn : 0 ≤ n)
    (S : Finset ℝ) (hS1 : u.support ⊆ S) (hS2 : w.support ⊆ S) :
    psi (u + n • w) ≤ n * psi w + ∑ p ∈ S ×ˢ S, (u p.1 + u p.2) := by
  have hnn : ∀ s, 0 ≤ (u + n • w) s := fun s => by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    linarith [hu s, mul_nonneg hn (hw s)]
  have hsup : (u + n • w).support ⊆ S :=
    Finsupp.support_add.trans (Finset.union_subset hS1 (Finsupp.support_smul.trans hS2))
  rw [psi_eq _ hnn S hsup, psi_eq w hw S hS2, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_min_of_nonneg _ _ hn]
  have h1 := hu p.1
  have h2 := hu p.2
  rcases le_total (n * w p.1) (n * w p.2) with h | h
  · rw [min_eq_left h]
    have := min_le_left (u p.1 + n * w p.1) (u p.2 + n * w p.2)
    linarith
  · rw [min_eq_right h]
    have := min_le_right (u p.1 + n * w p.1) (u p.2 + n * w p.2)
    linarith

lemma C0_arch : ∀ x y : ExampleSpace, (∀ n : ℕ, y + (n : ℝ) • x ∈ C0.carrier) → x ∈ C0.carrier := by
  rintro ⟨t, w⟩ ⟨t', u⟩ h
  have h' : ∀ n : ℕ, (∀ s, 0 ≤ u s + (n : ℝ) * w s) ∧ 0 ≤ t' + n * t ∧
      t' + n * t ≤ psi (u + (n : ℝ) • w) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := h n
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hu : ∀ s, 0 ≤ u s := fun s => by simpa using (h' 0).1 s
  have ht' : 0 ≤ t' := by simpa using (h' 0).2.1
  have hw : ∀ s, 0 ≤ w s := by
    intro s
    have := arch (a := -w s) (b := u s) (fun n => by linarith [(h' n).1 s])
    linarith
  have ht : 0 ≤ t := by
    have := arch (a := -t) (b := t') (fun n => by linarith [(h' n).2.1])
    linarith
  refine ⟨hw, ht, ?_⟩
  set S := u.support ∪ w.support
  set K := ∑ p ∈ S ×ˢ S, (u p.1 + u p.2)
  have := arch (a := t - psi w) (b := K - t') (fun n => by
    have hb := psi_bound u w hu hw n (Nat.cast_nonneg n) S Finset.subset_union_left
      Finset.subset_union_right
    linarith [(h' n).2.2])
  simp only
  linarith

/-- the indicator of a finite set -/
noncomputable def ind (F : Finset ℝ) : ℝ →₀ ℝ := ∑ s ∈ F, Finsupp.single s 1

lemma ind_apply (F : Finset ℝ) (t : ℝ) : ind F t = if t ∈ F then 1 else 0 := by
  unfold ind
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma ind_support (F : Finset ℝ) : (ind F).support ⊆ F := by
  intro t ht
  rw [Finsupp.mem_support_iff, ind_apply] at ht
  by_contra h
  simp [h] at ht

lemma psi_ind (F : Finset ℝ) : psi (ind F) = (F.card : ℝ) ^ 2 := by
  have hnn : ∀ s, 0 ≤ ind F s := fun s => by rw [ind_apply]; split_ifs <;> norm_num
  rw [psi_eq _ hnn F (ind_support F)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp [Finset.card_product]; ring
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [ind_apply, ind_apply, if_pos hp.1, if_pos hp.2]; simp

lemma C0_not_det : ¬ Determines C0 := by
  intro hD
  have hx : ((1 : ℝ), (0 : ℝ →₀ ℝ)) ∈ C0.carrier := by
    apply hD
    intro f hf
    by_contra hneg
    push_neg at hneg
    set α := f ((1 : ℝ), (0 : ℝ →₀ ℝ))
    set c : ℝ → ℝ := fun s => f ((0 : ℝ), Finsupp.single s (1 : ℝ))
    have key : ∀ F : Finset ℝ, 0 ≤ α * (F.card : ℝ) ^ 2 + ∑ s ∈ F, c s := by
      intro F
      have hmem : (((F.card : ℝ) ^ 2), ind F) ∈ C0.carrier := by
        refine ⟨fun s => ?_, by positivity, ?_⟩
        · show 0 ≤ ind F s
          rw [ind_apply]; split_ifs <;> norm_num
        · show (F.card : ℝ) ^ 2 ≤ psi (ind F)
          rw [psi_ind]
      have hdec : (((F.card : ℝ) ^ 2), ind F) =
          ((F.card : ℝ) ^ 2) • ((1 : ℝ), (0 : ℝ →₀ ℝ)) +
            ∑ s ∈ F, ((0 : ℝ), Finsupp.single s (1 : ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, ind]
      have := hf _ hmem
      rw [hdec, map_add, map_smul, map_sum, smul_eq_mul] at this
      rw [mul_comm α]
      exact this
    have hfin : ∃ n : ℕ, {s : ℝ | c s ≤ n}.Infinite := by
      by_contra hcon
      push_neg at hcon
      apply Cardinal.not_countable_real
      have : (Set.univ : Set ℝ) = ⋃ n : ℕ, {s : ℝ | c s ≤ n} := by
        ext s
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
        exact exists_nat_ge (c s)
      rw [this]
      exact Set.countable_iUnion (fun n => (hcon n).countable)
    obtain ⟨n, hn⟩ := hfin
    have hk : ∀ k : ℕ, (k : ℝ) * (-α) ≤ n := by
      intro k
      obtain ⟨F, hF, hFc⟩ := hn.exists_subset_card_eq k
      have h1 := key F
      have h2 : ∑ s ∈ F, c s ≤ ∑ s ∈ F, (n : ℝ) :=
        Finset.sum_le_sum (fun s hs => hF hs)
      rw [Finset.sum_const, nsmul_eq_mul, hFc] at h2
      rw [hFc] at h1
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
        nlinarith
    have := arch hk
    linarith
  have := hx.2.2
  simp [psi] at this
  linarith

lemma C0_sep : ∀ x : ExampleSpace, (∀ f, Positive C0 f → f x = 0) → x = 0 := by
  rintro ⟨a, w⟩ h
  have h1 : a = 0 := by
    have := h (LinearMap.fst ℝ ℝ (ℝ →₀ ℝ)) (fun x hx => hx.2.1)
    simpa using this
  have h2 : w = 0 := by
    ext s
    have := h ((Finsupp.lapply s).comp (LinearMap.snd ℝ ℝ (ℝ →₀ ℝ))) (fun x hx => hx.1 s)
    simpa using this
  simp [h1, h2]

end OMA.Sol447325

theorem OMA.solution : type_of% @OMA.S_mo_447325.main :=
  ⟨OMA.Sol447325.part1, OMA.Sol447325.C0, ⟨OMA.Sol447325.C0_arch, OMA.Sol447325.C0_sep⟩,
    OMA.Sol447325.C0_not_det⟩
