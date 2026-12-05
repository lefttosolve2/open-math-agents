import OMAStatements.S_mo_143611

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_143611

noncomputable def Fd (d m r : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (r + 1), (-1 : ℝ) ^ l * (r.choose l : ℝ) / ((m + l + 1 : ℕ) : ℝ) ^ d

open Classical in
noncomputable def predSet {d n : ℕ} (p : Orders d n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => Precedes p j i)

theorem depth_eq {d n : ℕ} (p : Orders d n) (i : Fin n) :
    depth p i = chainLength p (predSet p i) + 1 := by
  rfl

theorem chainLength_map {d d' n m : ℕ} (p : Orders d n) (π : Orders d' m) (f : Fin m ↪ Fin n)
    (hf : ∀ u v, Precedes π u v ↔ Precedes p (f u) (f v)) :
    chainLength p (Finset.univ.map f) = chainLength π Finset.univ := by
  classical
  unfold chainLength
  apply le_antisymm
  · apply Finset.sup_le
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hsub : ∀ x ∈ T, ∃ u, f u = x := by
      intro x hx
      have := hT.1 hx
      simpa using this
    set T' := Finset.univ.filter (fun u => f u ∈ T) with hT'
    have hmap : T'.map f = T := by
      ext x
      simp only [Finset.mem_map, hT', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; obtain ⟨u, rfl⟩ := hsub x hx; exact ⟨u, hx, rfl⟩
    have hc : T.card = T'.card := by rw [← hmap, Finset.card_map]
    rw [hc]
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro u hu v hv huv
    simp only [hT', Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [hf, hf]
    exact hT.2 _ hu _ hv (fun h => huv (f.injective h))
  · apply Finset.sup_le
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [← Finset.card_map f]
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.map_subset_map.2 hT.1, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [← hf, ← hf]
    exact hT.2 u hu v hv (fun h => hxy (h ▸ rfl))

def act {d n : ℕ} {S : Finset (Fin n)} (g : Fin d → Equiv.Perm {x // x ∈ S})
    (p : Orders d n) : Orders d n :=
  fun a => p a * Equiv.Perm.ofSubtype (g a)

theorem act_inv {d n : ℕ} {S : Finset (Fin n)} (g : Fin d → Equiv.Perm {x // x ∈ S})
    (p : Orders d n) : act (fun a => (g a)⁻¹) (act g p) = p := by
  funext a
  simp [act, mul_assoc]

theorem act_inv' {d n : ℕ} {S : Finset (Fin n)} (g : Fin d → Equiv.Perm {x // x ∈ S})
    (p : Orders d n) : act g (act (fun a => (g a)⁻¹) p) = p := by
  funext a
  simp [act, mul_assoc]

theorem pred_act {d n : ℕ} {S : Finset (Fin n)} (g : Fin d → Equiv.Perm {x // x ∈ S})
    (p : Orders d n) (i : Fin n) (hi : i ∉ S) (hp : predSet p i = S) :
    predSet (act g p) i = S := by
  have key : ∀ j, j ∈ S ↔ Precedes p j i := by
    intro j; rw [← hp]; simp [predSet]
  have hfix : ∀ a, Equiv.Perm.ofSubtype (g a) i = i :=
    fun a => Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  ext j
  simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j ∈ S
  · simp only [hj, iff_true]
    refine ⟨fun h => hi (h ▸ hj), fun a => ?_⟩
    simp only [act, Equiv.Perm.mul_apply, hfix]
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hj]
    exact ((key _).1 (g a ⟨j, hj⟩).2).2 a
  · simp only [hj, iff_false]
    intro h
    apply hj; rw [key]
    refine ⟨h.1, fun a => ?_⟩
    have := h.2 a
    simpa [act, Equiv.Perm.mul_apply, hfix, Equiv.Perm.ofSubtype_apply_of_not_mem _ hj] using this

noncomputable def rankEq {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    {x // x ∈ S} ≃ Fin S.card :=
  Equiv.ofBijective
    (fun x => ((S.map σ.toEmbedding).orderIsoOfFin (by simp)).symm
      ⟨σ x, Finset.mem_map_of_mem _ x.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro x y h
      have h2 := ((S.map σ.toEmbedding).orderIsoOfFin (by simp)).symm.injective h
      simp only [Subtype.mk.injEq] at h2
      exact Subtype.ext (σ.injective h2), by simp⟩)

theorem rankEq_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x y : {x // x ∈ S}) :
    rankEq σ S x < rankEq σ S y ↔ σ x < σ y := by
  simp only [rankEq, Equiv.ofBijective_apply, OrderIso.lt_iff_lt]
  rfl

noncomputable def Psi {d n : ℕ} (p : Orders d n) (S : Finset (Fin n)) :
    (Fin d → Equiv.Perm {x // x ∈ S}) ≃ Orders d S.card :=
  Equiv.piCongrRight fun a => Equiv.equivCongr S.equivFin (rankEq (p a) S)

theorem Psi_apply {d n : ℕ} (p : Orders d n) (S : Finset (Fin n))
    (g : Fin d → Equiv.Perm {x // x ∈ S}) (a : Fin d) (u : Fin S.card) :
    Psi p S g a u = rankEq (p a) S (g a (S.equivFin.symm u)) := rfl

theorem chain_act {d n : ℕ} (p : Orders d n) (S : Finset (Fin n))
    (g : Fin d → Equiv.Perm {x // x ∈ S}) :
    chainLength (act g p) S = chainLength (Psi p S g) Finset.univ := by
  let f : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hS : Finset.univ.map f = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨u, rfl⟩; exact (S.equivFin.symm u).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  calc chainLength (act g p) S = chainLength (act g p) (Finset.univ.map f) := by rw [hS]
    _ = _ := chainLength_map _ _ f ?_
  intro u v
  simp only [Precedes, f, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coe_subtype, Psi_apply, rankEq_lt, act, Equiv.Perm.mul_apply]
  apply and_congr
  · constructor
    · intro h h'; exact h (S.equivFin.symm.injective (Subtype.ext h'))
    · intro h h'; exact h (by rw [h'])
  · apply forall_congr'
    intro a
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (S.equivFin.symm u).2,
      Equiv.Perm.ofSubtype_apply_of_mem _ (S.equivFin.symm v).2]

theorem KL (d n : ℕ) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) (r : ℕ) :
    (((Finset.univ.filter fun p : Orders d n => predSet p i = S ∧ chainLength p S = r).card : ℕ) : ℝ)
      = (((Finset.univ.filter fun p : Orders d n => predSet p i = S).card : ℕ) : ℝ) *
        heightMass d S.card r := by
  classical
  set E := Finset.univ.filter fun p : Orders d n => predSet p i = S with hE
  set X := Finset.univ.filter fun p : Orders d n => predSet p i = S ∧ chainLength p S = r with hX
  set C := (Finset.univ.filter fun π : Orders d S.card => chainLength π Finset.univ = r).card
    with hC
  have hA : ∀ g : Fin d → Equiv.Perm {x // x ∈ S},
      (E.filter (fun p => chainLength (act g p) S = r)).card = X.card := by
    intro g
    apply Finset.card_bij' (fun p _ => act g p) (fun p _ => act (fun a => (g a)⁻¹) p)
    · intro p hp
      simp only [hE, hX, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨pred_act g p i hi hp.1, hp.2⟩
    · intro p hp
      simp only [hE, hX, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨pred_act _ p i hi hp.1, ?_⟩
      rw [act_inv']; exact hp.2
    · intro p _; exact act_inv g p
    · intro p _; exact act_inv' g p
  have hB : ∀ p : Orders d n,
      (Finset.univ.filter fun g : Fin d → Equiv.Perm {x // x ∈ S} =>
        chainLength (act g p) S = r).card = C := by
    intro p
    rw [hC]
    apply Finset.card_equiv (Psi p S)
    intro g
    simp [chain_act]
  have hG : Fintype.card (Fin d → Equiv.Perm {x // x ∈ S}) = Fintype.card (Orders d S.card) :=
    Fintype.card_congr (Equiv.piCongrRight fun _ => Equiv.permCongr S.equivFin)
  have hmain : Fintype.card (Orders d S.card) * X.card = E.card * C := by
    rw [← hG, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    rw [← Finset.sum_congr rfl (fun g _ => hA g)]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro p _
    rw [← hB p, Finset.card_filter]
  have hpos : (0 : ℝ) < Fintype.card (Orders d S.card) := by
    exact_mod_cast Fintype.card_pos
  have hH : heightMass d S.card r = (C : ℝ) / Fintype.card (Orders d S.card) := by
    unfold heightMass
    rw [hC]
  rw [hH]
  have hmain' : (Fintype.card (Orders d S.card) : ℝ) * X.card = E.card * C := by
    exact_mod_cast hmain
  field_simp
  linarith [hmain']

theorem mem_predSet' {d n : ℕ} (p : Orders d n) (i j : Fin n) :
    j ∈ predSet p i ↔ Precedes p j i := by
  unfold predSet; simp

theorem perm_count_mul (N : ℕ) (i : Fin N) (T : Finset (Fin N)) (hi : i ∉ T) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ T, σ j < σ i)).card * (T.card + 1)
      = N.factorial := by
  classical
  set U := insert i T with hU
  let M : Fin N → Finset (Equiv.Perm (Fin N)) := fun t =>
    Finset.univ.filter (fun σ => ∀ j ∈ U, j ≠ t → σ j < σ t)
  have hMi : M i = Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ T, σ j < σ i) := by
    ext σ
    simp only [M, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h j hj; exact h j (Or.inr hj) (fun e => hi (e ▸ hj))
    · rintro h j (rfl | hj) hne
      · exact absurd rfl hne
      · exact h j hj
  have key : ∀ t ∈ U, ∀ s ∈ U, ∀ σ ∈ M t, σ * Equiv.swap t s ∈ M s := by
    intro t ht s hs σ hσ
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    by_cases hts : t = s
    · subst hts; simpa using hσ
    intro j hj hne
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    by_cases hjt : j = t
    · subst hjt; rw [Equiv.swap_apply_left]; exact hσ s hs (Ne.symm hts)
    · rw [Equiv.swap_apply_of_ne_of_ne hjt hne]; exact hσ j hj hjt
  have hcard : ∀ t ∈ U, (M t).card = (M i).card := by
    intro t ht
    have hiU : i ∈ U := Finset.mem_insert_self _ _
    apply Finset.card_nbij' (fun σ => σ * Equiv.swap t i) (fun σ => σ * Equiv.swap i t)
    · intro σ hσ; exact key t ht i hiU σ hσ
    · intro σ hσ; exact key i hiU t ht σ hσ
    · intro σ _; simp [mul_assoc, Equiv.swap_comm t i]
    · intro σ _; simp [mul_assoc, Equiv.swap_comm t i]
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin N))) = U.biUnion M := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image U σ ⟨i, Finset.mem_insert_self _ _⟩
    refine ⟨t, ht, ?_⟩
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj hne
    exact lt_of_le_of_ne (hmax j hj) (fun e => hne (σ.injective e))
  have hdisj : (U : Set (Fin N)).PairwiseDisjoint M := by
    intro t _ s _ hts
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1 s (by assumption) (Ne.symm hts)) (not_lt.2 (le_of_lt (h2 t (by assumption) hts)))
  have htot : N.factorial = ∑ t ∈ U, (M t).card := by
    rw [← Finset.card_biUnion hdisj, ← hcover, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [htot, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, hMi,
    Finset.card_insert_of_notMem hi, mul_comm]

theorem card_sub_pred (d N : ℕ) (i : Fin N) (T : Finset (Fin N)) (hi : i ∉ T) :
    (Finset.univ.filter fun p : Orders d N => T ⊆ predSet p i).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ T, σ j < σ i)).card ^ d := by
  classical
  have : (Finset.univ.filter fun p : Orders d N => T ⊆ predSet p i) =
      Fintype.piFinset (fun _ : Fin d =>
        Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ T, σ j < σ i)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.subset_iff, mem_predSet', Precedes]
    constructor
    · intro h a j hj; exact (h hj).2 a
    · intro h j hj; exact ⟨fun e => hi (e ▸ hj), fun a => h a j hj⟩
  rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_pred_eq (d n : ℕ) (i : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (hS : S ⊆ Finset.univ.erase i) :
    (((Finset.univ.filter fun p : Orders d (n + 1) => predSet p i = S).card : ℕ) : ℝ)
      = ((n + 1).factorial : ℝ) ^ d * Fd d S.card (n - S.card) := by
  classical
  have hiS : i ∉ S := fun h => by simpa using hS h
  have hpred : ∀ p : Orders d (n + 1), predSet p i ⊆ Finset.univ.erase i := by
    intro p j hj
    rw [mem_predSet'] at hj
    exact Finset.mem_erase.2 ⟨hj.1, Finset.mem_univ _⟩
  have hind : ∀ p : Orders d (n + 1), (if predSet p i = S then (1 : ℝ) else 0) =
      ∑ t ∈ ((Finset.univ.erase i) \ S).powerset,
        (-1 : ℝ) ^ t.card * (if S ∪ t ⊆ predSet p i then 1 else 0) := by
    intro p
    by_cases hSP : S ⊆ predSet p i
    · have hterm : ∀ t ∈ ((Finset.univ.erase i) \ S).powerset,
          ((-1 : ℝ) ^ t.card * (if S ∪ t ⊆ predSet p i then 1 else 0)) =
            if t ⊆ predSet p i \ S then (-1 : ℝ) ^ t.card else 0 := by
        intro t ht
        rw [Finset.mem_powerset] at ht
        have hiff : S ∪ t ⊆ predSet p i ↔ t ⊆ predSet p i \ S := by
          constructor
          · intro h x hx
            rw [Finset.mem_sdiff]
            exact ⟨h (Finset.mem_union_right _ hx), (Finset.mem_sdiff.1 (ht hx)).2⟩
          · intro h
            exact Finset.union_subset hSP (h.trans Finset.sdiff_subset)
        by_cases h : t ⊆ predSet p i \ S
        · rw [if_pos (hiff.2 h), if_pos h, mul_one]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hf : (((Finset.univ.erase i) \ S).powerset.filter (fun t => t ⊆ predSet p i \ S))
          = (predSet p i \ S).powerset := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h.trans (Finset.sdiff_subset_sdiff (hpred p) le_rfl), h⟩
      rw [hf]
      have h1 := Finset.sum_powerset_neg_one_pow_card (x := predSet p i \ S)
      have h2 : (∑ t ∈ (predSet p i \ S).powerset, (-1 : ℝ) ^ t.card) =
          ((∑ t ∈ (predSet p i \ S).powerset, (-1 : ℤ) ^ t.card : ℤ) : ℝ) := by
        push_cast; rfl
      rw [h2, h1]
      by_cases h4 : predSet p i = S
      · have : predSet p i \ S = ∅ := by rw [h4, Finset.sdiff_self]
        rw [if_pos h4, if_pos this]; simp
      · have : predSet p i \ S ≠ ∅ := by
          intro h
          rw [Finset.sdiff_eq_empty_iff_subset] at h
          exact h4 (le_antisymm h hSP)
        rw [if_neg h4, if_neg this]; simp
    · rw [if_neg (fun h => hSP (by rw [h]))]
      symm
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (fun h => hSP (Finset.subset_union_left.trans h)), mul_zero]
  have hcount : ∀ t ∈ ((Finset.univ.erase i) \ S).powerset,
      (((Finset.univ.filter fun p : Orders d (n + 1) => S ∪ t ⊆ predSet p i).card : ℕ) : ℝ) =
        (((n + 1).factorial : ℝ) / ((S.card + t.card + 1 : ℕ) : ℝ)) ^ d := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hdisj : Disjoint S t :=
      Finset.disjoint_of_subset_right ht Finset.disjoint_sdiff
    have hiu : i ∉ S ∪ t := by
      rw [Finset.mem_union, not_or]
      refine ⟨hiS, fun h => ?_⟩
      have := ht h
      simp at this
    rw [card_sub_pred d (n + 1) i (S ∪ t) hiu]
    have hm := perm_count_mul (n + 1) i (S ∪ t) hiu
    rw [Finset.card_union_of_disjoint hdisj] at hm
    rw [Nat.cast_pow]
    congr 1
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hm
  have hstart : (((Finset.univ.filter fun p : Orders d (n + 1) => predSet p i = S).card : ℕ) : ℝ)
      = ∑ p : Orders d (n + 1), (if predSet p i = S then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
  rw [hstart, Finset.sum_congr rfl (fun p _ => hind p), Finset.sum_comm]
  have hstep : ∀ t ∈ ((Finset.univ.erase i) \ S).powerset,
      (∑ p : Orders d (n + 1), (-1 : ℝ) ^ t.card * (if S ∪ t ⊆ predSet p i then 1 else 0)) =
        (fun l : ℕ => (-1 : ℝ) ^ l * (((n + 1).factorial : ℝ) / ((S.card + l + 1 : ℕ) : ℝ)) ^ d)
          t.card := by
    intro t ht
    rw [← Finset.mul_sum, Finset.sum_boole, hcount t ht]
  rw [Finset.sum_congr rfl hstep, Finset.sum_powerset_apply_card
    (fun l : ℕ => (-1 : ℝ) ^ l * (((n + 1).factorial : ℝ) / ((S.card + l + 1 : ℕ) : ℝ)) ^ d)]
  have hcardR : ((Finset.univ.erase i) \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset hS, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [hcardR, Fd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [nsmul_eq_mul, div_pow]
  have : ((S.card + l + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
  field_simp

theorem layerMean_formula (d n k : ℕ) (hk : 0 < k) :
    layerMean d (n + 1) k = ((n + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * heightMass d m (k - 1) * Fd d m (n - m) := by
  classical
  have hcard : (Fintype.card (Orders d (n + 1)) : ℝ) = ((n + 1).factorial : ℝ) ^ d := by
    simp [Orders, Fintype.card_pi, Fintype.card_perm]
  have hpos : (0 : ℝ) < ((n + 1).factorial : ℝ) ^ d := by positivity
  have key : ∀ i : Fin (n + 1),
      (((Finset.univ.filter fun p : Orders d (n + 1) => depth p i = k).card : ℕ) : ℝ) =
        ((n + 1).factorial : ℝ) ^ d * ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * heightMass d m (k - 1) * Fd d m (n - m) := by
    intro i
    have hsub : ∀ p : Orders d (n + 1), predSet p i ∈ (Finset.univ.erase i).powerset := by
      intro p
      simp only [Finset.mem_powerset]
      intro j hj
      simp only [predSet, Finset.mem_filter] at hj
      exact Finset.mem_erase.2 ⟨hj.2.1, Finset.mem_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => predSet p i)
      (t := (Finset.univ.erase i).powerset) (fun p _ => hsub p)]
    push_cast
    have hfib : ∀ S ∈ (Finset.univ.erase i).powerset,
        (({p ∈ Finset.univ.filter (fun p : Orders d (n + 1) => depth p i = k) |
            predSet p i = S}.card : ℕ) : ℝ) =
          ((n + 1).factorial : ℝ) ^ d * (Fd d S.card (n - S.card) * heightMass d S.card (k - 1)) := by
      intro S hS
      have hS' : S ⊆ Finset.univ.erase i := Finset.mem_powerset.1 hS
      have hiS : i ∉ S := fun h => by simpa using hS' h
      rw [← mul_assoc, ← card_pred_eq d n i S hS', ← KL d (n + 1) i S hiS (k - 1)]
      congr 2
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, depth_eq]
      constructor
      · rintro ⟨h1, h2⟩; subst h2; exact ⟨rfl, by omega⟩
      · rintro ⟨h1, h2⟩; subst h1; exact ⟨by omega, rfl⟩
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_powerset_apply_card (f := fun m => Fd d m (n - m) * heightMass d m (k - 1))]
    have : (Finset.univ.erase i).card = n := by simp
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [nsmul_eq_mul]; ring
  unfold layerMean
  rw [hcard]
  have hsum : (∑ p : Orders d (n + 1),
      (((Finset.univ.filter fun i => depth p i = k).card : ℕ) : ℝ)) =
      ∑ i : Fin (n + 1),
        (((Finset.univ.filter fun p : Orders d (n + 1) => depth p i = k).card : ℕ) : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  rw [hsum, Finset.sum_congr rfl (fun i _ => key i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem integrableOn_term (d m r : ℕ) :
    IntegrableOn (fun x : Fin d → ℝ => (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ r) (unitCube d) := by
  apply ContinuousOn.integrableOn_compact
  · exact isCompact_univ_pi (fun _ => isCompact_Icc)
  · fun_prop

theorem integral_pow_cube (d s : ℕ) :
    ∫ x in unitCube d, (∏ a, x a) ^ s = 1 / ((s + 1 : ℕ) : ℝ) ^ d := by
  have h1 : ∀ x : Fin d → ℝ, (∏ a, x a) ^ s = ∏ a, (x a) ^ s := fun x => by
    rw [Finset.prod_pow]
  simp_rw [h1]
  rw [unitCube, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_pow (fun y : ℝ => y ^ s)]
  have h2 : ∫ x in Set.Icc (0:ℝ) 1, x ^ s = 1 / ((s + 1 : ℕ) : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  rw [h2, Fintype.card_fin, div_pow, one_pow]

theorem integral_term (d m r : ℕ) :
    ∫ x in unitCube d, (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ r = Fd d m r := by
  have h1 : ∀ x : Fin d → ℝ, (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ r =
      ∑ l ∈ Finset.range (r + 1), ((-1 : ℝ) ^ l * (r.choose l : ℝ)) * (∏ a, x a) ^ (m + l) := by
    intro x
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [neg_pow, pow_add]; simp only [one_pow, mul_one]; ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · unfold Fd
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_pow_cube]
    push_cast; ring
  · intro l _
    apply Integrable.const_mul
    apply ContinuousOn.integrableOn_compact
    · exact isCompact_univ_pi (fun _ => isCompact_Icc)
    · fun_prop

theorem Fd_succ (d m r : ℕ) : Fd d m (r + 1) = Fd d m r - Fd d (m + 1) r := by
  unfold Fd
  rw [Finset.sum_range_succ' _ (r + 1)]
  have h1 : ∀ l ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ (l + 1) * ((r + 1).choose (l + 1) : ℝ) / ((m + (l + 1) + 1 : ℕ) : ℝ) ^ d
      = (-1 : ℝ) ^ (l + 1) * (r.choose (l + 1) : ℝ) / ((m + (l + 1) + 1 : ℕ) : ℝ) ^ d
        - (-1 : ℝ) ^ l * (r.choose l : ℝ) / ((m + 1 + l + 1 : ℕ) : ℝ) ^ d := by
    intro l _
    rw [Nat.choose_succ_succ', show m + 1 + l + 1 = m + (l + 1) + 1 by ring]
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun l => (-1 : ℝ) ^ l * (r.choose l : ℝ) / ((m + l + 1 : ℕ) : ℝ) ^ d)]
  rw [Finset.sum_range_succ
    (fun l => (-1 : ℝ) ^ (l + 1) * (r.choose (l + 1) : ℝ) / ((m + (l + 1) + 1 : ℕ) : ℝ) ^ d)]
  simp [Nat.choose_succ_self]
  ring

theorem Fd_two_closed (r m : ℕ) : Fd 2 m r =
    (∑ j ∈ Finset.range (r + 1), 1 / ((m + j + 1 : ℕ) : ℝ)) * (m.factorial : ℝ) *
      (r.factorial : ℝ) / ((m + r + 1).factorial : ℝ) := by
  induction r generalizing m with
  | zero =>
    simp [Fd, Nat.factorial_succ]
    field_simp
  | succ r ih =>
    rw [Fd_succ, ih m, ih (m + 1)]
    have e1 : ∑ j ∈ Finset.range (r + 1), 1 / ((m + 1 + j + 1 : ℕ) : ℝ)
        = ∑ j ∈ Finset.range (r + 1), 1 / ((m + j + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)
          + 1 / ((m + r + 2 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => 1 / ((m + j + 1 : ℕ) : ℝ))]
      have : ∀ j ∈ Finset.range r, 1 / ((m + 1 + j + 1 : ℕ) : ℝ) = 1 / ((m + (j + 1) + 1 : ℕ) : ℝ) := by
        intro j _; rw [show m + 1 + j + 1 = m + (j + 1) + 1 by ring]
      rw [Finset.sum_congr rfl this]; push_cast; ring
    have e2 : ∑ j ∈ Finset.range (r + 1 + 1), 1 / ((m + j + 1 : ℕ) : ℝ)
        = ∑ j ∈ Finset.range (r + 1), 1 / ((m + j + 1 : ℕ) : ℝ) + 1 / ((m + r + 2 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    rw [e1, e2]
    generalize ∑ j ∈ Finset.range (r + 1), 1 / ((m + j + 1 : ℕ) : ℝ) = H
    rw [show m + 1 + r + 1 = (m + r + 1) + 1 by ring, show m + (r + 1) + 1 = (m + r + 1) + 1 by ring]
    rw [Nat.factorial_succ (m + r + 1), Nat.factorial_succ m, Nat.factorial_succ r]
    have hA : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hB : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hC : (0 : ℝ) < (m + r + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
    ring

theorem Fd_two (n m : ℕ) (hm : m ≤ n) :
    ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) * Fd 2 m (n - m) =
      ∑ j ∈ Finset.Ico m (n + 1), 1 / ((j : ℝ) + 1) := by
  rw [Fd_two_closed, Finset.sum_Ico_eq_sum_range]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hc := Nat.choose_mul_factorial_mul_factorial hm
  rw [show m + r - m = r by omega] at hc ⊢
  rw [show m + r + 1 - m = r + 1 by omega]
  have hc' : ((m + r).choose m : ℝ) * m.factorial * r.factorial = (m + r).factorial := by
    exact_mod_cast hc
  have hs : ∀ j ∈ Finset.range (r + 1), 1 / ((m + j + 1 : ℕ) : ℝ) = 1 / (((m + j : ℕ) : ℝ) + 1) := by
    intro j _; push_cast; ring
  rw [Finset.sum_congr rfl hs, Nat.factorial_succ (m + r)]
  have hC : (0 : ℝ) < (m + r).factorial := by exact_mod_cast Nat.factorial_pos _
  generalize ∑ j ∈ Finset.range (r + 1), 1 / (((m + j : ℕ) : ℝ) + 1) = H
  push_cast at hc' ⊢
  rw [← hc']
  have hp : (0 : ℝ) < ((m + r).choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  field_simp

theorem heightMass_nonneg (d m r : ℕ) : 0 ≤ heightMass d m r := by
  unfold heightMass; positivity

section Esum

def IsCh {d n : ℕ} (p : Orders d n) (T : Finset (Fin n)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i

lemma E_card_le_chainLength {d n : ℕ} (p : Orders d n) {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (hT : IsCh p T) : T.card ≤ chainLength p S := by
  classical
  unfold chainLength
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hTS, hT⟩

lemma E_exists_chain {d n : ℕ} (p : Orders d n) (S : Finset (Fin n)) :
    ∃ T ⊆ S, IsCh p T ∧ T.card = chainLength p S := by
  classical
  unfold chainLength
  have key : ∀ (F : Finset (Finset (Fin n))), ∅ ∈ F → (∀ T ∈ F, T ⊆ S ∧ IsCh p T) →
      ∃ T ⊆ S, IsCh p T ∧ T.card = F.sup Finset.card := by
    intro F h0 hF
    obtain ⟨T, hT, hc⟩ := Finset.exists_mem_eq_sup F ⟨∅, h0⟩ Finset.card
    exact ⟨T, (hF T hT).1, (hF T hT).2, hc.symm⟩
  exact key _ (by simp) (fun T hT => by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT; exact hT)

lemma E_prec_trans {n : ℕ} (p : Orders 2 n) {i j k : Fin n} (h1 : Precedes p i j)
    (h2 : Precedes p j k) : Precedes p i k := by
  unfold Precedes at *
  refine ⟨fun h => ?_, fun a => lt_trans (h1.2 a) (h2.2 a)⟩
  subst h
  exact lt_irrefl _ (lt_trans (h1.2 0) (h2.2 0))

lemma E_depth_spec {d n : ℕ} (p : Orders d n) (j : Fin n) :
    ∃ T, (∀ t ∈ T, Precedes p t j) ∧ IsCh p T ∧ T.card + 1 = depth p j := by
  have key : ∀ S : Finset (Fin n), (∀ x, x ∈ S → Precedes p x j) →
      ∃ T, (∀ t ∈ T, Precedes p t j) ∧ IsCh p T ∧ T.card + 1 = chainLength p S + 1 := by
    intro S hS
    obtain ⟨T, hTS, hT, hc⟩ := E_exists_chain p S
    exact ⟨T, fun t ht => hS t (hTS ht), hT, by rw [hc]⟩
  unfold depth
  exact key _ (fun x hx => by simpa using hx)

lemma E_le_depth {d n : ℕ} (p : Orders d n) (j : Fin n) (T : Finset (Fin n))
    (hT : ∀ t ∈ T, Precedes p t j) (hc : IsCh p T) : T.card + 1 ≤ depth p j := by
  have key : ∀ S : Finset (Fin n), (∀ x, Precedes p x j → x ∈ S) →
      T.card + 1 ≤ chainLength p S + 1 := by
    intro S hS
    have := E_card_le_chainLength p (S := S) (fun t ht => hS t (hT t ht)) hc
    omega
  unfold depth
  exact key _ (fun x hx => by simpa using hx)

lemma E_insert_chain {d n : ℕ} (p : Orders d n) (j : Fin n) (T : Finset (Fin n))
    (hT : ∀ t ∈ T, Precedes p t j) (hc : IsCh p T) :
    IsCh p (insert j T) ∧ (insert j T).card = T.card + 1 := by
  have hj : j ∉ T := fun h => (hT j h).1 rfl
  refine ⟨?_, Finset.card_insert_of_notMem hj⟩
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact Or.inr (hT b hb)
  · exact Or.inl (hT a ha)
  · exact hc a ha b hb hab

lemma E_depth_lt {n : ℕ} (p : Orders 2 n) {j j' : Fin n} (h : Precedes p j j') :
    depth p j < depth p j' := by
  obtain ⟨T, hT, hc, he⟩ := E_depth_spec p j
  obtain ⟨hc', hcard⟩ := E_insert_chain p j T hT hc
  have := E_le_depth p j' (insert j T) (by
    intro t ht
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact h
    · exact E_prec_trans p (hT t ht) h) hc'
  omega

lemma E_depth_le {d n : ℕ} (p : Orders d n) (j : Fin n) :
    depth p j ≤ chainLength p Finset.univ := by
  obtain ⟨T, hT, hc, he⟩ := E_depth_spec p j
  obtain ⟨hc', hcard⟩ := E_insert_chain p j T hT hc
  have := E_card_le_chainLength p (Finset.subset_univ _) hc'
  omega

lemma E_depth_pos {d n : ℕ} (p : Orders d n) (j : Fin n) : 1 ≤ depth p j := by
  unfold depth; omega

lemma E_same_depth {n : ℕ} (p : Orders 2 n) {j j' : Fin n} (hne : j' ≠ j)
    (hd : depth p j' = depth p j) : (p 1 j' < p 1 j ↔ p 0 j < p 0 j') := by
  have h1 : ¬ Precedes p j' j := fun h => by have := E_depth_lt p h; omega
  have h2 : ¬ Precedes p j j' := fun h => by have := E_depth_lt p h; omega
  have i0 : p 0 j' ≠ p 0 j := fun e => hne ((p 0).injective e)
  have i1 : p 1 j' ≠ p 1 j := fun e => hne ((p 1).injective e)
  unfold Precedes at h1 h2
  constructor
  · intro h
    by_contra h'
    have : p 0 j' < p 0 j := lt_of_le_of_ne (not_lt.mp h') i0
    exact h1 ⟨hne, Fin.forall_fin_two.2 ⟨this, h⟩⟩
  · intro h
    by_contra h'
    have : p 1 j < p 1 j' := lt_of_le_of_ne (not_lt.mp h') i1.symm
    exact h2 ⟨hne.symm, Fin.forall_fin_two.2 ⟨h, this⟩⟩

lemma E_card_filter_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Fin n → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter Q).card = (Finset.univ.filter fun j => Q (σ j)).card := by
  simp only [Finset.card_filter]
  exact (Equiv.sum_comp σ (fun v => if Q v then 1 else 0)).symm

lemma E_count {n : ℕ} (p : Orders 2 n) (j : Fin n) :
    (Finset.univ.filter fun v => depth p ((p 1).symm v) = depth p j ∧ v < p 1 j).card =
    (Finset.univ.filter fun j' => depth p j' = depth p j ∧ p 0 j < p 0 j').card := by
  refine (E_card_filter_perm (p 1) _).trans ?_
  congr 1
  apply Finset.filter_congr
  intro j' _
  simp only [Equiv.symm_apply_apply]
  by_cases hj : j' = j
  · subst hj; simp
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (E_same_depth p hj h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (E_same_depth p hj h1).2 h2⟩

lemma E_count_lt {n : ℕ} (V : Finset (Fin n)) {v w : Fin n} (hv : v ∈ V) (hlt : v < w) :
    (V.filter (· < v)).card < (V.filter (· < w)).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨v, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hlt⟩
  · simp [hv, hlt]
  · simp

lemma E_count_inj {n : ℕ} (V : Finset (Fin n)) {v w : Fin n} (hv : v ∈ V) (hw : w ∈ V)
    (h : (V.filter (· < v)).card = (V.filter (· < w)).card) : v = w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := E_count_lt V hv hlt; omega
  · have := E_count_lt V hw hlt; omega

theorem heightMass_two_le (m r : ℕ) :
    heightMass 2 m r ≤ (r : ℝ) ^ (2 * m) / (m.factorial : ℝ) := by
  classical
  have hcard : Fintype.card (Orders 2 m) = m.factorial ^ 2 := by
    simp [Orders, Fintype.card_pi, Fintype.card_perm]
  have hA : (Finset.univ.filter fun p : Orders 2 m => chainLength p Finset.univ = r).card ≤
      m.factorial * (r ^ m * r ^ m) := by
    let f : Orders 2 m → Equiv.Perm (Fin m) × (Fin m → ℕ) × (Fin m → ℕ) :=
      fun p => (p 0, fun j => depth p j - 1, fun v => depth p ((p 1).symm v) - 1)
    let B := (Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ
      ((Fintype.piFinset fun _ : Fin m => Finset.range r) ×ˢ
        (Fintype.piFinset fun _ : Fin m => Finset.range r))
    have hB : B.card = m.factorial * (r ^ m * r ^ m) := by
      simp [B, Finset.card_product, Fintype.card_piFinset, Fintype.card_perm]
    rw [← hB]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp only [B, f, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ,
        Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, true_and]
      constructor
      · intro j; have := E_depth_le p j; have := E_depth_pos p j; omega
      · intro v; have := E_depth_le p ((p 1).symm v); have := E_depth_pos p ((p 1).symm v); omega
    · intro p _ q _ hpq
      simp only [f, Prod.mk.injEq] at hpq
      obtain ⟨h0, h2, h3⟩ := hpq
      have hd : ∀ j, depth p j = depth q j := by
        intro j
        have h' : depth p j - 1 = depth q j - 1 := congrFun h2 j
        have := E_depth_pos p j; have := E_depth_pos q j; omega
      have hd3 : ∀ v, depth p ((p 1).symm v) = depth q ((q 1).symm v) := by
        intro v
        have h' : depth p ((p 1).symm v) - 1 = depth q ((q 1).symm v) - 1 := congrFun h3 v
        have := E_depth_pos p ((p 1).symm v); have := E_depth_pos q ((q 1).symm v)
        omega
      have h1 : p 1 = q 1 := by
        ext j
        congr 1
        let V := Finset.univ.filter fun v => depth p ((p 1).symm v) = depth p j
        have hpV : p 1 j ∈ V := by simp [V]
        have hqV : q 1 j ∈ V := by simp [V, hd3, hd]
        apply E_count_inj V hpV hqV
        have ep := E_count p j
        have eq := E_count q j
        rw [Finset.filter_filter, Finset.filter_filter]
        rw [ep]
        have : (Finset.univ.filter fun v =>
            depth p ((p 1).symm v) = depth p j ∧ v < q 1 j) =
            (Finset.univ.filter fun v => depth q ((q 1).symm v) = depth q j ∧ v < q 1 j) := by
          apply Finset.filter_congr; intro v _; rw [hd3, hd]
        rw [this, eq]
        congr 1
        apply Finset.filter_congr; intro v _; rw [hd, hd, h0]
      funext a
      fin_cases a
      · exact h0
      · exact h1
  unfold heightMass
  rw [hcard, div_le_div_iff₀ (by positivity) (by positivity)]
  have hN : (Finset.univ.filter fun p : Orders 2 m => chainLength p Finset.univ = r).card *
      m.factorial ≤ r ^ (2 * m) * m.factorial ^ 2 := by
    calc _ ≤ m.factorial * (r ^ m * r ^ m) * m.factorial := Nat.mul_le_mul_right _ hA
      _ = r ^ (2 * m) * m.factorial ^ 2 := by ring
  exact_mod_cast hN

end Esum

theorem harm_real (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) := by
  simp [harmonic, one_div]

theorem harm_div_log :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.log n) atTop (𝓝 1) := by
    have := hlog.inv_tendsto_atTop
    simpa [one_div] using (tendsto_const_nhds (x := (1:ℝ))).add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ hn, one_mul, ← harm_real]
    calc Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast (show 0 < n by
            rcases Nat.eq_zero_or_pos n with h | h
            · subst h; simp at hn
            · exact h)) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_harmonic n
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne', ← harm_real]
    linarith [harmonic_le_one_add_log n]

theorem tendsto_log_avg (h : ℕ → ℝ) (hnn : ∀ m, 0 ≤ h m) (hs : Summable h) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (∑ m ∈ Finset.range (j + 1), h m) / ((j : ℝ) + 1))
      / Real.log n) atTop (𝓝 (∑' m, h m)) := by
  set L := ∑' m, h m
  set H : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) with hH
  set S : ℕ → ℝ := fun j => ∑ m ∈ Finset.range (j + 1), h m with hS
  have hSt : Tendsto S atTop (𝓝 L) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHtop : Tendsto H atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (Real.tendsto_log_atTop.comp
      ((tendsto_add_atTop_nat 1).comp tendsto_natCast_atTop_atTop |> fun _ =>
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    simp only [Function.comp, hH, ← harm_real]
    exact_mod_cast log_add_one_le_harmonic n
  have hg : (fun j : ℕ => (S j - L) * (1 / ((j : ℝ) + 1))) =o[atTop]
      (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    have h1 : (fun j => S j - L) =o[atTop] (fun _ => (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hSt.sub_const L)
    simpa using h1.mul_isBigO (Asymptotics.isBigO_refl (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop)
  have hsum := hg.sum_range (fun j => by positivity) hHtop
  have hdiv := hsum.tendsto_div_nhds_zero
  have hTH : Tendsto (fun n => (∑ j ∈ Finset.range n, S j / ((j : ℝ) + 1)) / H n) atTop (𝓝 L) := by
    have := hdiv.add_const L
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
    simp only [hH] at hn ⊢
    rw [div_add' _ _ _ hn.ne']
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have := hTH.mul harm_div_log
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  simp only [hH] at hn ⊢
  field_simp
  rfl

theorem le_chainLength {d n : ℕ} (p : Orders d n) (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i) :
    T.card ≤ chainLength p S := by
  classical
  unfold chainLength
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hTS, hT⟩

theorem chainLength_le {d n : ℕ} (p : Orders d n) (S : Finset (Fin n)) (b : ℕ)
    (h : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i) → T.card ≤ b) :
    chainLength p S ≤ b := by
  classical
  unfold chainLength
  refine Finset.sup_le fun T hT => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hT
  exact h T hT.1 hT.2

theorem one_le_chainLength {d m : ℕ} (p : Orders d (m + 1)) :
    1 ≤ chainLength p Finset.univ := by
  have := le_chainLength p Finset.univ {0} (Finset.subset_univ _)
    (by intro i hi j hj hij; simp at hi hj; subst hi; subst hj; exact absurd rfl hij)
  simpa using this

theorem card_orders2 (m : ℕ) : Fintype.card (Orders 2 m) = (m.factorial) ^ 2 := by
  simp [Fintype.card_pi, Fintype.card_perm]

theorem heightMass_two_zero (m : ℕ) : heightMass 2 m 0 = if m = 0 then 1 else 0 := by
  unfold heightMass
  rcases m with _ | m
  · have hall : ∀ p : Orders 2 0, chainLength p Finset.univ = 0 := fun p =>
      Nat.le_zero.mp (chainLength_le p _ 0 (fun T _ _ => by
        rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty T)]))
    have : (Finset.univ.filter fun p : Orders 2 0 => chainLength p Finset.univ = 0) =
        Finset.univ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall p]
    rw [this, Finset.card_univ]
    simp
  · have : (Finset.univ.filter fun p : Orders 2 (m + 1) => chainLength p Finset.univ = 0) =
        ∅ := by
      ext p; have := one_le_chainLength p; simp; omega
    rw [this]; simp

theorem chainLength_eq_one_iff {m : ℕ} (p : Orders 2 (m + 1)) :
    chainLength p Finset.univ = 1 ↔ p 1 = Fin.revPerm * p 0 := by
  constructor
  · intro h
    have hno : ∀ i j, ¬ Precedes p i j := by
      intro i j hp
      have := le_chainLength p Finset.univ {i, j} (Finset.subset_univ _) (by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl hp
        · exact Or.inr hp
        · exact absurd rfl hab)
      rw [Finset.card_pair hp.1, h] at this
      omega
    let g : Fin (m + 1) → Fin (m + 1) := fun u => (p 1 ((p 0).symm u)).rev
    have hg : StrictMono g := by
      intro u v huv
      set i := (p 0).symm u
      set j := (p 0).symm v
      have hij : i ≠ j := by
        intro e; apply ne_of_lt huv; simpa [i, j] using congrArg (p 0) e
      have h1 : p 0 i < p 0 j := by simpa [i, j] using huv
      have h2 : ¬ p 1 i < p 1 j := by
        intro h2; apply hno i j; refine ⟨hij, ?_⟩
        intro a; fin_cases a
        · exact h1
        · exact h2
      have h3 : p 1 i ≠ p 1 j := fun e => hij ((p 1).injective e)
      have h4 : p 1 j < p 1 i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
      show (p 1 i).rev < (p 1 j).rev
      exact Fin.rev_lt_rev.mpr h4
    have hid := hg.eq_id
    ext x
    have := congrFun hid (p 0 x)
    simp only [g, Equiv.symm_apply_apply, id] at this
    simp [Equiv.Perm.mul_apply, Fin.revPerm, ← this]
  · intro h
    have hno : ∀ i j, ¬ Precedes p i j := by
      intro i j hp
      have h0 := hp.2 0
      have h1 := hp.2 1
      rw [h] at h1
      simp [Equiv.Perm.mul_apply, Fin.revPerm] at h1
      exact absurd h0 (not_lt.mpr h1.le)
    apply le_antisymm
    · apply chainLength_le
      intro T _ hT
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      rcases hT a ha b hb hab with h' | h'
      · exact hno _ _ h'
      · exact hno _ _ h'
    · exact one_le_chainLength p

theorem heightMass_two_one (m : ℕ) :
    heightMass 2 m 1 = if m = 0 then 0 else 1 / (m.factorial : ℝ) := by
  unfold heightMass
  rcases m with _ | m
  · have hall : ∀ p : Orders 2 0, chainLength p Finset.univ = 0 := fun p =>
      Nat.le_zero.mp (chainLength_le p _ 0 (fun T _ _ => by
        rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty T)]))
    have : (Finset.univ.filter fun p : Orders 2 0 => chainLength p Finset.univ = 1) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall p,
        Finset.notMem_empty, iff_false]; omega
    rw [this]; simp
  · have : (Finset.univ.filter fun p : Orders 2 (m + 1) => chainLength p Finset.univ = 1) =
        Finset.univ.image (fun σ : Equiv.Perm (Fin (m + 1)) =>
          (![σ, Fin.revPerm * σ] : Orders 2 (m + 1))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        chainLength_eq_one_iff]
      constructor
      · intro h
        refine ⟨p 0, ?_⟩
        funext a; fin_cases a
        · rfl
        · exact h.symm
      · rintro ⟨σ, rfl⟩
        rfl
    rw [this, Finset.card_image_of_injective _ (fun σ τ h => by
      simpa using congrFun h 0), Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_orders2]
    have : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_one_ne_zero, if_false, Nat.cast_pow]
    field_simp

theorem layerConstant_one : layerConstant 1 = 1 := by
  unfold layerConstant
  simp only [Nat.sub_self, heightMass_two_zero]
  rw [tsum_ite_eq]

theorem layerConstant_two : layerConstant 2 = Real.exp 1 - 1 := by
  unfold layerConstant
  have h := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).update 0 0
  rw [← Real.exp_eq_exp_ℝ] at h
  have e1 : (fun m => heightMass 2 m (2 - 1)) =
      Function.update (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) 0 0 := by
    funext n
    rcases n with _ | n
    · simp [heightMass_two_one]
    · simp [heightMass_two_one]
  rw [e1, h.tsum_eq]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

end OMA.S_mo_143611

namespace OMA.S_mo_143611

theorem part1 (d n k : ℕ) (hk : 0 < k) :
    layerMean d (n + 1) k =
      (n + 1 : ℕ) * ∫ x in unitCube d,
        let q := ∏ a, x a
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m (k - 1) := by
  rw [layerMean_formula d n k hk]
  congr 1
  simp only
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have : ∀ x : Fin d → ℝ, (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
        heightMass d m (k - 1) = ((n.choose m : ℝ) * heightMass d m (k - 1)) *
          ((∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_term]
  · intro m _
    have : (fun x : Fin d → ℝ => (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
        heightMass d m (k - 1)) = fun x => ((n.choose m : ℝ) * heightMass d m (k - 1)) *
          ((∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) := funext fun x => by ring
    rw [this]
    exact (integrableOn_term d m (n - m)).const_mul _

theorem part2 (n k : ℕ) (hk : 0 < k) :
    layerMean 2 n k =
      ∑ j ∈ Finset.range n,
        (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1) := by
  rcases n with _ | n
  · simp [layerMean]
  rw [layerMean_formula 2 n k hk, Finset.mul_sum]
  have h1 : ∀ m ∈ Finset.range (n + 1), ((n + 1 : ℕ) : ℝ) *
      ((n.choose m : ℝ) * heightMass 2 m (k - 1) * Fd 2 m (n - m)) =
      ∑ j ∈ Finset.Ico m (n + 1), heightMass 2 m (k - 1) / ((j : ℝ) + 1) := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have := Fd_two n m hm'
    calc _ = heightMass 2 m (k - 1) * (((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) * Fd 2 m (n - m)) := by
            ring
      _ = _ := by rw [this, Finset.mul_sum]; simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl h1, Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div, Finset.range_eq_Ico]

theorem summable_hm (k : ℕ) : Summable (fun m : ℕ => heightMass 2 m (k - 1)) := by
  refine Summable.of_nonneg_of_le (fun m => heightMass_nonneg 2 m (k - 1))
    (fun m => heightMass_two_le m (k - 1)) ?_
  have := Real.summable_pow_div_factorial (((k - 1 : ℕ) : ℝ) ^ 2)
  refine this.congr fun m => ?_
  rw [← pow_mul]

end OMA.S_mo_143611

open OMA.S_mo_143611 in
theorem OMA.solution : type_of% @OMA.S_mo_143611.main := by
  refine ⟨fun d n k _ hk => part1 d n k hk, part2, fun k hk => ⟨summable_hm k, ?_⟩,
    layerConstant_one, layerConstant_two⟩
  have := tendsto_log_avg (fun m => heightMass 2 m (k - 1)) (fun m => heightMass_nonneg 2 m (k - 1))
    (summable_hm k)
  refine this.congr fun n => ?_
  rw [part2 n k hk]
