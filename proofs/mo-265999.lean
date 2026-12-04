import OMAStatements.S_mo_265999
import Mathlib

namespace OMA.X_mo_265999
open OMA.S_mo_265999 Classical

variable {a b q : ℕ} (A : Fin a → Fin b → Bool)

def Valid (M : Finset (Fin a × Fin b)) : Prop :=
  (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

variable {A}

lemma uniq1 {M : Finset (Fin a × Fin b)} (hM : Valid A M) {i i' : Fin a} {j : Fin b}
    (h : (i, j) ∈ M) (h' : (i', j) ∈ M) : i = i' := by
  by_contra hne
  have := hM.2 _ h _ h' (by simp [hne])
  exact this.2 rfl

lemma uniq2 {M : Finset (Fin a × Fin b)} (hM : Valid A M) {i : Fin a} {j j' : Fin b}
    (h : (i, j) ∈ M) (h' : (i, j') ∈ M) : j = j' := by
  by_contra hne
  have := hM.2 _ h _ h' (by simp [hne])
  exact this.1 rfl

noncomputable def Mof (c : Fin a ⊕ Fin b → Fin q) : Finset (Fin a × Fin b) :=
  Finset.univ.filter (fun e => c (Sum.inl e.1) = c (Sum.inr e.2))

lemma mem_Mof {c : Fin a ⊕ Fin b → Fin q} {e : Fin a × Fin b} :
    e ∈ Mof c ↔ c (Sum.inl e.1) = c (Sum.inr e.2) := by simp [Mof]

lemma valid_Mof {c : Fin a ⊕ Fin b → Fin q} (hc : Proper A c) : Valid A (Mof c) := by
  refine ⟨fun e he => hc.2.2 _ _ (mem_Mof.1 he), fun e he f hf hne => ⟨fun h1 => hne ?_, fun h2 => hne ?_⟩⟩
  · have he' := mem_Mof.1 he
    have hf' := mem_Mof.1 hf
    have h2 : e.2 = f.2 := hc.2.1 (show c (Sum.inr e.2) = c (Sum.inr f.2) by rw [← he', ← hf', h1])
    exact Prod.ext h1 h2
  · have he' := mem_Mof.1 he
    have hf' := mem_Mof.1 hf
    have h1 : e.1 = f.1 := hc.1 (show c (Sum.inl e.1) = c (Sum.inl f.1) by rw [he', hf', h2])
    exact Prod.ext h1 h2

abbrev T (M : Finset (Fin a × Fin b)) := {j : Fin b // ∀ i, (i, j) ∉ M}

noncomputable def fromEmb (M : Finset (Fin a × Fin b)) (e : (Fin a ⊕ T M) ↪ Fin q) :
    Fin a ⊕ Fin b → Fin q :=
  Sum.elim (fun i => e (Sum.inl i)) (fun j => if h : ∃ i, (i, j) ∈ M then e (Sum.inl h.choose)
    else e (Sum.inr ⟨j, fun i hi => h ⟨i, hi⟩⟩))

lemma fe_m {M : Finset (Fin a × Fin b)} (hM : Valid A M) (e : (Fin a ⊕ T M) ↪ Fin q)
    {i : Fin a} {j : Fin b} (h : (i, j) ∈ M) : fromEmb M e (Sum.inr j) = e (Sum.inl i) := by
  have hex : ∃ i, (i, j) ∈ M := ⟨i, h⟩
  simp only [fromEmb, Sum.elim_inr, dif_pos hex]
  rw [uniq1 hM hex.choose_spec h]

lemma fe_u {M : Finset (Fin a × Fin b)} (e : (Fin a ⊕ T M) ↪ Fin q)
    {j : Fin b} (h : ∀ i, (i, j) ∉ M) : fromEmb M e (Sum.inr j) = e (Sum.inr ⟨j, h⟩) := by
  have hex : ¬ ∃ i, (i, j) ∈ M := fun ⟨i, hi⟩ => h i hi
  simp only [fromEmb, Sum.elim_inr, dif_neg hex]

lemma fe_l {M : Finset (Fin a × Fin b)} (e : (Fin a ⊕ T M) ↪ Fin q) (i : Fin a) :
    fromEmb M e (Sum.inl i) = e (Sum.inl i) := rfl

lemma match_or (M : Finset (Fin a × Fin b)) (j : Fin b) : (∃ i, (i, j) ∈ M) ∨ ∀ i, (i, j) ∉ M := by
  by_cases h : ∃ i, (i, j) ∈ M
  · exact Or.inl h
  · push Not at h; exact Or.inr h

lemma fe_good {M : Finset (Fin a × Fin b)} (hM : Valid A M) (e : (Fin a ⊕ T M) ↪ Fin q) :
    Proper A (fromEmb M e) ∧ Mof (fromEmb M e) = M := by
  have key : ∀ i j, fromEmb M e (Sum.inl i) = fromEmb M e (Sum.inr j) → (i, j) ∈ M := by
    intro i j h
    rcases match_or M j with ⟨i0, h0⟩ | hu
    · rw [fe_l, fe_m hM e h0] at h
      have := Sum.inl_injective (e.injective h)
      rw [this]; exact h0
    · rw [fe_l, fe_u e hu] at h
      exact absurd (e.injective h) Sum.inl_ne_inr
  refine ⟨⟨?_, ?_, fun i j h => hM.1 _ (key i j h)⟩, ?_⟩
  · intro i i' h
    exact Sum.inl_injective (e.injective h)
  · intro j j' h
    simp only at h
    rcases match_or M j with ⟨i0, h0⟩ | hu <;> rcases match_or M j' with ⟨i1, h1⟩ | hu'
    · rw [fe_m hM e h0, fe_m hM e h1] at h
      have := Sum.inl_injective (e.injective h)
      subst this
      exact uniq2 hM h0 h1
    · rw [fe_m hM e h0, fe_u e hu'] at h
      exact absurd (e.injective h) Sum.inl_ne_inr
    · rw [fe_u e hu, fe_m hM e h1] at h
      exact absurd (e.injective h).symm Sum.inl_ne_inr
    · rw [fe_u e hu, fe_u e hu'] at h
      have := Sum.inr_injective (e.injective h)
      exact congrArg Subtype.val this
  · ext ⟨i, j⟩
    rw [mem_Mof]
    refine ⟨key i j, fun h => ?_⟩
    rw [fe_m hM e h]
    rfl

noncomputable def toEmb {M : Finset (Fin a × Fin b)} (c : Fin a ⊕ Fin b → Fin q)
    (hc : Proper A c ∧ Mof c = M) : (Fin a ⊕ T M) ↪ Fin q :=
  ⟨Sum.elim (fun i => c (Sum.inl i)) (fun j => c (Sum.inr j.1)), by
    intro x y h
    rcases x with i | ⟨j, hj⟩ <;> rcases y with i' | ⟨j', hj'⟩
    · exact congrArg Sum.inl (hc.1.1 h)
    · exfalso; apply hj' i; rw [← hc.2, mem_Mof]; exact h
    · exfalso; apply hj i'; rw [← hc.2, mem_Mof]; exact h.symm
    · exact congrArg Sum.inr (Subtype.ext (hc.1.2.1 h))⟩

lemma card_T {M : Finset (Fin a × Fin b)} (hM : Valid A M) : Fintype.card (T M) = b - M.card := by
  rw [Fintype.card_subtype]
  have h1 : (Finset.univ.filter (fun j : Fin b => ∀ i, (i, j) ∉ M)) = Finset.univ \ M.image Prod.snd := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      not_exists, not_and]
    constructor
    · intro h e he hej
      apply h e.1
      rw [← hej]; exact he
    · intro h i hi
      exact h _ hi rfl
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injOn]
  intro e he f hf h
  have hne : ¬ e ≠ f := fun hne => (hM.2 e he f hf hne).2 h
  push Not at hne
  exact hne

lemma card_le {M : Finset (Fin a × Fin b)} (hM : Valid A M) : M.card ≤ a ∧ M.card ≤ b := by
  constructor
  · calc M.card = (M.image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro e he f hf h
          have hne : ¬ e ≠ f := fun hne => (hM.2 e he f hf hne).1 h
          push Not at hne; exact hne
      _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
      _ = a := by simp
  · calc M.card = (M.image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro e he f hf h
          have hne : ¬ e ≠ f := fun hne => (hM.2 e he f hf hne).2 h
          push Not at hne; exact hne
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
      _ = b := by simp

lemma fiber_card {M : Finset (Fin a × Fin b)} (hM : Valid A M) (s : Finset (Fin a ⊕ Fin b → Fin q))
    (hs : ∀ c, c ∈ s ↔ Proper A c) :
    (s.filter (fun c => Mof c = M)).card = q.descFactorial (a + b - M.card) := by
  have hcard : (s.filter (fun c => Mof c = M)).card =
      (Finset.univ : Finset ((Fin a ⊕ T M) ↪ Fin q)).card := by
    refine Finset.card_bij' (fun c hc => toEmb c (by
        rw [Finset.mem_filter, hs] at hc; exact hc))
      (fun e _ => fromEmb M e) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro e _
      rw [Finset.mem_filter, hs]
      exact fe_good hM e
    · intro c hc
      rw [Finset.mem_filter, hs] at hc
      funext x
      rcases x with i | j
      · rfl
      · rcases match_or M j with ⟨i0, h0⟩ | hu
        · rw [fe_m hM _ h0]
          have := mem_Mof.1 (hc.2.symm ▸ h0 : (i0, j) ∈ Mof c)
          exact this
        · rw [fe_u _ hu]
          rfl
    · intro e _
      refine Function.Embedding.ext (fun x => ?_)
      rcases x with i | ⟨j, hj⟩
      · rfl
      · show fromEmb M e (Sum.inr j) = e (Sum.inr ⟨j, hj⟩)
        rw [fe_u e hj]
  rw [hcard, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin, card_T hM]
  congr 1
  have := (card_le hM).2
  omega

theorem part1 (a b q : ℕ) (A : Fin a → Fin b → Bool) :
    coloringCount A q = ∑ k ∈ Finset.range (min a b + 1),
      matchingCount A k * q.descFactorial (a + b - k) := by
  unfold coloringCount matchingCount
  set s := (Finset.univ.filter (Proper (q := q) A)) with hsdef
  have hs : ∀ c, c ∈ s ↔ Proper A c := by intro c; simp [s]
  set S := (Finset.univ : Finset (Fin a × Fin b)).powerset.filter (Valid A) with hS
  rw [Finset.card_eq_sum_card_fiberwise (f := Mof) (t := S) (fun c hc =>
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
      valid_Mof ((hs c).1 (Finset.mem_coe.1 hc))⟩))]
  rw [Finset.sum_congr rfl (fun M hM => fiber_card (Finset.mem_filter.1 hM).2 s hs)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (min a b + 1))
    (fun M hM => by
      have := card_le (Finset.mem_filter.1 hM).2
      rw [Finset.mem_range]; omega)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (fun M hM => by rw [(Finset.mem_filter.1 hM).2]),
    Finset.sum_const, smul_eq_mul]
  congr 1
  congr 1
  ext M
  simp only [Finset.mem_filter]
  simp only [Valid]
  tauto

theorem part2 (n : ℕ) (A : Fin n → Fin n → Bool) :
    coloringCount A n = n.factorial * permanent A := by
  unfold coloringCount permanent
  have hfac : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hfac, ← Finset.card_product]
  refine Finset.card_bij' (fun c hc =>
      (Equiv.ofBijective (fun i => c (Sum.inl i))
        (Finite.injective_iff_bijective.1 (Finset.mem_filter.1 hc).2.1),
       (Equiv.ofBijective (fun i => c (Sum.inl i))
        (Finite.injective_iff_bijective.1 (Finset.mem_filter.1 hc).2.1)).trans
       (Equiv.ofBijective (fun j => c (Sum.inr j))
        (Finite.injective_iff_bijective.1 (Finset.mem_filter.1 hc).2.2.1)).symm))
    (fun p _ => Sum.elim (fun i => p.1 i) (fun j => p.1 (p.2.symm j))) ?_ ?_ ?_ ?_
  · intro c hc
    have hp := (Finset.mem_filter.1 hc).2
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    intro i
    apply hp.2.2
    exact (Equiv.apply_symm_apply (Equiv.ofBijective (fun j => c (Sum.inr j))
      (Finite.injective_iff_bijective.1 hp.2.1)) (c (Sum.inl i))).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
    refine ⟨fun i i' h => p.1.injective h, fun j j' h => p.2.symm.injective (p.1.injective h), ?_⟩
    intro i j h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    have := p.1.injective h
    rw [this]
    have h' := hp (p.2.symm j)
    rwa [Equiv.apply_symm_apply] at h'
  · intro c hc
    funext x
    rcases x with i | j
    · simp
    · simp
  · intro p hp
    ext i
    · simp
    · simp only [Equiv.trans_apply]
      refine congrArg Fin.val ((Equiv.symm_apply_eq _).2 ?_)
      simp

end OMA.X_mo_265999

theorem OMA.solution : type_of% @OMA.S_mo_265999.main :=
  ⟨OMA.X_mo_265999.part1, OMA.X_mo_265999.part2⟩
