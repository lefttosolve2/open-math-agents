import OMAStatements.S_mo_311670

open OMA.S_mo_311670

namespace OMA.P_mo_311670

open Classical

private lemma countable_sym2_nat : Countable (Sym2 ℕ) := by
  have hsurj : Function.Surjective (fun x : ℕ × ℕ => s(x.1, x.2)) := by
    intro s
    induction s using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  exact hsurj.countable

private lemma infinite_sym2_nat : Infinite (Sym2 ℕ) := by
  refine Infinite.of_injective (fun n : ℕ => s(n, n)) ?_
  intro a b h
  dsimp at h
  have hmem : a ∈ s(b, b) := by
    rw [← h]
    simp
  simpa using hmem

private noncomputable def eSym2 : Sym2 ℕ ≃ ℕ :=
  Classical.choice <| by
    letI : Countable (Sym2 ℕ) := countable_sym2_nat
    letI : Infinite (Sym2 ℕ) := infinite_sym2_nat
    infer_instance

private noncomputable def p (s : Sym2 ℕ) : ℕ := 2 * eSym2 s

private lemma p_injective : Function.Injective p := by
  intro s₁ s₂ h
  dsimp [p] at h
  exact eSym2.injective (by omega)

private lemma p_even (s : Sym2 ℕ) : Even (p s) := ⟨eSym2 s, by dsimp [p]; omega⟩

private lemma exists_p_of_even {n : ℕ} (hn : Even n) : ∃ s, p s = n := by
  rcases hn with ⟨k, rfl⟩
  refine ⟨eSym2.symm k, ?_⟩
  dsimp [p]
  rw [eSym2.apply_symm_apply]
  omega

private def InG (X : Set ℕ) : Prop :=
  (∃ bOdd : Bool, {n : ℕ | Odd n ∧ (n ∈ X ↔ bOdd = false)}.Finite) ∧
  (∃ (F : Finset ℕ) (bBoth : Bool) (bOne : ℕ → Bool),
    (∀ a ∉ F, ∀ b ∉ F, (p s(a, b) ∈ X ↔ bBoth = true)) ∧
    (∀ a ∈ F, ∀ b ∉ F, (p s(a, b) ∈ X ↔ bOne a = true)))

private lemma inG_empty : InG ∅ := by
  refine ⟨⟨false, ?_⟩, ⟨∅, false, fun _ => false, ?_, ?_⟩⟩
  · have : {n : ℕ | Odd n ∧ (n ∈ (∅ : Set ℕ) ↔ false = false)} = ∅ := by
      ext n; simp
    rw [this]; exact Set.finite_empty
  · intro a _ b _; simp
  · intro a ha; exact absurd ha (by simp)

private lemma inG_compl {X : Set ℕ} (hX : InG X) : InG Xᶜ := by
  rcases hX with ⟨⟨bOdd, hOdd⟩, ⟨F, bBoth, bOne, hBoth, hOne⟩⟩
  refine ⟨⟨!bOdd, ?_⟩, ⟨F, !bBoth, fun a => !(bOne a), ?_, ?_⟩⟩
  · convert hOdd using 1
    ext n
    cases bOdd <;> simp
  · intro a ha b hb
    have h := hBoth a ha b hb
    cases bBoth <;> simp_all
  · intro a ha b hb
    have h := hOne a ha b hb
    cases hba : bOne a <;> simp_all

private lemma inG_univ : InG Set.univ := by
  simpa using inG_compl inG_empty

private lemma inG_singleton (x : ℕ) : InG {x} := by
  refine ⟨⟨false, ?_⟩, ?_⟩
  · refine (Set.finite_singleton x).subset ?_
    intro n hn
    simpa using hn.2
  · by_cases hx : Even x
    · rcases exists_p_of_even hx with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        refine ⟨{u, v}, false, fun _ => false, ?_, ?_⟩
        · intro a ha b hb
          simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
          intro heq
          have hs' : s(a, b) = s(u, v) := p_injective (heq.trans hs.symm)
          have ham : a ∈ s(u, v) := by rw [← hs']; simp
          simp only [Sym2.mem_iff] at ham
          exact ha (by simp [ham])
        · intro a _ b hb
          simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
          intro heq
          have hs' : s(a, b) = s(u, v) := p_injective (heq.trans hs.symm)
          have hbm : b ∈ s(u, v) := by rw [← hs']; simp
          simp only [Sym2.mem_iff] at hbm
          exact hb (by simp [hbm])
    · refine ⟨∅, false, fun _ => false, ?_, ?_⟩
      · intro a _ b _
        simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
        intro heq
        exact hx (heq ▸ p_even s(a, b))
      · intro a ha; exact absurd ha (by simp)

private lemma inG_union {X Y : Set ℕ} (hX : InG X) (hY : InG Y) : InG (X ∪ Y) := by
  rcases hX with ⟨⟨bOddX, hOddX⟩, ⟨FX, bBothX, bOneX, hBothX, hOneX⟩⟩
  rcases hY with ⟨⟨bOddY, hOddY⟩, ⟨FY, bBothY, bOneY, hBothY, hOneY⟩⟩
  refine ⟨⟨bOddX || bOddY, ?_⟩, ?_⟩
  · cases bOddX <;> cases bOddY
    · refine (hOddX.union hOddY).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq, Bool.false_or, iff_true, Set.mem_union] at hn ⊢
      rcases hn.2 with hx | hy
      · left; exact ⟨hn.1, hx⟩
      · right; exact ⟨hn.1, hy⟩
    · refine hOddY.subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq, Bool.false_or, Bool.true_eq_false, iff_false, Set.mem_union,
        not_or] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    · refine hOddX.subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq, Bool.true_or, Bool.true_eq_false, iff_false, Set.mem_union,
        not_or] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · refine hOddX.subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq, Bool.true_or, Bool.true_eq_false, iff_false, Set.mem_union,
        not_or] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
  · let effX : ℕ → Bool := fun a => if a ∈ FX then bOneX a else bBothX
    let effY : ℕ → Bool := fun a => if a ∈ FY then bOneY a else bBothY
    refine ⟨FX ∪ FY, bBothX || bBothY, fun a => effX a || effY a, ?_, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_union, not_or] at ha hb
      rw [Set.mem_union, hBothX a ha.1 b hb.1, hBothY a ha.2 b hb.2, Bool.or_eq_true]
    · intro a _ b hb
      simp only [Finset.mem_union, not_or] at hb
      have hx : p s(a, b) ∈ X ↔ effX a = true := by
        dsimp [effX]
        split_ifs with h
        · exact hOneX a h b hb.1
        · exact hBothX a h b hb.1
      have hy : p s(a, b) ∈ Y ↔ effY a = true := by
        dsimp [effY]
        split_ifs with h
        · exact hOneY a h b hb.2
        · exact hBothY a h b hb.2
      rw [Set.mem_union, hx, hy, Bool.or_eq_true]

private lemma inG_pair (a b : ℕ) : InG ({a, b} : Set ℕ) := by
  have h : ({a, b} : Set ℕ) = {a} ∪ {b} := by ext x; simp [or_comm]
  rw [h]
  exact inG_union (inG_singleton a) (inG_singleton b)

private lemma inG_of_finite {X : Set ℕ} (hX : X.Finite) : InG X := by
  refine Set.Finite.induction_on X hX inG_empty ?_
  intro a s _ _ hs
  rw [Set.insert_eq]
  exact inG_union (inG_singleton a) hs

private lemma inG_of_cofinite {X : Set ℕ} (hX : Xᶜ.Finite) : InG X := by
  simpa using inG_compl (inG_of_finite hX)

private lemma inG_biUnion_fin {I : Set ℕ} (hI : I.Finite) (g : ℕ → Set ℕ)
    (hg : ∀ i ∈ I, InG (g i)) : InG (⋃ i ∈ I, g i) := by
  revert hg
  refine Set.Finite.induction_on I hI ?_ ?_
  · intro _; simpa using inG_empty
  · intro a s _ _ ih hg
    have h1 : InG (g a) := hg a (Set.mem_insert a s)
    have h2 : InG (⋃ i ∈ s, g i) := ih (fun i hi => hg i (Set.mem_insert_of_mem a hi))
    have heq : (⋃ i ∈ insert a s, g i) = g a ∪ ⋃ i ∈ s, g i := by
      ext x; simp
    rw [heq]
    exact inG_union h1 h2

private abbrev Code := Bool × Finset ℕ × Finset ℕ × Bool × Finset ℕ × Finset (ℕ × ℕ)

private noncomputable def decode (c : Code) : Set ℕ :=
  let (bOdd, Eodd, F, bBoth, F1, F2) := c
  {n : ℕ |
    if Odd n then
      if n ∈ Eodd then bOdd = false else bOdd = true
    else
      ∃ a b, eSym2.symm (n / 2) = s(a, b) ∧
        if a ∉ F ∧ b ∉ F then bBoth = true
        else if a ∈ F ∧ b ∉ F then a ∈ F1
        else if b ∈ F ∧ a ∉ F then b ∈ F1
        else (a, b) ∈ F2 ∨ (b, a) ∈ F2}

private lemma inG_subset_range_decode : {X : Set ℕ | InG X} ⊆ Set.range decode := by
  intro X hX
  rcases hX with ⟨⟨bOdd, hOdd⟩, ⟨F, bBoth, bOne, hBoth, hOne⟩⟩
  let Eodd : Finset ℕ := hOdd.toFinset
  let F1 : Finset ℕ := F.filter (fun a => bOne a = true)
  let F2 : Finset (ℕ × ℕ) := (F ×ˢ F).filter (fun ab => p s(ab.1, ab.2) ∈ X)
  refine ⟨(bOdd, Eodd, F, bBoth, F1, F2), ?_⟩
  ext n
  simp only [decode, Set.mem_setOf_eq]
  by_cases hn : Odd n
  · simp only [if_pos hn]
    have hE : n ∈ Eodd ↔ (n ∈ X ↔ bOdd = false) := by
      simp [Eodd, hn]
    cases bOdd
    · by_cases hmem : n ∈ Eodd
      · simp [hmem, hE.mp hmem]
      · simp only [if_neg hmem, Bool.false_eq_true, false_iff]
        intro hnx
        exact hmem (hE.mpr (by simp [hnx]))
    · by_cases hmem : n ∈ Eodd
      · simp [hmem, hE.mp hmem]
      · have : n ∈ X := by
          by_contra hnx
          exact hmem (hE.mpr (by simp [hnx]))
        simp [hmem, this]
  · simp only [if_neg hn]
    have hev : Even n := Nat.not_odd_iff_even.mp hn
    have hpe : p (eSym2.symm (n / 2)) = n := by
      dsimp [p]
      rw [eSym2.apply_symm_apply]
      rcases hev with ⟨k, rfl⟩
      omega
    constructor
    · rintro ⟨a, b, hs, hcond⟩
      have hpn : p s(a, b) = n := by rw [← hs, hpe]
      rw [← hpn]
      split_ifs at hcond with h1 h2 h3
      · exact (hBoth a h1.1 b h1.2).mpr hcond
      · have hmem : bOne a = true := by
          simp [F1] at hcond
          exact hcond.2
        exact (hOne a h2.1 b h2.2).mpr hmem
      · have hmem : bOne b = true := by
          simp [F1] at hcond
          exact hcond.2
        rw [Sym2.eq_swap]
        exact (hOne b h3.1 a h3.2).mpr hmem
      · rcases hcond with h4 | h4
        · simp [F2] at h4; exact h4.2
        · simp [F2] at h4; rw [Sym2.eq_swap]; exact h4.2
    · intro hnx
      have hs := eSym2.symm (n / 2)
      obtain ⟨a, b, hab⟩ : ∃ a b, eSym2.symm (n / 2) = s(a, b) := by
        induction eSym2.symm (n / 2) using Sym2.ind with
        | _ a b => exact ⟨a, b, rfl⟩
      refine ⟨a, b, hab, ?_⟩
      have hpn : p s(a, b) ∈ X := by rwa [← hab, hpe]
      split_ifs with h1 h2 h3
      · exact (hBoth a h1.1 b h1.2).mp hpn
      · simp [F1, h2.1, (hOne a h2.1 b h2.2).mp hpn]
      · rw [Sym2.eq_swap] at hpn
        simp [F1, h3.1, (hOne b h3.1 a h3.2).mp hpn]
      · have haF : a ∈ F := by
          by_contra ha
          by_cases hb : b ∈ F
          · exact h3 ⟨hb, ha⟩
          · exact h1 ⟨ha, hb⟩
        have hbF : b ∈ F := by
          by_contra hb
          exact h2 ⟨haF, hb⟩
        left
        simp [F2, haF, hbF, hpn]

private def IsPairSet (X : Set ℕ) : Prop := ∃ a b : ℕ, X = {a, b}

private abbrev RestG := {X : Set ℕ // InG X ∧ ¬ IsPairSet X}

private lemma countable_restG : Countable RestG := by
  have hc : Set.Countable {X : Set ℕ | InG X} :=
    (Set.countable_range decode).mono inG_subset_range_decode
  haveI : Countable {X : Set ℕ // InG X} := hc.to_subtype
  exact Function.Injective.countable (f := fun x : RestG => (⟨x.1, x.2.1⟩ : {X : Set ℕ // InG X}))
    (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))

private def initSeg (k : ℕ) : Set ℕ := {t : ℕ | t ≤ k + 2}

private lemma initSeg_inG (k : ℕ) : InG (initSeg k) := by
  refine inG_of_finite ?_
  exact (Set.finite_le_nat (k + 2))

private lemma initSeg_not_pair (k : ℕ) : ¬ IsPairSet (initSeg k) := by
  rintro ⟨a, b, h⟩
  have h0 : 0 ∈ ({a, b} : Set ℕ) := by rw [← h]; simp [initSeg]
  have h1 : 1 ∈ ({a, b} : Set ℕ) := by rw [← h]; simp [initSeg]
  have h2 : 2 ∈ ({a, b} : Set ℕ) := by rw [← h]; simp [initSeg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  omega

private lemma infinite_restG : Infinite RestG := by
  refine Infinite.of_injective
    (fun k : ℕ => (⟨initSeg k, initSeg_inG k, initSeg_not_pair k⟩ : RestG)) ?_
  intro k₁ k₂ h
  have hval : initSeg k₁ = initSeg k₂ := congrArg Subtype.val h
  have h1 : k₁ + 2 ∈ initSeg k₂ := by rw [← hval]; simp [initSeg]
  have h2 : k₂ + 2 ∈ initSeg k₁ := by rw [hval]; simp [initSeg]
  simp only [initSeg, Set.mem_setOf_eq] at h1 h2
  omega

private noncomputable def qRest : ℕ ≃ RestG :=
  Classical.choice <| by
    letI : Countable RestG := countable_restG
    letI : Infinite RestG := infinite_restG
    infer_instance

private noncomputable def f (n : ℕ) : Set ℕ :=
  if Even n then {x : ℕ | x ∈ eSym2.symm (n / 2)} else (qRest (n / 2)).1

private lemma f_p (a b : ℕ) : f (p s(a, b)) = {a, b} := by
  have hev : Even (p s(a, b)) := p_even s(a, b)
  simp only [f, if_pos hev]
  have hdiv : p s(a, b) / 2 = eSym2 s(a, b) := by dsimp [p]; omega
  rw [hdiv, eSym2.symm_apply_apply]
  ext x
  simp

private lemma f_odd (k : ℕ) : f (2 * k + 1) = (qRest k).1 := by
  have hnev : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨k, rfl⟩
  simp only [f, if_neg hnev]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]

private lemma f_inG (n : ℕ) : InG (f n) := by
  by_cases hn : Even n
  · rcases exists_p_of_even hn with ⟨s, rfl⟩
    induction s using Sym2.ind with
    | _ a b => rw [f_p]; exact inG_pair a b
  · rcases Nat.not_even_iff_odd.mp hn with ⟨k, rfl⟩
    rw [f_odd]
    exact (qRest k).2.1

private lemma f_injective : Function.Injective f := by
  intro n₁ n₂ h
  by_cases h1 : Even n₁ <;> by_cases h2 : Even n₂
  · rcases exists_p_of_even h1 with ⟨s₁, rfl⟩
    rcases exists_p_of_even h2 with ⟨s₂, rfl⟩
    congr 1
    induction s₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.ind with
      | _ a₂ b₂ =>
        rw [f_p, f_p] at h
        ext x
        have hx := congrArg (x ∈ ·) h
        simpa using hx
  · rcases exists_p_of_even h1 with ⟨s₁, rfl⟩
    rcases Nat.not_even_iff_odd.mp h2 with ⟨k₂, rfl⟩
    induction s₁ using Sym2.ind with
    | _ a₁ b₁ =>
      rw [f_p, f_odd] at h
      exact absurd ⟨a₁, b₁, h.symm⟩ (qRest k₂).2.2
  · rcases Nat.not_even_iff_odd.mp h1 with ⟨k₁, rfl⟩
    rcases exists_p_of_even h2 with ⟨s₂, rfl⟩
    induction s₂ using Sym2.ind with
    | _ a₂ b₂ =>
      rw [f_odd, f_p] at h
      exact absurd ⟨a₂, b₂, h⟩ (qRest k₁).2.2
  · rcases Nat.not_even_iff_odd.mp h1 with ⟨k₁, rfl⟩
    rcases Nat.not_even_iff_odd.mp h2 with ⟨k₂, rfl⟩
    rw [f_odd, f_odd] at h
    have hq : qRest k₁ = qRest k₂ := Subtype.ext h
    have hk : k₁ = k₂ := qRest.injective hq
    omega

private lemma f_surjective_inG {X : Set ℕ} (hX : InG X) : ∃ n, f n = X := by
  by_cases hp : IsPairSet X
  · rcases hp with ⟨a, b, rfl⟩
    exact ⟨p s(a, b), f_p a b⟩
  · let k := qRest.symm ⟨X, hX, hp⟩
    refine ⟨2 * k + 1, ?_⟩
    rw [f_odd]
    exact congrArg Subtype.val (qRest.apply_symm_apply ⟨X, hX, hp⟩)

private lemma f_eq_pair_iff (m a b : ℕ) : f m = {a, b} ↔ m = p s(a, b) := by
  constructor
  · intro h
    exact f_injective (h.trans (f_p a b).symm)
  · rintro rfl
    exact f_p a b

private lemma exists_not_mem_finset (F : Finset ℕ) : ∃ c : ℕ, c ∉ F := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset F
  exact ⟨c, hc⟩

private lemma inG_setUnion {X : Set ℕ} (hX : InG X) : InG (⋃ m ∈ X, f m) := by
  rcases hX with ⟨⟨bOdd, hOdd⟩, ⟨F, bBoth, bOne, hBoth, hOne⟩⟩
  cases bOdd
  · -- bOdd = false: only finitely many odds in X
    have hXoddFin : (X ∩ {n : ℕ | Odd n}).Finite := by
      refine hOdd.subset ?_
      intro n hn
      exact ⟨hn.2, by simpa using hn.1⟩
    have hUodd : InG (⋃ m ∈ X ∩ {n : ℕ | Odd n}, f m) :=
      inG_biUnion_fin hXoddFin f (fun m _ => f_inG m)
    have hUeven : InG (⋃ m ∈ X ∩ {n : ℕ | Even n}, f m) := by
      by_cases hAllFalse : bBoth = false ∧ ∀ a ∈ F, bOne a = false
      · have hXevFin : (X ∩ {n : ℕ | Even n}).Finite := by
          refine ((F ×ˢ F).finite_toSet.image (fun ab : ℕ × ℕ => p s(ab.1, ab.2))).subset ?_
          intro n hn
          rcases exists_p_of_even hn.2 with ⟨s, rfl⟩
          induction s using Sym2.ind with
          | _ a b =>
            have haF : a ∈ F := by
              by_contra ha
              by_cases hb : b ∈ F
              · rw [Sym2.eq_swap] at hn
                have := (hOne b hb a ha).mp hn.1
                rw [hAllFalse.2 b hb] at this; contradiction
              · have := (hBoth a ha b hb).mp hn.1
                rw [hAllFalse.1] at this; contradiction
            have hbF : b ∈ F := by
              by_contra hb
              have := (hOne a haF b hb).mp hn.1
              rw [hAllFalse.2 a haF] at this; contradiction
            exact ⟨(a, b), by simp [haF, hbF], rfl⟩
        exact inG_biUnion_fin hXevFin f (fun m _ => f_inG m)
      · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, ∀ b ∉ F, p s(a₀, b) ∈ X := by
          by_cases hb : bBoth = true
          · obtain ⟨a₀, ha₀F⟩ := exists_not_mem_finset F
            exact ⟨a₀, fun b hbF => (hBoth a₀ ha₀F b hbF).mpr hb⟩
          · have hbF : bBoth = false := by cases bBoth <;> simp_all
            have hex : ∃ a ∈ F, bOne a = true := by
              by_contra hnone
              push_neg at hnone
              exact hAllFalse ⟨hbF, fun a ha => by
                cases hba : bOne a
                · rfl
                · exact absurd hba (hnone a ha)⟩
            rcases hex with ⟨a₀, ha₀F, ha₀1⟩
            exact ⟨a₀, fun b hbF => (hOne a₀ ha₀F b hbF).mpr ha₀1⟩
        refine inG_of_cofinite ?_
        refine F.finite_toSet.subset ?_
        intro b hb
        by_contra hbF
        apply hb
        refine Set.mem_biUnion (x := p s(a₀, b)) ⟨ha₀ b hbF, p_even s(a₀, b)⟩ ?_
        rw [f_p]
        simp
    have hsplit : (⋃ m ∈ X, f m) =
        (⋃ m ∈ X ∩ {n : ℕ | Odd n}, f m) ∪ (⋃ m ∈ X ∩ {n : ℕ | Even n}, f m) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hmX, hzm⟩
        by_cases hme : Even m
        · right; exact ⟨m, ⟨hmX, hme⟩, hzm⟩
        · left; exact ⟨m, ⟨hmX, Nat.not_even_iff_odd.mp hme⟩, hzm⟩
      · rintro (⟨m, ⟨hmX, _⟩, hzm⟩ | ⟨m, ⟨hmX, _⟩, hzm⟩)
        · exact ⟨m, hmX, hzm⟩
        · exact ⟨m, hmX, hzm⟩
    rw [hsplit]
    exact inG_union hUodd hUeven
  · -- bOdd = true: almost all odds are in X, so union is Set.univ
    have hEqUniv : (⋃ m ∈ X, f m) = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
      let g : ℕ → ℕ := fun k => 2 * qRest.symm ⟨initSeg (z + k), initSeg_inG (z + k), initSeg_not_pair (z + k)⟩ + 1
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ h
        have hq : qRest.symm ⟨initSeg (z + k₁), initSeg_inG (z + k₁), initSeg_not_pair (z + k₁)⟩ =
                  qRest.symm ⟨initSeg (z + k₂), initSeg_inG (z + k₂), initSeg_not_pair (z + k₂)⟩ := by
          dsimp [g] at h; omega
        have hsub := qRest.symm.injective hq
        have hval : initSeg (z + k₁) = initSeg (z + k₂) := congrArg Subtype.val hsub
        have h1 : z + k₁ + 2 ∈ initSeg (z + k₂) := by rw [← hval]; simp [initSeg]
        have h2 : z + k₂ + 2 ∈ initSeg (z + k₁) := by rw [hval]; simp [initSeg]
        simp only [initSeg, Set.mem_setOf_eq] at h1 h2
        omega
      have hpreFin : (g ⁻¹' {n : ℕ | Odd n ∧ (n ∈ X ↔ true = false)}).Finite :=
        hOdd.preimage hg_inj.injOn
      obtain ⟨k, hk⟩ : ∃ k : ℕ, g k ∉ {n : ℕ | Odd n ∧ (n ∈ X ↔ true = false)} := by
        obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset hpreFin.toFinset
        exact ⟨k, by simpa using hk⟩
      have hgk_odd : Odd (g k) := ⟨_, rfl⟩
      have hgk_mem : g k ∈ X := by
        by_contra hnot
        exact hk ⟨hgk_odd, by simp [hnot]⟩
      refine ⟨g k, hgk_mem, ?_⟩
      dsimp [g]
      rw [f_odd]
      have hval : (qRest (qRest.symm ⟨initSeg (z + k), initSeg_inG (z + k), initSeg_not_pair (z + k)⟩)).1 =
          initSeg (z + k) := congrArg Subtype.val (qRest.apply_symm_apply _)
      rw [hval]
      simp only [initSeg, Set.mem_setOf_eq]
      omega
    rw [hEqUniv]
    exact inG_univ

private lemma inG_unordRelProd {X Y : Set ℕ} (hX : InG X) (hY : InG Y) :
    InG {m : ℕ | ∃ k ∈ X, ∃ l ∈ Y, ∃ a b c : ℕ,
      f k = {a, c} ∧ f l = {c, b} ∧ f m = {a, b}} := by
  let Z := {m : ℕ | ∃ k ∈ X, ∃ l ∈ Y, ∃ a b c : ℕ,
    f k = {a, c} ∧ f l = {c, b} ∧ f m = {a, b}}
  rcases hX with ⟨_, ⟨FX, bBothX, bOneX, hBothX, hOneX⟩⟩
  rcases hY with ⟨_, ⟨FY, bBothY, bOneY, hBothY, hOneY⟩⟩
  let F : Finset ℕ := FX ∪ FY
  let effX : ℕ → Bool := fun a => if a ∈ FX then bOneX a else bBothX
  let effY : ℕ → Bool := fun a => if a ∈ FY then bOneY a else bBothY
  have hX_out : ∀ a ∉ F, ∀ b ∉ F, (p s(a, b) ∈ X ↔ bBothX = true) := by
    intro a ha b hb
    simp only [F, Finset.mem_union, not_or] at ha hb
    exact hBothX a ha.1 b hb.1
  have hY_out : ∀ a ∉ F, ∀ b ∉ F, (p s(a, b) ∈ Y ↔ bBothY = true) := by
    intro a ha b hb
    simp only [F, Finset.mem_union, not_or] at ha hb
    exact hBothY a ha.2 b hb.2
  have hX_mix : ∀ a ∈ F, ∀ b ∉ F, (p s(a, b) ∈ X ↔ effX a = true) := by
    intro a _ b hb
    simp only [F, Finset.mem_union, not_or] at hb
    dsimp [effX]
    split_ifs with h
    · exact hOneX a h b hb.1
    · exact hBothX a h b hb.1
  have hY_mix : ∀ a ∈ F, ∀ b ∉ F, (p s(a, b) ∈ Y ↔ effY a = true) := by
    intro a _ b hb
    simp only [F, Finset.mem_union, not_or] at hb
    dsimp [effY]
    split_ifs with h
    · exact hOneY a h b hb.2
    · exact hBothY a h b hb.2
  have hZ_char : ∀ a b : ℕ, p s(a, b) ∈ Z ↔
      (∃ c, p s(a, c) ∈ X ∧ p s(c, b) ∈ Y) ∨ (∃ c, p s(b, c) ∈ X ∧ p s(c, a) ∈ Y) := by
    intro a b
    constructor
    · rintro ⟨k, hk, l, hl, a', b', c, hfk, hfl, hfm⟩
      rw [f_eq_pair_iff] at hfk hfl hfm
      subst hfk hfl
      have hs : s(a, b) = s(a', b') := p_injective hfm
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨c, hk, hl⟩
      · right; exact ⟨c, hk, hl⟩
    · rintro (⟨c, hk, hl⟩ | ⟨c, hk, hl⟩)
      · exact ⟨p s(a, c), hk, p s(c, b), hl, a, b, c, f_p a c, f_p c b, f_p a b⟩
      · exact ⟨p s(b, c), hk, p s(c, a), hl, b, a, c, f_p b c, f_p c a, by rw [Sym2.eq_swap]; exact f_p b a⟩
  refine ⟨⟨false, ?_⟩, ?_⟩
  · have hemp : {n : ℕ | Odd n ∧ (n ∈ Z ↔ false = false)} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, iff_true, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hn ⟨k, _, l, _, a, b, c, _, _, hfn⟩
      rw [f_eq_pair_iff] at hfn
      subst hfn
      exact (Nat.not_odd_iff_even.mpr (p_even s(a, b))) hn
    rw [hemp]
    exact Set.finite_empty
  · let Pboth : Prop := (∃ c ∈ F, effX c = true ∧ effY c = true) ∨ (bBothX = true ∧ bBothY = true)
    let Pone : ℕ → Prop := fun a =>
      (∃ c ∈ F, p s(a, c) ∈ X ∧ effY c = true) ∨ (effX a = true ∧ bBothY = true) ∨
      (∃ c ∈ F, effX c = true ∧ p s(c, a) ∈ Y) ∨ (bBothX = true ∧ effY a = true)
    refine ⟨F, decide Pboth, fun a => decide (Pone a), ?_, ?_⟩
    · intro a ha b hb
      rw [hZ_char, decide_eq_true_eq]
      have hdir : ∀ u v : ℕ, u ∉ F → v ∉ F →
          ((∃ c, p s(u, c) ∈ X ∧ p s(c, v) ∈ Y) ↔ Pboth) := by
        intro u v hu hv
        constructor
        · rintro ⟨c, huc, hcv⟩
          by_cases hc : c ∈ F
          · left
            rw [Sym2.eq_swap] at huc
            exact ⟨c, hc, (hX_mix c hc u hu).mp huc, (hY_mix c hc v hv).mp hcv⟩
          · right
            exact ⟨(hX_out u hu c hc).mp huc, (hY_out c hc v hv).mp hcv⟩
        · rintro (⟨c, hc, hcx, hcy⟩ | ⟨hbx, hby⟩)
          · refine ⟨c, ?_, ?_⟩
            · rw [Sym2.eq_swap]; exact (hX_mix c hc u hu).mpr hcx
            · exact (hY_mix c hc v hv).mpr hcy
          · obtain ⟨c, hc⟩ := exists_not_mem_finset F
            exact ⟨c, (hX_out u hu c hc).mpr hbx, (hY_out c hc v hv).mpr hby⟩
      rw [hdir a b ha hb, hdir b a hb ha, or_self]
    · intro a ha b hb
      rw [hZ_char, decide_eq_true_eq]
      have h1 : (∃ c, p s(a, c) ∈ X ∧ p s(c, b) ∈ Y) ↔
          (∃ c ∈ F, p s(a, c) ∈ X ∧ effY c = true) ∨ (effX a = true ∧ bBothY = true) := by
        constructor
        · rintro ⟨c, hac, hcb⟩
          by_cases hc : c ∈ F
          · left; exact ⟨c, hc, hac, (hY_mix c hc b hb).mp hcb⟩
          · right; exact ⟨(hX_mix a ha c hc).mp hac, (hY_out c hc b hb).mp hcb⟩
        · rintro (⟨c, hc, hac, hcy⟩ | ⟨hax, hby⟩)
          · exact ⟨c, hac, (hY_mix c hc b hb).mpr hcy⟩
          · obtain ⟨c, hc⟩ := exists_not_mem_finset F
            exact ⟨c, (hX_mix a ha c hc).mpr hax, (hY_out c hc b hb).mpr hby⟩
      have h2 : (∃ c, p s(b, c) ∈ X ∧ p s(c, a) ∈ Y) ↔
          (∃ c ∈ F, effX c = true ∧ p s(c, a) ∈ Y) ∨ (bBothX = true ∧ effY a = true) := by
        constructor
        · rintro ⟨c, hbc, hca⟩
          by_cases hc : c ∈ F
          · left
            rw [Sym2.eq_swap] at hbc
            exact ⟨c, hc, (hX_mix c hc b hb).mp hbc, hca⟩
          · right
            rw [Sym2.eq_swap] at hca
            exact ⟨(hX_out b hb c hc).mp hbc, (hY_mix a ha c hc).mp hca⟩
        · rintro (⟨c, hc, hcx, hca⟩ | ⟨hbx, hay⟩)
          · refine ⟨c, ?_, hca⟩
            rw [Sym2.eq_swap]; exact (hX_mix c hc b hb).mpr hcx
          · obtain ⟨c, hc⟩ := exists_not_mem_finset F
            refine ⟨c, (hX_out b hb c hc).mpr hbx, ?_⟩
            rw [Sym2.eq_swap]; exact (hY_mix a ha c hc).mpr hay
      rw [h1, h2]
      dsimp [Pone]
      exact or_assoc

private inductive M : Type
  | elem : ℕ → M
  | val : ℕ → M
  | sing : ℕ → M
  | pair : ℕ → M
  | kpair : ℕ → M
  | setA : M
  | symJ : M

private noncomputable def mem : M → M → Prop
  | M.elem _, M.setA => True
  | M.elem b, M.val a => b ∈ f a
  | M.elem a, M.sing a' => a = a'
  | M.elem a, M.pair a' => a = a'
  | M.val a, M.pair a' => a = a'
  | M.sing a, M.kpair a' => a = a'
  | M.pair a, M.kpair a' => a = a'
  | M.kpair _, M.symJ => True
  | _, _ => False

private lemma mem_setA_iff (t : M) : mem t M.setA ↔ ∃ a, t = M.elem a := by
  cases t <;> simp [mem]

private lemma mem_val_iff (t : M) (a : ℕ) : mem t (M.val a) ↔ ∃ b, b ∈ f a ∧ t = M.elem b := by
  cases t <;> simp [mem]

private lemma mem_sing_iff (t : M) (a : ℕ) : mem t (M.sing a) ↔ t = M.elem a := by
  cases t <;> simp [mem]

private lemma mem_pair_iff (t : M) (a : ℕ) : mem t (M.pair a) ↔ t = M.elem a ∨ t = M.val a := by
  cases t <;> simp [mem]

private lemma mem_kpair_iff (t : M) (a : ℕ) : mem t (M.kpair a) ↔ t = M.sing a ∨ t = M.pair a := by
  cases t <;> simp [mem]

private lemma mem_symJ_iff (t : M) : mem t M.symJ ↔ ∃ a, t = M.kpair a := by
  cases t <;> simp [mem]

private lemma isPair_kpair_iff (a : ℕ) (x y : M) :
    IsPair mem (M.kpair a) x y ↔ x = M.elem a ∧ y = M.val a := by
  constructor
  · rintro ⟨u, v, hk, hu, hv⟩
    have hu_in : u = M.sing a ∨ u = M.pair a := by
      rw [← mem_kpair_iff, hk]; left; rfl
    have hu_eq : u = M.sing a := by
      rcases hu_in with h | h
      · exact h
      · subst h
        have h1 : M.elem a = x := (hu (M.elem a)).mp (by simp [mem])
        have h2 : M.val a = x := (hu (M.val a)).mp (by simp [mem])
        exact absurd (h1.trans h2.symm) (by simp)
    subst hu_eq
    have hx : x = M.elem a := ((hu (M.elem a)).mp (by simp [mem])).symm
    subst hx
    have hv_eq : v = M.pair a := by
      have hp : M.pair a = M.sing a ∨ M.pair a = v := by
        rw [← hk, mem_kpair_iff]; right; rfl
      rcases hp with h | h
      · exact absurd h (by simp)
      · exact h.symm
    subst hv_eq
    have hy : M.val a = M.elem a ∨ M.val a = y := (hv (M.val a)).mp (by simp [mem])
    rcases hy with h | h
    · exact absurd h (by simp)
    · exact ⟨rfl, h.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨M.sing a, M.pair a, ?_, ?_, ?_⟩
    · intro t; exact mem_kpair_iff t a
    · intro t; exact mem_sing_iff t a
    · intro t; exact mem_pair_iff t a

private lemma jApp_iff (x y : M) : JApp mem M.symJ x y ↔ ∃ a, x = M.elem a ∧ y = M.val a := by
  constructor
  · rintro ⟨w, hw, hpair⟩
    rw [mem_symJ_iff] at hw
    rcases hw with ⟨a, rfl⟩
    rw [isPair_kpair_iff] at hpair
    exact ⟨a, hpair⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨M.kpair a, trivial, (isPair_kpair_iff a _ _).mpr ⟨rfl, rfl⟩⟩

end OMA.P_mo_311670

open OMA.P_mo_311670 in
theorem OMA.solution : type_of% @OMA.S_mo_311670.main := by
  refine ⟨M, mem, M.symJ, M.setA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonempty A
    exact ⟨M.elem 0, trivial⟩
  · -- FieldProp
    intro x hx
    rw [mem_symJ_iff] at hx
    rcases hx with ⟨a, rfl⟩
    refine ⟨M.elem a, trivial, M.val a, ?_, (isPair_kpair_iff a _ _).mpr ⟨rfl, rfl⟩⟩
    intro t ht
    rw [mem_val_iff] at ht
    rcases ht with ⟨b, _, rfl⟩
    trivial
  · -- ExtProp
    intro a b _ _ ja jb hja hjb hext
    rw [jApp_iff] at hja hjb
    rcases hja with ⟨a', rfl, rfl⟩
    rcases hjb with ⟨b', rfl, rfl⟩
    have hf : f a' = f b' := by
      ext t
      have := hext (M.elem t)
      simpa [mem] using this
    rw [f_injective hf]
  · -- FuncProp
    intro a ha
    rw [mem_setA_iff] at ha
    rcases ha with ⟨a', rfl⟩
    refine ⟨M.val a', (jApp_iff _ _).mpr ⟨a', rfl, rfl⟩, ?_⟩
    intro b hb
    rw [jApp_iff] at hb
    rcases hb with ⟨a'', h1, rfl⟩
    cases h1
    rfl
  · -- SingletonsProp
    intro a ha
    rw [mem_setA_iff] at ha
    rcases ha with ⟨a', rfl⟩
    obtain ⟨k, hk⟩ := f_surjective_inG (inG_singleton a')
    refine ⟨M.val k, ?_, M.elem k, trivial, (jApp_iff _ _).mpr ⟨k, rfl, rfl⟩⟩
    intro x
    rw [mem_val_iff, hk]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simp at hb
      rw [hb]
    · rintro rfl
      exact ⟨a', rfl, rfl⟩
  · -- ComplementsProp
    intro a ha
    rw [mem_setA_iff] at ha
    rcases ha with ⟨a', rfl⟩
    obtain ⟨k, hk⟩ := f_surjective_inG (inG_compl (f_inG a'))
    refine ⟨M.val k, ?_, M.elem k, trivial, (jApp_iff _ _).mpr ⟨k, rfl, rfl⟩⟩
    intro x
    rw [mem_val_iff, hk]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨trivial, M.val a', (jApp_iff _ _).mpr ⟨a', rfl, rfl⟩, ?_⟩
      simpa [mem] using hb
    · rintro ⟨hxA, ja, hja, hnot⟩
      rw [mem_setA_iff] at hxA
      rcases hxA with ⟨b, rfl⟩
      rw [jApp_iff] at hja
      rcases hja with ⟨a'', h1, rfl⟩
      cases h1
      exact ⟨b, by simpa [mem] using hnot, rfl⟩
  · -- BinUnionProp
    intro a b ha hb
    rw [mem_setA_iff] at ha hb
    rcases ha with ⟨a', rfl⟩
    rcases hb with ⟨b', rfl⟩
    obtain ⟨k, hk⟩ := f_surjective_inG (inG_union (f_inG a') (f_inG b'))
    refine ⟨M.val k, ?_, M.elem k, trivial, (jApp_iff _ _).mpr ⟨k, rfl, rfl⟩⟩
    intro x
    rw [mem_val_iff, hk]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht with hta | htb
      · left; exact ⟨M.val a', (jApp_iff _ _).mpr ⟨a', rfl, rfl⟩, hta⟩
      · right; exact ⟨M.val b', (jApp_iff _ _).mpr ⟨b', rfl, rfl⟩, htb⟩
    · rintro (⟨ja, hja, hxj⟩ | ⟨jb, hjb, hxj⟩)
      · rw [jApp_iff] at hja; rcases hja with ⟨a'', h1, rfl⟩; cases h1
        rw [mem_val_iff] at hxj; rcases hxj with ⟨t, ht, rfl⟩
        exact ⟨t, Or.inl ht, rfl⟩
      · rw [jApp_iff] at hjb; rcases hjb with ⟨b'', h1, rfl⟩; cases h1
        rw [mem_val_iff] at hxj; rcases hxj with ⟨t, ht, rfl⟩
        exact ⟨t, Or.inr ht, rfl⟩
  · -- SetUnionProp
    intro x hx
    rw [mem_setA_iff] at hx
    rcases hx with ⟨x', rfl⟩
    obtain ⟨k, hk⟩ := f_surjective_inG (inG_setUnion (f_inG x'))
    refine ⟨M.val k, ?_, M.elem k, trivial, (jApp_iff _ _).mpr ⟨k, rfl, rfl⟩⟩
    intro z
    rw [mem_val_iff, hk]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Set.mem_iUnion] at ht
      rcases ht with ⟨m', hm', htm'⟩
      exact ⟨M.elem m', M.val x', M.val m',
        (jApp_iff _ _).mpr ⟨x', rfl, rfl⟩, hm',
        (jApp_iff _ _).mpr ⟨m', rfl, rfl⟩, htm'⟩
    · rintro ⟨m, jx, jm, hjx, hmjx, hjm, hzjm⟩
      rw [jApp_iff] at hjx hjm
      rcases hjx with ⟨x'', h1, rfl⟩; cases h1
      rcases hjm with ⟨m', rfl, rfl⟩
      rw [mem_val_iff] at hmjx hzjm
      rcases hmjx with ⟨m'', hm'', hmeq⟩; cases hmeq
      rcases hzjm with ⟨t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      simp only [Set.mem_iUnion]
      exact ⟨m', hm'', ht⟩
  · -- UnordRelProdProp
    intro x y hx hy
    rw [mem_setA_iff] at hx hy
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    obtain ⟨r, hr⟩ := f_surjective_inG (inG_unordRelProd (f_inG x') (f_inG y'))
    refine ⟨M.val r, ?_, M.elem r, trivial, (jApp_iff _ _).mpr ⟨r, rfl, rfl⟩⟩
    intro m
    rw [mem_val_iff, hr]
    constructor
    · rintro ⟨m', ⟨k', hk', l', hl', a', b', c', hfk', hfl', hfm'⟩, rfl⟩
      refine ⟨M.elem k', M.elem l', M.elem a', M.elem b', M.elem c',
        M.val x', M.val y', M.val k', M.val l', M.val m',
        (jApp_iff _ _).mpr ⟨x', rfl, rfl⟩,
        (jApp_iff _ _).mpr ⟨y', rfl, rfl⟩,
        hk', hl',
        (jApp_iff _ _).mpr ⟨k', rfl, rfl⟩, ?_,
        (jApp_iff _ _).mpr ⟨l', rfl, rfl⟩, ?_,
        (jApp_iff _ _).mpr ⟨m', rfl, rfl⟩, ?_⟩
      · intro t; rw [mem_val_iff, hfk']
        constructor
        · rintro ⟨u, hu, rfl⟩; simp at hu; rcases hu with rfl | rfl <;> simp
        · rintro (rfl | rfl) <;> [exact ⟨a', by simp, rfl⟩; exact ⟨c', by simp, rfl⟩]
      · intro t; rw [mem_val_iff, hfl']
        constructor
        · rintro ⟨u, hu, rfl⟩; simp at hu; rcases hu with rfl | rfl <;> simp
        · rintro (rfl | rfl) <;> [exact ⟨c', by simp, rfl⟩; exact ⟨b', by simp, rfl⟩]
      · intro t; rw [mem_val_iff, hfm']
        constructor
        · rintro ⟨u, hu, rfl⟩; simp at hu; rcases hu with rfl | rfl <;> simp
        · rintro (rfl | rfl) <;> [exact ⟨a', by simp, rfl⟩; exact ⟨b', by simp, rfl⟩]
    · rintro ⟨k, l, a, b, c, jx, jy, jk, jl, jm, hjx, hjy, hkjx, hljy, hjk, hjk_eq, hjl, hjl_eq, hjm, hjm_eq⟩
      rw [jApp_iff] at hjx hjy hjk hjl hjm
      rcases hjx with ⟨x'', h1, rfl⟩; cases h1
      rcases hjy with ⟨y'', h1, rfl⟩; cases h1
      rcases hjk with ⟨k', rfl, rfl⟩
      rcases hjl with ⟨l', rfl, rfl⟩
      rcases hjm with ⟨m', rfl, rfl⟩
      have ha_mem : mem a (M.val k') := (hjk_eq a).mpr (Or.inl rfl)
      have hc_mem : mem c (M.val k') := (hjk_eq c).mpr (Or.inr rfl)
      have hb_mem : mem b (M.val l') := (hjl_eq b).mpr (Or.inr rfl)
      rw [mem_val_iff] at ha_mem hc_mem hb_mem hkjx hljy
      rcases ha_mem with ⟨a', _, rfl⟩
      rcases hc_mem with ⟨c', _, rfl⟩
      rcases hb_mem with ⟨b', _, rfl⟩
      rcases hkjx with ⟨k'', hk'', hkeq⟩; cases hkeq
      rcases hljy with ⟨l'', hl'', hleq⟩; cases hleq
      refine ⟨m', ⟨k', hk'', l', hl'', a', b', c', ?_, ?_, ?_⟩, rfl⟩
      · ext t
        have := hjk_eq (M.elem t)
        simpa [mem] using this
      · ext t
        have := hjl_eq (M.elem t)
        simpa [mem] using this
      · ext t
        have := hjm_eq (M.elem t)
        simpa [mem] using this
  · -- InjectiveOnA
    intro a b _ _ ja jb hja hjb heq
    rw [jApp_iff] at hja hjb
    rcases hja with ⟨a', rfl, rfl⟩
    rcases hjb with ⟨b', rfl, rfl⟩
    cases heq
    rfl
