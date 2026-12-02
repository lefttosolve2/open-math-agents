import OMAStatements.S_mo_409949

open OMA.S_mo_409949

section Helpers

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

private lemma root_neg_idx (i : ι) :
    let := P.indexNeg
    P.root (-i) = -P.root i := by
  let := P.indexNeg
  change P.root (P.reflectionPerm i i) = -P.root i
  rw [P.root_reflectionPerm, P.reflection_apply_self]

private lemma weylGroupToPerm_neg (w : P.weylGroup) (i : ι) :
    let := P.indexNeg
    P.weylGroupToPerm w (-i) = -P.weylGroupToPerm w i := by
  let := P.indexNeg
  apply P.root.injective
  rw [← P.weylGroup_apply_root, root_neg_idx, smul_neg, P.weylGroup_apply_root, ← root_neg_idx]

private noncomputable def invSet (w : P.weylGroup) : Finset ι := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  exact Finset.univ.filter (fun i => b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w i))

private noncomputable def invCount (w : P.weylGroup) : ℕ :=
  (invSet P b w).card

private lemma invCount_le_posRootCount (w : P.weylGroup) :
    invCount P b w ≤ posRootCount P b := by
  classical
  unfold invCount invSet posRootCount
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

private lemma invCount_one : invCount P b 1 = 0 := by
  classical
  unfold invCount invSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  simp at hi

private lemma ofIdx_mul_self (j : ι) :
    RootPairing.weylGroup.ofIdx P j * RootPairing.weylGroup.ofIdx P j = 1 := by
  apply Subtype.ext
  change RootPairing.Equiv.reflection P j * RootPairing.Equiv.reflection P j = 1
  conv_lhs => rhs; rw [← RootPairing.Equiv.reflection_inv P j]
  exact mul_inv_cancel _

private lemma reflection_conj_perm (j i : ι) :
    RootPairing.Equiv.reflection P (P.reflectionPerm j i) =
      RootPairing.Equiv.reflection P j * RootPairing.Equiv.reflection P i *
        (RootPairing.Equiv.reflection P j)⁻¹ := by
  apply RootPairing.Equiv.weightHom_injective P
  rw [RootPairing.Equiv.reflection_inv, map_mul, map_mul]
  ext x
  simp [RootPairing.reflection_reflectionPerm]

private lemma reflection_perm_self_eq (i : ι) :
    RootPairing.Equiv.reflection P (P.reflectionPerm i i) =
      RootPairing.Equiv.reflection P i := by
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  simp [RootPairing.reflection_reflectionPerm]

private lemma weylGroup_ofIdx_conj (u : P.weylGroup) (i : ι) :
    u * RootPairing.weylGroup.ofIdx P i * u⁻¹ =
      RootPairing.weylGroup.ofIdx P (P.weylGroupToPerm u i) := by
  obtain ⟨u, hu⟩ := u
  induction hu using RootPairing.weylGroup.induction generalizing i with
  | mem j =>
    apply Subtype.ext
    simpa [RootPairing.weylGroup.ofIdx] using (reflection_conj_perm P j i).symm
  | one =>
    apply Subtype.ext
    simp [RootPairing.weylGroup.ofIdx]
  | mul x y hx hy ihx ihy =>
    have hxy : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : P.weylGroup) =
        ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hxy, map_mul, Equiv.Perm.mul_apply, ← ihx (P.weylGroupToPerm ⟨y, hy⟩ i), ← ihy i]
    group

section Crystallographic

variable [IsDomain R] [P.IsCrystallographic]

private lemma simple_pos_implies_all_pos (w : P.weylGroup)
    (hw : ∀ j ∈ b.support, b.IsPos (P.weylGroupToPerm w j))
    {i : ι} (hi : b.IsPos i) : b.IsPos (P.weylGroupToPerm w i) := by
  refine hi.induction_on_add (fun j hj => hw j hj) ?_
  intro a c d hroot ha hc
  have hroot' : P.root (P.weylGroupToPerm w d) =
      P.root (P.weylGroupToPerm w a) + P.root (P.weylGroupToPerm w c) := by
    rw [← P.weylGroup_apply_root, ← P.weylGroup_apply_root, ← P.weylGroup_apply_root,
      hroot, smul_add]
  exact ha.add (hw c hc) hroot'

private lemma simple_neg_implies_all_neg (w : P.weylGroup)
    (hw : ∀ j ∈ b.support, ¬ b.IsPos (P.weylGroupToPerm w j))
    {i : ι} (hi : b.IsPos i) : ¬ b.IsPos (P.weylGroupToPerm w i) := by
  let := P.indexNeg
  rw [← RootPairing.Base.IsPos.neg_iff_not]
  refine hi.induction_on_add (p := fun x => b.IsPos (-P.weylGroupToPerm w x)) (fun j hj => ?_) ?_
  · rw [RootPairing.Base.IsPos.neg_iff_not]
    exact hw j hj
  · intro a c d hroot ha hc
    have hc_neg : b.IsPos (-P.weylGroupToPerm w c) := by
      rw [RootPairing.Base.IsPos.neg_iff_not]
      exact hw c hc
    have hroot' : P.root (-P.weylGroupToPerm w d) =
        P.root (-P.weylGroupToPerm w a) + P.root (-P.weylGroupToPerm w c) := by
      simp only [root_neg_idx, ← P.weylGroup_apply_root, hroot, smul_add]
      abel
    exact ha.add hc_neg hroot'

variable [P.IsReduced]

private lemma ofIdx_exists_simpleWord (i : ι) :
    ∃ l : List ι, IsSimpleWord P b l (RootPairing.weylGroup.ofIdx P i) := by
  refine b.induction_reflect i
    (p := fun x => ∃ l : List ι, IsSimpleWord P b l (RootPairing.weylGroup.ofIdx P x)) ?_ ?_ ?_
  · intro a ⟨l, hmem, hprod⟩
    refine ⟨l, hmem, ?_⟩
    rw [hprod]
    apply Subtype.ext
    simpa [RootPairing.weylGroup.ofIdx] using (reflection_perm_self_eq P a).symm
  · intro a ha
    refine ⟨[a], fun k hk => by rw [List.mem_singleton.mp hk]; exact ha, by simp⟩
  · intro a j ⟨l, hmem, hprod⟩ hj
    refine ⟨[j] ++ l ++ [j], ?_, ?_⟩
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with (rfl | hk) | rfl <;> first | exact hj | exact hmem k hk
    · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, hprod]
      apply Subtype.ext
      simpa [RootPairing.weylGroup.ofIdx, RootPairing.Equiv.reflection_inv] using
        (reflection_conj_perm P j a).symm

private lemma exists_simpleWord (w : P.weylGroup) :
    ∃ l : List ι, IsSimpleWord P b l w := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact ofIdx_exists_simpleWord P b i
  | one => exact ⟨[], fun _ h => by simp at h, rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨lx, hx_mem, hx_prod⟩ := ihx
    obtain ⟨ly, hy_mem, hy_prod⟩ := ihy
    refine ⟨lx ++ ly, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with h | h
      · exact hx_mem k h
      · exact hy_mem k h
    · have hxy : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : P.weylGroup) =
          ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [hxy, List.map_append, List.prod_append, hx_prod, hy_prod]

private lemma reflectionPerm_ne_of_isPos {i j : ι} (hi : b.IsPos i) (hj : j ∈ b.support) :
    P.reflectionPerm j i ≠ j := by
  let := P.indexNeg
  intro heq
  have hself := P.reflectionPerm_self (i := j) (j := i)
  rw [heq] at hself
  have hneg : i = -j := hself.symm
  rw [hneg, RootPairing.Base.IsPos.neg_iff_not] at hi
  exact hi (b.isPos_of_mem_support hj)

private lemma isPos_reflectionPerm_iff {i j : ι} (hj : j ∈ b.support)
    (hij : i ≠ j) (hji : P.reflectionPerm j i ≠ j) :
    b.IsPos (P.reflectionPerm j i) ↔ b.IsPos i := by
  constructor
  · intro h
    simpa [P.reflectionPerm_self] using h.reflectionPerm hj hji
  · intro h
    exact h.reflectionPerm hj hij

private lemma invCount_mul_ofIdx_pos (w : P.weylGroup) {j : ι} (hj : j ∈ b.support)
    (hwj : b.IsPos (P.weylGroupToPerm w j)) :
    invCount P b (w * RootPairing.weylGroup.ofIdx P j) = invCount P b w + 1 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let := P.indexNeg
  let s := RootPairing.weylGroup.ofIdx P j
  let S₁ := invSet P b w
  let S₂ := invSet P b (w * s)
  have hj_pos : b.IsPos j := b.isPos_of_mem_support hj
  have hj2 : j ∈ S₂ := by
    simp only [S₂, invSet, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
      Equiv.Perm.mul_apply, s]
    have hperm : P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P j) j = -j := rfl
    rw [hperm, weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
    exact ⟨hj_pos, hwj⟩
  have hbij : S₁.card = (S₂.erase j).card := by
    refine Finset.card_bij (fun i _ => P.reflectionPerm j i) ?_ ?_ ?_
    · intro i hi
      simp only [S₁, invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hij : i ≠ j := by rintro rfl; exact hi.2 hwj
      have hne : P.reflectionPerm j i ≠ j := reflectionPerm_ne_of_isPos P b hi.1 hj
      simp only [S₂, invSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hne, (isPos_reflectionPerm_iff P b hj hij hne).mpr hi.1, ?_⟩
      simpa [s, map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroup.ofIdx,
        P.reflectionPerm_self] using hi.2
    · intro i₁ _ i₂ _ h
      exact (P.reflectionPerm j).injective h
    · intro i hi
      simp only [S₂, invSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hne : P.reflectionPerm j i ≠ j := reflectionPerm_ne_of_isPos P b hi.2.1 hj
      refine ⟨P.reflectionPerm j i, ?_, P.reflectionPerm_self j i⟩
      simp only [S₁, invSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(isPos_reflectionPerm_iff P b hj hi.1 hne).mpr hi.2.1, ?_⟩
      simpa [s, map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroup.ofIdx] using hi.2.2
  change S₂.card = S₁.card + 1
  rw [← Finset.card_erase_add_one hj2, hbij]

private lemma invCount_mul_ofIdx_neg (w : P.weylGroup) {j : ι} (hj : j ∈ b.support)
    (hwj : ¬ b.IsPos (P.weylGroupToPerm w j)) :
    invCount P b (w * RootPairing.weylGroup.ofIdx P j) + 1 = invCount P b w := by
  let s := RootPairing.weylGroup.ofIdx P j
  have hsq : s * s = 1 := ofIdx_mul_self P j
  have hpos : b.IsPos (P.weylGroupToPerm (w * s) j) := by
    let := P.indexNeg
    have hperm : P.weylGroupToPerm s j = -j := rfl
    rw [map_mul, Equiv.Perm.mul_apply, hperm, weylGroupToPerm_neg,
      RootPairing.Base.IsPos.neg_iff_not]
    exact hwj
  have := invCount_mul_ofIdx_pos P b (w * s) hj hpos
  rwa [mul_assoc, hsq, mul_one, eq_comm] at this

private lemma invCount_le_length {l : List ι} {w : P.weylGroup}
    (hl : IsSimpleWord P b l w) : invCount P b w ≤ l.length := by
  induction l using List.reverseRecOn generalizing w with
  | nil =>
    obtain ⟨_, rfl⟩ := hl
    simp [invCount_one]
  | append_singleton l j ih =>
    obtain ⟨hmem, hprod⟩ := hl
    have hmem_l : ∀ i ∈ l, i ∈ b.support := fun i hi => hmem i (by simp [hi])
    have hj : j ∈ b.support := hmem j (by simp)
    let w' := (l.map (RootPairing.weylGroup.ofIdx P)).prod
    have hlen : invCount P b w' ≤ l.length := ih ⟨hmem_l, rfl⟩
    have hw : w' * RootPairing.weylGroup.ofIdx P j = w := by
      simpa [w', List.map_append, List.prod_append] using hprod
    rw [← hw]
    by_cases hwj : b.IsPos (P.weylGroupToPerm w' j)
    · rw [invCount_mul_ofIdx_pos P b w' hj hwj]
      simp only [List.length_append, List.length_singleton]
      omega
    · have := invCount_mul_ofIdx_neg P b w' hj hwj
      simp only [List.length_append, List.length_singleton]
      omega

private lemma exchange_shorten :
    ∀ (l : List ι) (j : ι), (∀ i ∈ l, i ∈ b.support) → b.IsPos j →
      ¬ b.IsPos (P.weylGroupToPerm (l.map (RootPairing.weylGroup.ofIdx P)).prod j) →
      ∃ l' : List ι, l'.length < l.length ∧
        (∀ i ∈ l', i ∈ b.support) ∧
        (l'.map (RootPairing.weylGroup.ofIdx P)).prod =
          (l.map (RootPairing.weylGroup.ofIdx P)).prod * RootPairing.weylGroup.ofIdx P j
  | [], j, _, hj, hneg => by
    simp only [List.map_nil, List.prod_nil, map_one, Equiv.Perm.one_apply] at hneg
    exact False.elim (hneg hj)
  | r :: rest, j, hmem, hj, hneg => by
    have hr : r ∈ b.support := hmem r (by simp)
    have hmem_rest : ∀ i ∈ rest, i ∈ b.support := fun i hi => hmem i (by simp [hi])
    let u := (rest.map (RootPairing.weylGroup.ofIdx P)).prod
    by_cases hu : b.IsPos (P.weylGroupToPerm u j)
    · have hperm_r : P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P r) = P.reflectionPerm r := rfl
      have hsr : ¬ b.IsPos (P.reflectionPerm r (P.weylGroupToPerm u j)) := by
        simpa [u, List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, hperm_r] using hneg
      have heq : P.weylGroupToPerm u j = r := by
        by_contra hne
        exact hsr (hu.reflectionPerm hr hne)
      have hconj := weylGroup_ofIdx_conj P u j
      rw [heq] at hconj
      have hsr_sq : RootPairing.weylGroup.ofIdx P r * RootPairing.weylGroup.ofIdx P r = 1 :=
        ofIdx_mul_self P r
      have hprod_eq : RootPairing.weylGroup.ofIdx P r * u * RootPairing.weylGroup.ofIdx P j = u := by
        calc
          RootPairing.weylGroup.ofIdx P r * u * RootPairing.weylGroup.ofIdx P j
              = RootPairing.weylGroup.ofIdx P r * (u * RootPairing.weylGroup.ofIdx P j * u⁻¹) * u := by
                group
          _ = RootPairing.weylGroup.ofIdx P r * RootPairing.weylGroup.ofIdx P r * u := by
                rw [hconj]
          _ = u := by rw [hsr_sq, one_mul]
      exact ⟨rest, by simp, hmem_rest, by
        simpa [u, List.map_cons, List.prod_cons, mul_assoc] using hprod_eq.symm⟩
    · obtain ⟨rest', hlen', hmem', hprod'⟩ := exchange_shorten rest j hmem_rest hj hu
      refine ⟨r :: rest', by simp [hlen'], ?_, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact hr
        · exact hmem' i hi
      · simp only [List.map_cons, List.prod_cons, hprod', mul_assoc]

private lemma eq_one_of_invCount_zero (w : P.weylGroup) (h0 : invCount P b w = 0) : w = 1 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  by_contra hne
  obtain ⟨l, hl⟩ := exists_simpleWord P b w
  have hmin : ∃ n : ℕ, ∃ l₀ : List ι, l₀.length = n ∧ IsSimpleWord P b l₀ w :=
    ⟨l.length, l, rfl, hl⟩
  let n := Nat.find hmin
  obtain ⟨l₀, hl₀_len, hl₀_word⟩ := Nat.find_spec hmin
  change l₀.length = n at hl₀_len
  have hn_pos : 0 < n := by
    by_contra! hle
    have hn0 : n = 0 := by omega
    rw [hn0, List.length_eq_zero_iff] at hl₀_len
    subst hl₀_len
    exact hne hl₀_word.2.symm
  obtain ⟨l', j, rfl⟩ := List.eq_nil_or_concat l₀ |>.resolve_left (by
    intro heq
    rw [heq] at hl₀_len
    simp at hl₀_len
    omega)
  have hj : j ∈ b.support := hl₀_word.1 j (by simp)
  have hj_pos : b.IsPos j := b.isPos_of_mem_support hj
  have hwj : b.IsPos (P.weylGroupToPerm w j) := by
    unfold invCount invSet at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    by_contra hneg
    exact h0 (Finset.mem_univ j) ⟨hj_pos, hneg⟩
  let w' := (l'.map (RootPairing.weylGroup.ofIdx P)).prod
  have hw'j : w' * RootPairing.weylGroup.ofIdx P j = w := by
    simpa [w', List.map_append, List.prod_append] using hl₀_word.2
  have hw'neg : ¬ b.IsPos (P.weylGroupToPerm w' j) := by
    let := P.indexNeg
    have hperm : P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P j) j = -j := rfl
    have : P.weylGroupToPerm w j = -P.weylGroupToPerm w' j := by
      rw [← hw'j, map_mul, Equiv.Perm.mul_apply, hperm, weylGroupToPerm_neg]
    rw [this, RootPairing.Base.IsPos.neg_iff_not] at hwj
    exact hwj
  have hl'_mem : ∀ i ∈ l', i ∈ b.support := fun i hi => hl₀_word.1 i (by simp [hi])
  obtain ⟨l'', hlen'', hmem'', hprod''⟩ := exchange_shorten P b l' j hl'_mem hj_pos hw'neg
  rw [hw'j] at hprod''
  have hlt : l''.length < n := by
    rw [← hl₀_len, List.length_concat]
    omega
  exact Nat.find_min hmin hlt ⟨l'', rfl, hmem'', hprod''⟩

private lemma exists_word_of_invCount (n : ℕ) :
    ∀ w : P.weylGroup, invCount P b w = n →
      ∃ l : List ι, l.length = n ∧ IsSimpleWord P b l w := by
  induction n with
  | zero =>
    intro w hw
    obtain rfl := eq_one_of_invCount_zero P b w hw
    exact ⟨[], rfl, fun _ h => by simp at h, by simp⟩
  | succ n ih =>
    intro w hw
    have hex : ∃ j ∈ b.support, ¬ b.IsPos (P.weylGroupToPerm w j) := by
      by_contra! hall
      have hpos : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm w i) :=
        fun i hi => simple_pos_implies_all_pos P b w hall hi
      have h0 : invCount P b w = 0 := by
        classical
        unfold invCount invSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨hi1, hi2⟩
        exact hi2 (hpos i hi1)
      omega
    obtain ⟨j, hj, hwj⟩ := hex
    let s := RootPairing.weylGroup.ofIdx P j
    have hinv : invCount P b (w * s) = n := by
      have hstep := invCount_mul_ofIdx_neg P b w hj hwj
      change invCount P b (w * s) + 1 = invCount P b w at hstep
      omega
    obtain ⟨l', hl'_len, hl'_mem, hl'_prod⟩ := ih (w * s) hinv
    have hsq : s * s = 1 := ofIdx_mul_self P j
    refine ⟨l' ++ [j], by simp [hl'_len], ?_, ?_⟩
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact hl'_mem k hk
      · exact hj
    · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      change (l'.map (RootPairing.weylGroup.ofIdx P)).prod * s = w
      rw [hl'_prod, mul_assoc, hsq, mul_one]

private lemma hasLength_invCount (w : P.weylGroup) :
    HasLength P b w (invCount P b w) := by
  refine ⟨exists_word_of_invCount P b (invCount P b w) w rfl, ?_⟩
  intro l hl
  exact invCount_le_length P b hl

private lemma exists_longest_element :
    ∃ (w₀ : P.weylGroup) (len₀ : ℕ),
      HasLength P b w₀ len₀ ∧
      (∀ w : P.weylGroup, ∃ len : ℕ, HasLength P b w len ∧ len ≤ len₀) ∧
      len₀ = posRootCount P b := by
  let S : Set ℕ := Set.range (invCount P b)
  have hne : S.Nonempty := ⟨invCount P b 1, 1, rfl⟩
  have hbdd : BddAbove S := ⟨posRootCount P b, by rintro _ ⟨w, rfl⟩; exact invCount_le_posRootCount P b w⟩
  let m := sSup S
  have hm_mem : m ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨w₀, hw₀⟩ := hm_mem
  have hw₀_max : invCount P b w₀ = posRootCount P b := by
    by_contra hne_max
    have hex : ∃ j ∈ b.support, b.IsPos (P.weylGroupToPerm w₀ j) := by
      by_contra! hall
      have hneg : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i) :=
        fun i hi => simple_neg_implies_all_neg P b w₀ hall hi
      have heq : invCount P b w₀ = posRootCount P b := by
        classical
        unfold invCount invSet posRootCount
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact hneg i
      exact hne_max heq
    obtain ⟨j, hj, hwj⟩ := hex
    have hgt : invCount P b (w₀ * RootPairing.weylGroup.ofIdx P j) = invCount P b w₀ + 1 :=
      invCount_mul_ofIdx_pos P b w₀ hj hwj
    have hle : invCount P b (w₀ * RootPairing.weylGroup.ofIdx P j) ≤ m :=
      le_csSup hbdd ⟨w₀ * RootPairing.weylGroup.ofIdx P j, rfl⟩
    omega
  refine ⟨w₀, posRootCount P b, ?_, ?_, rfl⟩
  · simpa [hw₀_max] using hasLength_invCount P b w₀
  · intro w
    exact ⟨invCount P b w, hasLength_invCount P b w, invCount_le_posRootCount P b w⟩

end Crystallographic

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_409949.main := by
  intro L _ _ _ _ H _ b
  exact exists_longest_element (LieAlgebra.IsKilling.rootSystem H) b
