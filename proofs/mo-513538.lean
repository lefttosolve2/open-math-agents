import OMAStatements.S_mo_513538

-- Problem: Fraisse limit of the intersection-closed families of sets
-- Upstream: formal-conjectures statements/mo-513538.lean:0 (declaration OMA.S_mo_513538.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_513538

open OMA.S_mo_513538

private abbrev Task := Finset ℕ × ℕ × Finset (Finset ℕ × Finset ℕ)

private structure Stage where
  ground : Finset ℕ
  members : Finset (Finset ℕ)
  empty_mem : ∅ ∈ members
  ground_mem : ground ∈ members
  subset_ground : ∀ {S}, S ∈ members → S ⊆ ground
  inter_mem : ∀ {S T}, S ∈ members → T ∈ members → S ∩ T ∈ members

private def phi (N : ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  p.1 ∪ p.2.image (· + N)

private def validTask (st : Stage) (B : Finset ℕ) (m : ℕ)
    (E : Finset (Finset ℕ × Finset ℕ)) : Prop :=
  B ∈ st.members ∧
  (∅, ∅) ∈ E ∧
  (B, Finset.range m) ∈ E ∧
  (∀ p ∈ E, p.1 ⊆ B ∧ p.2 ⊆ Finset.range m ∧ p.1 ∈ st.members) ∧
  (∀ p ∈ E, ∀ q ∈ E, (p.1 ∩ q.1, p.2 ∩ q.2) ∈ E)

private noncomputable def step (enum : ℕ → Task) (t : ℕ) (st : Stage) : Stage := by
  classical
  let task := enum (Nat.unpair t).1
  let B := task.1
  let m := task.2.1
  let E := task.2.2
  let N := st.ground.sup id + 1
  let mAdd := if validTask st B m E then m else 0
  let EAdd := if validTask st B m E then E.image (phi N) else ∅
  let ground' := insert t (st.ground ∪ Finset.Ico N (N + mAdd))
  let members' := insert ground' (st.members ∪ EAdd)
  refine ⟨ground', members', ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ st.empty_mem)
  · exact Finset.mem_insert_self _ _
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact Finset.Subset.rfl
    · rcases Finset.mem_union.mp hS with hS | hS
      · exact (st.subset_ground hS).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · by_cases hv : validTask st B m E
        · simp only [EAdd, hv, ↓reduceIte, Finset.mem_image] at hS
          rcases hS with ⟨p, hpE, rfl⟩
          have hp := hv.2.2.2.1 p hpE
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · have hxB : x ∈ st.ground := st.subset_ground hv.1 (hp.1 hx)
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxB)
          · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
            have hj' : j < m := Finset.mem_range.mp (hp.2.1 hj)
            refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
            simp only [mAdd, hv, ↓reduceIte, Finset.mem_Ico]
            omega
        · simp only [EAdd, hv, ↓reduceIte, Finset.notMem_empty] at hS
  · intro X Y hX hY
    have hSub : ∀ Z ∈ members', Z ⊆ ground' := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact Finset.Subset.rfl
      · rcases Finset.mem_union.mp hZ with hZ | hZ
        · exact (st.subset_ground hZ).trans
            (Finset.subset_union_left.trans (Finset.subset_insert _ _))
        · by_cases hv : validTask st B m E
          · simp only [EAdd, hv, ↓reduceIte, Finset.mem_image] at hZ
            rcases hZ with ⟨p, hpE, rfl⟩
            have hp := hv.2.2.2.1 p hpE
            intro x hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (st.subset_ground hv.1 (hp.1 hx)))
            · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
              have hj' : j < m := Finset.mem_range.mp (hp.2.1 hj)
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              simp only [mAdd, hv, ↓reduceIte, Finset.mem_Ico]
              omega
          · simp only [EAdd, hv, ↓reduceIte, Finset.notMem_empty] at hZ
    have hOld : ∀ Z ∈ members', Z ∩ st.ground ∈ st.members := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZ
      · have hsub : st.ground ⊆ ground' :=
          Finset.subset_union_left.trans (Finset.subset_insert _ _)
        rw [Finset.inter_eq_right.mpr hsub]
        exact st.ground_mem
      · rcases Finset.mem_union.mp hZ with hZ | hZ
        · rw [Finset.inter_eq_left.mpr (st.subset_ground hZ)]
          exact hZ
        · by_cases hv : validTask st B m E
          · simp only [EAdd, hv, ↓reduceIte, Finset.mem_image] at hZ
            rcases hZ with ⟨p, hpE, rfl⟩
            have hp := hv.2.2.2.1 p hpE
            have heq : phi N p ∩ st.ground = p.1 := by
              ext x
              simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hx | ⟨j, _, rfl⟩, hxG⟩
                · exact hx
                · have hle : j + N ≤ st.ground.sup id := Finset.le_sup (f := id) hxG
                  simp only [N] at hle
                  omega
              · intro hx
                exact ⟨Or.inl hx, st.subset_ground hv.1 (hp.1 hx)⟩
            rw [heq]
            exact hp.2.2
          · simp only [EAdd, hv, ↓reduceIte, Finset.notMem_empty] at hZ
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · rw [Finset.inter_eq_right.mpr (hSub Y hY)]
      exact hY
    · rcases Finset.mem_insert.mp hY with rfl | hY'
      · rw [Finset.inter_eq_left.mpr (hSub X hX)]
        exact hX
      · rcases Finset.mem_union.mp hX' with hX1 | hX1
        · have hYg := hOld Y hY
          have hsubX : X ⊆ st.ground := st.subset_ground hX1
          have heq : X ∩ Y = X ∩ (Y ∩ st.ground) := by
            ext z
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hzX, hzY⟩
              exact ⟨hzX, hzY, hsubX hzX⟩
            · rintro ⟨hzX, hzY, _⟩
              exact ⟨hzX, hzY⟩
          rw [heq]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (st.inter_mem hX1 hYg))
        · rcases Finset.mem_union.mp hY' with hY1 | hY1
          · have hXg := hOld X hX
            have hsubY : Y ⊆ st.ground := st.subset_ground hY1
            have heq : X ∩ Y = (X ∩ st.ground) ∩ Y := by
              ext z
              simp only [Finset.mem_inter]
              constructor
              · rintro ⟨hzX, hzY⟩
                exact ⟨⟨hzX, hsubY hzY⟩, hzY⟩
              · rintro ⟨⟨hzX, _⟩, hzY⟩
                exact ⟨hzX, hzY⟩
            rw [heq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (st.inter_mem hXg hY1))
          · by_cases hv : validTask st B m E
            · simp only [EAdd, hv, ↓reduceIte, Finset.mem_image] at hX1 hY1
              rcases hX1 with ⟨p, hpE, rfl⟩
              rcases hY1 with ⟨q, hqE, rfl⟩
              have hp := hv.2.2.2.1 p hpE
              have hq := hv.2.2.2.1 q hqE
              have heq : phi N p ∩ phi N q = phi N (p.1 ∩ q.1, p.2 ∩ q.2) := by
                ext z
                simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
                constructor
                · rintro ⟨hz1 | ⟨j1, hj1, rfl⟩, hz2 | ⟨j2, hj2, hEq⟩⟩
                  · exact Or.inl ⟨hz1, hz2⟩
                  · have hle : z ≤ st.ground.sup id :=
                      Finset.le_sup (f := id) (st.subset_ground hv.1 (hp.1 hz1))
                    have hN : N = st.ground.sup id + 1 := rfl
                    omega
                  · have hle : j1 + N ≤ st.ground.sup id :=
                      Finset.le_sup (f := id) (st.subset_ground hv.1 (hq.1 hz2))
                    simp only [N] at hle
                    omega
                  · have hj : j1 = j2 := by omega
                    subst hj
                    exact Or.inr ⟨j1, ⟨hj1, hj2⟩, rfl⟩
                · rintro (⟨hz1, hz2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
                  · exact ⟨Or.inl hz1, Or.inl hz2⟩
                  · exact ⟨Or.inr ⟨j, hj1, rfl⟩, Or.inr ⟨j, hj2, rfl⟩⟩
              rw [heq]
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              simp only [EAdd, hv, ↓reduceIte, Finset.mem_image]
              exact ⟨(p.1 ∩ q.1, p.2 ∩ q.2), hv.2.2.2.2 p hpE q hqE, rfl⟩
            · simp only [EAdd, hv, ↓reduceIte, Finset.notMem_empty] at hX1

private noncomputable def seq (enum : ℕ → Task) : ℕ → Stage
  | 0 => ⟨∅, {∅}, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      fun h => by simp at h; subst h; exact Finset.Subset.rfl,
      fun h1 h2 => by simp at h1 h2; subst h1; subst h2; simp⟩
  | t + 1 => step enum t (seq enum t)

private lemma step_ground_subset (enum : ℕ → Task) (t : ℕ) (st : Stage) :
    st.ground ⊆ (step enum t st).ground := by
  classical
  dsimp [step]
  exact Finset.subset_union_left.trans (Finset.subset_insert _ _)

private lemma step_members_subset (enum : ℕ → Task) (t : ℕ) (st : Stage) :
    st.members ⊆ (step enum t st).members := by
  classical
  dsimp [step]
  exact Finset.subset_union_left.trans (Finset.subset_insert _ _)

private lemma step_mem_ground (enum : ℕ → Task) (t : ℕ) (st : Stage) :
    t ∈ (step enum t st).ground := by
  classical
  dsimp [step]
  exact Finset.mem_insert_self _ _

private lemma step_inter_old (enum : ℕ → Task) (t : ℕ) (st : Stage)
    {Z : Finset ℕ} (hZ : Z ∈ (step enum t st).members) :
    Z ∩ st.ground ∈ st.members := by
  classical
  dsimp [step] at hZ
  set task := enum (Nat.unpair t).1
  set B := task.1
  set m := task.2.1
  set E := task.2.2
  set N := st.ground.sup id + 1
  rcases Finset.mem_insert.mp hZ with rfl | hZ
  · rw [Finset.inter_eq_right.mpr (Finset.subset_union_left.trans (Finset.subset_insert _ _))]
    exact st.ground_mem
  · rcases Finset.mem_union.mp hZ with hZ | hZ
    · rw [Finset.inter_eq_left.mpr (st.subset_ground hZ)]
      exact hZ
    · by_cases hv : validTask st B m E
      · simp only [hv, ↓reduceIte, Finset.mem_image] at hZ
        rcases hZ with ⟨p, hpE, rfl⟩
        have hp := hv.2.2.2.1 p hpE
        have heq : phi N p ∩ st.ground = p.1 := by
          ext x
          simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hx | ⟨j, _, rfl⟩, hxG⟩
            · exact hx
            · have hle : j + N ≤ st.ground.sup id := Finset.le_sup (f := id) hxG
              simp only [N] at hle
              omega
          · intro hx
            exact ⟨Or.inl hx, st.subset_ground hv.1 (hp.1 hx)⟩
        rw [heq]
        exact hp.2.2
      · simp only [hv, ↓reduceIte, Finset.notMem_empty] at hZ

private lemma seq_ground_mono (enum : ℕ → Task) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (seq enum t₁).ground ⊆ (seq enum t₂).ground := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (step_ground_subset enum _ _)

private lemma seq_members_mono (enum : ℕ → Task) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (seq enum t₁).members ⊆ (seq enum t₂).members := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (step_members_subset enum _ _)

private lemma seq_inter_old (enum : ℕ → Task) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    {Z : Finset ℕ} (hZ : Z ∈ (seq enum t₂).members) :
    Z ∩ (seq enum t₁).ground ∈ (seq enum t₁).members := by
  revert Z
  induction h with
  | refl =>
    intro Z hZ
    rw [Finset.inter_eq_left.mpr ((seq enum t₁).subset_ground hZ)]
    exact hZ
  | @step k hk ih =>
    intro Z hZ
    have h1 : Z ∩ (seq enum k).ground ∈ (seq enum k).members :=
      step_inter_old enum k (seq enum k) hZ
    have h2 := ih h1
    have heq : (Z ∩ (seq enum k).ground) ∩ (seq enum t₁).ground =
        Z ∩ (seq enum t₁).ground := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨hxZ, _⟩, hx1⟩
        exact ⟨hxZ, hx1⟩
      · rintro ⟨hxZ, hx1⟩
        exact ⟨⟨hxZ, seq_ground_mono enum hk hx1⟩, hx1⟩
    rwa [heq] at h2

private def familySet (enum : ℕ → Task) : Set (Finset ℕ) :=
  {S | ∃ t, S ∈ (seq enum t).members}

private lemma mem_stage_of_subset_ground (enum : ℕ → Task) (t : ℕ) {S : Finset ℕ}
    (hSU : S ∈ familySet enum) (hsub : S ⊆ (seq enum t).ground) :
    S ∈ (seq enum t).members := by
  rcases hSU with ⟨t', ht'⟩
  have hk1 : t ≤ max t t' := le_max_left t t'
  have hk2 : t' ≤ max t t' := le_max_right t t'
  have hmem := seq_inter_old enum hk1 (seq_members_mono enum hk2 ht')
  rwa [Finset.inter_eq_left.mpr hsub] at hmem

private lemma extension_prop (enum : ℕ → Task) (henum : Function.Surjective enum) :
    ∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
      ∀ B ∈ familySet enum, ∀ f : LocalIso (F.members : Set (Finset ℕ)) (familySet enum) S B,
        ∃ C ∈ familySet enum, ∃ g : LocalIso (F.members : Set (Finset ℕ)) (familySet enum) A C,
          Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  intro A F S hSF B ⟨t₀, ht₀⟩ f
  let m := (A \ S).card
  let e : ↥(A \ S) ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe (A \ S))
  let P : Finset ℕ → Finset ℕ := fun T => (T ∩ S).image f.pointMap
  let Q : Finset ℕ → Finset ℕ := fun T =>
    ((A \ S).attach.filter (fun x => x.1 ∈ T)).image (fun x => (e x).val)
  let E : Finset (Finset ℕ × Finset ℕ) := F.members.image (fun T => (P T, Q T))
  obtain ⟨idx, hidx⟩ := henum (B, m, E)
  let t := Nat.pair idx t₀
  have ht₀t : t₀ ≤ t := Nat.right_le_pair idx t₀
  have hBt : B ∈ (seq enum t).members := seq_members_mono enum ht₀t ht₀
  have hPA : P A = B := by
    have hAS : A ∩ S = S := Finset.inter_eq_right.mpr (F.subset_ground hSF)
    dsimp [P]
    rw [hAS]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact f.bijOn.mapsTo hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := f.bijOn.surjOn hy
      exact ⟨x, hx, rfl⟩
  have hQA : Q A = Finset.range m := by
    ext j
    simp only [Q, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact (e x).isLt
    · intro hj
      refine ⟨e.symm ⟨j, hj⟩, ?_, ?_⟩
      · exact (Finset.mem_sdiff.mp (e.symm ⟨j, hj⟩).2).1
      · simp
  have hP0 : P ∅ = ∅ := by simp [P]
  have hQ0 : Q ∅ = ∅ := by simp [Q]
  have hP_inter : ∀ T₁ T₂, P (T₁ ∩ T₂) = P T₁ ∩ P T₂ := by
    intro T₁ T₂
    ext y
    simp only [P, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨⟨hx1, hx2⟩, hxS⟩, rfl⟩
      exact ⟨⟨x, ⟨hx1, hxS⟩, rfl⟩, ⟨x, ⟨hx2, hxS⟩, rfl⟩⟩
    · rintro ⟨⟨x₁, ⟨hx₁T, hx₁S⟩, hfx₁⟩, ⟨x₂, ⟨hx₂T, hx₂S⟩, hfx₂⟩⟩
      have heq : x₁ = x₂ := f.bijOn.injOn hx₁S hx₂S (hfx₁.trans hfx₂.symm)
      subst heq
      exact ⟨x₁, ⟨⟨hx₁T, hx₂T⟩, hx₁S⟩, hfx₁⟩
  have hQ_inter : ∀ T₁ T₂, Q (T₁ ∩ T₂) = Q T₁ ∩ Q T₂ := by
    intro T₁ T₂
    ext j
    simp only [Q, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    · rintro ⟨⟨x₁, hx₁, hj₁⟩, ⟨x₂, hx₂, hj₂⟩⟩
      have heq : x₁ = x₂ := e.injective (Fin.ext (hj₁.trans hj₂.symm))
      subst heq
      exact ⟨x₁, ⟨hx₁, hx₂⟩, hj₁⟩
  have hv : validTask (seq enum t) B m E := by
    refine ⟨hBt, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨∅, F.empty_mem, by simp [hP0, hQ0]⟩
    · exact Finset.mem_image.mpr ⟨A, F.ground_mem, by simp [hPA, hQA]⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨T, hTF, rfl⟩
      have hTS : T ∩ S ∈ F.members := F.inter_mem hTF hSF
      have hPT_sub : P T ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact f.bijOn.mapsTo (Finset.mem_inter.mp hx).2
      have hPT_U : P T ∈ familySet enum :=
        (f.mem_iff (T ∩ S) Finset.inter_subset_right).mp hTS
      have hPT_mem : P T ∈ (seq enum t).members :=
        mem_stage_of_subset_ground enum t hPT_U
          (hPT_sub.trans ((seq enum t).subset_ground hBt))
      have hQT_sub : Q T ⊆ Finset.range m := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
        exact Finset.mem_range.mpr (e x).isLt
      exact ⟨hPT_sub, hQT_sub, hPT_mem⟩
    · intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨T₂, hT₂, rfl⟩
      refine Finset.mem_image.mpr ⟨T₁ ∩ T₂, F.inter_mem hT₁ hT₂, ?_⟩
      ext <;> simp [hP_inter, hQ_inter]
  let N := (seq enum t).ground.sup id + 1
  let C := B ∪ Finset.Ico N (N + m)
  have hC_step : C ∈ (seq enum (t + 1)).members := by
    change C ∈ (step enum t (seq enum t)).members
    classical
    dsimp [step]
    rw [Nat.unpair_pair, hidx]
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    simp only [hv, ↓reduceIte, Finset.mem_image]
    refine ⟨(B, Finset.range m), Finset.mem_image.mpr ⟨A, F.ground_mem, by simp [hPA, hQA]⟩, ?_⟩
    ext x
    simp only [phi, C, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (hx | ⟨j, hj, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (hx | ⟨h1, h2⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨x - N, by omega, by omega⟩
  have hC_U : C ∈ familySet enum := ⟨t + 1, hC_step⟩
  let gMap : ℕ → ℕ := fun x =>
    if x ∈ S then f.pointMap x
    else if h : x ∈ A \ S then N + (e ⟨x, h⟩).val
    else x
  have hEqOn : Set.EqOn gMap f.pointMap (S : Set ℕ) := by
    intro x hx
    simp only [gMap, Finset.mem_coe.mp hx, ↓reduceIte]
  have hg_img : ∀ T : Finset ℕ, T ⊆ A → T.image gMap = phi N (P T, Q T) := by
    intro T hTA
    ext y
    simp only [phi, Finset.mem_image, Finset.mem_union, Q, Finset.mem_filter,
      Finset.mem_attach, true_and, P, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxT, rfl⟩
      by_cases hxS : x ∈ S
      · left
        refine ⟨x, ⟨hxT, hxS⟩, ?_⟩
        simp only [gMap, hxS, ↓reduceIte]
      · right
        have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hTA hxT, hxS⟩
        refine ⟨(e ⟨x, hxAS⟩).val, ⟨⟨x, hxAS⟩, hxT, rfl⟩, ?_⟩
        simp only [gMap, hxS, ↓reduceIte, hxAS, ↓reduceDIte, add_comm]
    · rintro (⟨x, ⟨hxT, hxS⟩, rfl⟩ | ⟨j, ⟨⟨x, hxAS⟩, hxT, rfl⟩, rfl⟩)
      · exact ⟨x, hxT, by simp [gMap, hxS]⟩
      · have hxS : x ∉ S := (Finset.mem_sdiff.mp hxAS).2
        refine ⟨x, hxT, ?_⟩
        simp only [gMap, hxS, ↓reduceIte, hxAS, ↓reduceDIte, add_comm]
  have hBij : Set.BijOn gMap (A : Set ℕ) (C : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hxA
      simp only [Finset.mem_coe] at hxA ⊢
      by_cases hxS : x ∈ S
      · simp only [gMap, hxS, ↓reduceIte]
        exact Finset.mem_union_left _ (f.bijOn.mapsTo hxS)
      · have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hxA, hxS⟩
        simp only [gMap, hxS, ↓reduceIte, hxAS, ↓reduceDIte]
        refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, ?_⟩)
        have := (e ⟨x, hxAS⟩).isLt
        omega
    · intro x₁ hx₁ x₂ hx₂ hfx
      simp only [Finset.mem_coe] at hx₁ hx₂
      by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S
      · simp only [gMap, h1, h2, ↓reduceIte] at hfx
        exact f.bijOn.injOn h1 h2 hfx
      · have h2' : x₂ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₂, h2⟩
        simp only [gMap, h1, h2, ↓reduceIte, h2', ↓reduceDIte] at hfx
        have hfB : f.pointMap x₁ ∈ B := f.bijOn.mapsTo h1
        have hle : f.pointMap x₁ ≤ (seq enum t).ground.sup id :=
          Finset.le_sup (f := id) ((seq enum t).subset_ground hBt hfB)
        change f.pointMap x₁ ≤ N - 1 at hle
        omega
      · have h1' : x₁ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₁, h1⟩
        simp only [gMap, h1, h2, ↓reduceIte, h1', ↓reduceDIte] at hfx
        have hfB : f.pointMap x₂ ∈ B := f.bijOn.mapsTo h2
        have hle : f.pointMap x₂ ≤ (seq enum t).ground.sup id :=
          Finset.le_sup (f := id) ((seq enum t).subset_ground hBt hfB)
        change f.pointMap x₂ ≤ N - 1 at hle
        omega
      · have h1' : x₁ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₁, h1⟩
        have h2' : x₂ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₂, h2⟩
        simp only [gMap, h1, h2, ↓reduceIte, h1', h2', ↓reduceDIte] at hfx
        have hval : (e ⟨x₁, h1'⟩).val = (e ⟨x₂, h2'⟩).val := by omega
        have heq : (⟨x₁, h1'⟩ : ↥(A \ S)) = ⟨x₂, h2'⟩ := e.injective (Fin.ext hval)
        exact congrArg Subtype.val heq
    · intro y hyC
      simp only [Finset.mem_coe, C, Finset.mem_union, Finset.mem_Ico] at hyC
      rcases hyC with hyB | ⟨h1, h2⟩
      · obtain ⟨x, hxS, rfl⟩ := f.bijOn.surjOn hyB
        exact ⟨x, F.subset_ground hSF hxS, by simp [gMap, Finset.mem_coe.mp hxS]⟩
      · let j : Fin m := ⟨y - N, by omega⟩
        let x := e.symm j
        have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
        have hxA : x.1 ∈ A := (Finset.mem_sdiff.mp x.2).1
        refine ⟨x.1, hxA, ?_⟩
        simp only [gMap, hxS, ↓reduceIte, x.2, ↓reduceDIte]
        have he : e ⟨x.1, x.2⟩ = j := e.apply_symm_apply j
        rw [he]
        simp only [j]
        omega
  have hmem_iff : ∀ T : Finset ℕ, T ⊆ A → (T ∈ F.members ↔ T.image gMap ∈ familySet enum) := by
    intro T hTA
    constructor
    · intro hTF
      refine ⟨t + 1, ?_⟩
      change T.image gMap ∈ (step enum t (seq enum t)).members
      classical
      dsimp [step]
      rw [Nat.unpair_pair, hidx]
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      simp only [hv, ↓reduceIte, Finset.mem_image]
      refine ⟨(P T, Q T), Finset.mem_image.mpr ⟨T, hTF, rfl⟩, ?_⟩
      exact (hg_img T hTA).symm
    · intro hTU
      have hTC : T.image gMap ⊆ C := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
        exact hBij.mapsTo (hTA hxT)
      have hC_sub_g : C ⊆ (seq enum (t + 1)).ground :=
        (seq enum (t + 1)).subset_ground hC_step
      have hT_step : T.image gMap ∈ (seq enum (t + 1)).members :=
        mem_stage_of_subset_ground enum (t + 1) hTU (hTC.trans hC_sub_g)
      change T.image gMap ∈ (step enum t (seq enum t)).members at hT_step
      classical
      dsimp [step] at hT_step
      rw [Nat.unpair_pair, hidx] at hT_step
      rcases Finset.mem_insert.mp hT_step with hgr | hT_step
      · have hCA : C = A.image gMap := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · intro hyC
            obtain ⟨x, hxA, rfl⟩ := hBij.surjOn hyC
            exact ⟨x, hxA, rfl⟩
          · rintro ⟨x, hxA, rfl⟩
            exact hBij.mapsTo hxA
        have heq_img : T.image gMap = A.image gMap := by
          have hgr' : (insert t ((seq enum t).ground ∪
              Finset.Ico N (N + if validTask (seq enum t) B m E then m else 0))) =
              (seq enum (t + 1)).ground := by
            change _ = (step enum t (seq enum t)).ground
            classical
            dsimp [step]
            rw [Nat.unpair_pair, hidx]
          rw [hgr'] at hgr
          have hCA_sub : C ⊆ T.image gMap := by rw [hgr]; exact hC_sub_g
          exact (Finset.Subset.antisymm hCA_sub hTC).symm.trans hCA
        have hTA_eq : T = A := by
          ext x
          constructor
          · intro hx; exact hTA hx
          · intro hx
            have hximg : gMap x ∈ T.image gMap := by
              rw [heq_img]; exact Finset.mem_image_of_mem _ hx
            rcases Finset.mem_image.mp hximg with ⟨x', hx'T, hfx'⟩
            have heqx : x' = x := hBij.injOn (hTA hx'T) hx hfx'
            rwa [← heqx]
        rw [hTA_eq]
        exact F.ground_mem
      · rcases Finset.mem_union.mp hT_step with hOld | hNew
        · have hTS : T ⊆ S := by
            intro x hxT
            by_contra hxS
            have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hTA hxT, hxS⟩
            have hximg : gMap x ∈ (seq enum t).ground :=
              (seq enum t).subset_ground hOld (Finset.mem_image_of_mem _ hxT)
            have hle : gMap x ≤ (seq enum t).ground.sup id :=
              Finset.le_sup (f := id) hximg
            simp only [gMap, hxS, ↓reduceIte, hxAS, ↓reduceDIte] at hle
            omega
          have himg_eq : T.image gMap = T.image f.pointMap := by
            refine Finset.image_congr ?_
            intro x hxT
            exact hEqOn (hTS hxT)
          have hfU : T.image f.pointMap ∈ familySet enum := by
            rw [← himg_eq]
            exact ⟨t, hOld⟩
          exact (f.mem_iff T hTS).mpr hfU
        · simp only [hv, ↓reduceIte, Finset.mem_image] at hNew
          rcases hNew with ⟨⟨p₁, p₂⟩, hpE, hphi⟩
          rcases Finset.mem_image.mp hpE with ⟨T', hT'F, hpT'⟩
          have hpT'_eq : (p₁, p₂) = (P T', Q T') := hpT'.symm
          rw [hpT'_eq, ← hg_img T' (F.subset_ground hT'F)] at hphi
          have hTT' : T = T' := by
            ext x
            constructor
            · intro hxT
              have hximg : gMap x ∈ T'.image gMap := by
                rw [hphi]; exact Finset.mem_image_of_mem _ hxT
              rcases Finset.mem_image.mp hximg with ⟨x', hx'T', hfx'⟩
              have heqx : x' = x := hBij.injOn (F.subset_ground hT'F hx'T') (hTA hxT) hfx'
              rwa [← heqx]
            · intro hxT'
              have hximg : gMap x ∈ T.image gMap := by
                rw [← hphi]; exact Finset.mem_image_of_mem _ hxT'
              rcases Finset.mem_image.mp hximg with ⟨x', hx'T, hfx'⟩
              have heqx : x' = x := hBij.injOn (hTA hx'T) (F.subset_ground hT'F hxT') hfx'
              rwa [← heqx]
          rwa [hTT']
  exact ⟨C, hC_U, ⟨gMap, hBij, hmem_iff⟩, hEqOn⟩

private noncomputable def localIsoSymm {U : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U U A B) : LocalIso U U B A := by
  classical
  let invMap : ℕ → ℕ := fun y =>
    if h : y ∈ (B : Set ℕ) then Classical.choose (f.bijOn.surjOn h) else 0
  have hRight : ∀ {y : ℕ}, y ∈ (B : Set ℕ) → invMap y ∈ (A : Set ℕ) ∧ f.pointMap (invMap y) = y := by
    intro y hy
    simp only [invMap, hy, ↓reduceDIte]
    exact Classical.choose_spec (f.bijOn.surjOn hy)
  have hLeft : ∀ {x : ℕ}, x ∈ (A : Set ℕ) → invMap (f.pointMap x) = x := by
    intro x hx
    have hfx : f.pointMap x ∈ (B : Set ℕ) := f.bijOn.mapsTo hx
    have hr := hRight hfx
    exact f.bijOn.injOn hr.1 hx hr.2
  have hBij : Set.BijOn invMap (B : Set ℕ) (A : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact (hRight hy).1
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (hRight hy₁).2
      have h2 := (hRight hy₂).2
      rw [← h1, ← h2, heq]
    · intro x hx
      exact ⟨f.pointMap x, f.bijOn.mapsTo hx, hLeft hx⟩
  have hmem : ∀ T : Finset ℕ, T ⊆ B → (T ∈ U ↔ T.image invMap ∈ U) := by
    intro T hTB
    let S := T.image invMap
    have hSA : S ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
      exact hBij.mapsTo (hTB hyT)
    have hST : S.image f.pointMap = T := by
      ext y
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y', hy'T, rfl⟩, rfl⟩
        rw [(hRight (hTB hy'T)).2]
        exact hy'T
      · intro hyT
        exact ⟨invMap y, ⟨y, hyT, rfl⟩, (hRight (hTB hyT)).2⟩
    have hiff := f.mem_iff S hSA
    rw [hST] at hiff
    exact hiff.symm
  exact ⟨invMap, hBij, hmem⟩

private lemma localIsoSymm_apply_left {U : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U U A B) {x : ℕ} (hx : x ∈ (A : Set ℕ)) :
    (localIsoSymm f).pointMap (f.pointMap x) = x := by
  have hfx : f.pointMap x ∈ (B : Set ℕ) := f.bijOn.mapsTo hx
  have hmem : (localIsoSymm f).pointMap (f.pointMap x) ∈ (A : Set ℕ) :=
    (localIsoSymm f).bijOn.mapsTo hfx
  classical
  have hspec : f.pointMap ((localIsoSymm f).pointMap (f.pointMap x)) = f.pointMap x := by
    dsimp [localIsoSymm]
    simp only [hfx, ↓reduceDIte]
    exact (Classical.choose_spec (f.bijOn.surjOn hfx)).2
  exact f.bijOn.injOn hmem hx hspec

private noncomputable def stageFamily (enum : ℕ → Task) (t : ℕ) : Family (seq enum t).ground :=
  ⟨(seq enum t).members, (seq enum t).empty_mem, (seq enum t).ground_mem,
    (seq enum t).subset_ground, (seq enum t).inter_mem⟩

private lemma forwardStep (enum : ℕ → Task) (henum : Function.Surjective enum)
    {A B : Finset ℕ} (hAU : A ∈ familySet enum) (hBU : B ∈ familySet enum)
    (g : LocalIso (familySet enum) (familySet enum) A B) (x : ℕ) :
    ∃ (A' B' : Finset ℕ), A' ∈ familySet enum ∧ B' ∈ familySet enum ∧
      A ⊆ A' ∧ B ⊆ B' ∧ x ∈ A' ∧
      ∃ g' : LocalIso (familySet enum) (familySet enum) A' B',
        Set.EqOn g'.pointMap g.pointMap (A : Set ℕ) := by
  rcases hAU with ⟨t₁, ht₁⟩
  let t := max t₁ (x + 1)
  have ht₁t : t₁ ≤ t := le_max_left t₁ (x + 1)
  have hxt : x + 1 ≤ t := le_max_right t₁ (x + 1)
  have hAt : A ∈ (seq enum t).members := seq_members_mono enum ht₁t ht₁
  have hxDt : x ∈ (seq enum t).ground := by
    have hx1 : x ∈ (seq enum (x + 1)).ground := step_mem_ground enum x (seq enum x)
    exact seq_ground_mono enum hxt hx1
  let F := stageFamily enum t
  let hgF : LocalIso (F.members : Set (Finset ℕ)) (familySet enum) A B :=
    ⟨g.pointMap, g.bijOn, fun S hSA => by
      have hSD : S ⊆ (seq enum t).ground := hSA.trans ((seq enum t).subset_ground hAt)
      have hiff := g.mem_iff S hSA
      constructor
      · intro hSF
        exact hiff.mp ⟨t, hSF⟩
      · intro hSU
        exact mem_stage_of_subset_ground enum t (hiff.mpr hSU) hSD⟩
  obtain ⟨B', hB'U, h', hEqOn⟩ :=
    extension_prop enum henum (seq enum t).ground F A hAt B hBU hgF
  have hA'U : (seq enum t).ground ∈ familySet enum := ⟨t, (seq enum t).ground_mem⟩
  have hAA' : A ⊆ (seq enum t).ground := (seq enum t).subset_ground hAt
  have hBB' : B ⊆ B' := by
    intro y hyB
    obtain ⟨a, haA, rfl⟩ := g.bijOn.surjOn hyB
    have haEq : h'.pointMap a = g.pointMap a := hEqOn haA
    rw [← haEq]
    exact h'.bijOn.mapsTo (hAA' haA)
  let hg' : LocalIso (familySet enum) (familySet enum) (seq enum t).ground B' :=
    ⟨h'.pointMap, h'.bijOn, fun S hSD => by
      have hiff := h'.mem_iff S hSD
      constructor
      · intro hSU
        exact hiff.mp (mem_stage_of_subset_ground enum t hSU hSD)
      · intro hSU
        exact ⟨t, hiff.mpr hSU⟩⟩
  exact ⟨(seq enum t).ground, B', hA'U, hB'U, hAA', hBB', hxDt, hg', hEqOn⟩

private noncomputable def bfStep (enum : ℕ → Task) (henum : Function.Surjective enum)
    (n : ℕ) (cur : Σ (A B : Finset ℕ),
      PLift (A ∈ familySet enum ∧ B ∈ familySet enum) ×
      LocalIso (familySet enum) (familySet enum) A B) :
    Σ (A B : Finset ℕ),
      PLift (A ∈ familySet enum ∧ B ∈ familySet enum) ×
      LocalIso (familySet enum) (familySet enum) A B := by
  classical
  let A := cur.1
  let B := cur.2.1
  let hA := cur.2.2.1.down.1
  let hB := cur.2.2.1.down.2
  let g := cur.2.2.2
  have h1 := forwardStep enum henum hA hB g n
  let A1 := Classical.choose h1
  let h1' := Classical.choose_spec h1
  let B1 := Classical.choose h1'
  let h1'' := Classical.choose_spec h1'
  let hA1U := h1''.1
  let hB1U := h1''.2.1
  let g1 := Classical.choose h1''.2.2.2.2.2
  have h2 := forwardStep enum henum hB1U hA1U (localIsoSymm g1) n
  let B2 := Classical.choose h2
  let h2' := Classical.choose_spec h2
  let A2 := Classical.choose h2'
  let h2'' := Classical.choose_spec h2'
  let hB2U := h2''.1
  let hA2U := h2''.2.1
  let g2inv := Classical.choose h2''.2.2.2.2.2
  exact ⟨A2, B2, ⟨⟨hA2U, hB2U⟩⟩, localIsoSymm g2inv⟩

private lemma bfStep_prop (enum : ℕ → Task) (henum : Function.Surjective enum)
    (n : ℕ) (cur : Σ (A B : Finset ℕ),
      PLift (A ∈ familySet enum ∧ B ∈ familySet enum) ×
      LocalIso (familySet enum) (familySet enum) A B) :
    let nxt := bfStep enum henum n cur
    cur.1 ⊆ nxt.1 ∧ cur.2.1 ⊆ nxt.2.1 ∧ n ∈ nxt.1 ∧ n ∈ nxt.2.1 ∧
      Set.EqOn nxt.2.2.2.pointMap cur.2.2.2.pointMap (cur.1 : Set ℕ) := by
  classical
  dsimp [bfStep]
  set A := cur.1
  set B := cur.2.1
  set hA := cur.2.2.1.down.1
  set hB := cur.2.2.1.down.2
  set g := cur.2.2.2
  have h1 := forwardStep enum henum hA hB g n
  set A1 := Classical.choose h1
  have h1' := Classical.choose_spec h1
  set B1 := Classical.choose h1'
  have h1'' := Classical.choose_spec h1'
  have hAA1 : A ⊆ A1 := h1''.2.2.1
  have hBB1 : B ⊆ B1 := h1''.2.2.2.1
  have hnA1 : n ∈ A1 := h1''.2.2.2.2.1
  set g1 := Classical.choose h1''.2.2.2.2.2
  have hg1_eq : Set.EqOn g1.pointMap g.pointMap (A : Set ℕ) :=
    Classical.choose_spec h1''.2.2.2.2.2
  have h2 := forwardStep enum henum h1''.2.1 h1''.1 (localIsoSymm g1) n
  set B2 := Classical.choose h2
  have h2' := Classical.choose_spec h2
  set A2 := Classical.choose h2'
  have h2'' := Classical.choose_spec h2'
  have hB1B2 : B1 ⊆ B2 := h2''.2.2.1
  have hA1A2 : A1 ⊆ A2 := h2''.2.2.2.1
  have hnB2 : n ∈ B2 := h2''.2.2.2.2.1
  set g2inv := Classical.choose h2''.2.2.2.2.2
  have hg2_eq : Set.EqOn g2inv.pointMap (localIsoSymm g1).pointMap (B1 : Set ℕ) :=
    Classical.choose_spec h2''.2.2.2.2.2
  have hAA2 : A ⊆ A2 := hAA1.trans hA1A2
  have hBB2 : B ⊆ B2 := hBB1.trans hB1B2
  have hnA2 : n ∈ A2 := hA1A2 hnA1
  have hEq : Set.EqOn (localIsoSymm g2inv).pointMap g.pointMap (A : Set ℕ) := by
    intro a haA
    have haA1 : a ∈ (A1 : Set ℕ) := hAA1 haA
    have hga : g1.pointMap a ∈ (B1 : Set ℕ) := g1.bijOn.mapsTo haA1
    have hinv1 : (localIsoSymm g1).pointMap (g1.pointMap a) = a :=
      localIsoSymm_apply_left g1 haA1
    have hinv2 : g2inv.pointMap (g1.pointMap a) = a := by
      rw [hg2_eq hga, hinv1]
    have haA2 : a ∈ (A2 : Set ℕ) := hA1A2 haA1
    have hinv3 : (localIsoSymm g2inv).pointMap a =
        (localIsoSymm g2inv).pointMap (g2inv.pointMap (g1.pointMap a)) := by
      rw [hinv2]
    have h3 : (localIsoSymm g2inv).pointMap (g2inv.pointMap (g1.pointMap a)) =
        g1.pointMap a :=
      localIsoSymm_apply_left g2inv (hB1B2 hga)
    rw [hinv3, h3, hg1_eq haA]
  exact ⟨hAA2, hBB2, hnA2, hnB2, hEq⟩

theorem solution : type_of% @OMA.S_mo_513538.main := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat Task
  refine ⟨familySet enum, Set.to_countable _, ⟨0, (seq enum 0).empty_mem⟩, ?_, ?_, ?_, ?_⟩
  · rintro S ⟨t₁, ht₁⟩ T ⟨t₂, ht₂⟩
    refine ⟨max t₁ t₂, (seq enum (max t₁ t₂)).inter_mem ?_ ?_⟩
    · exact seq_members_mono enum (le_max_left t₁ t₂) ht₁
    · exact seq_members_mono enum (le_max_right t₁ t₂) ht₂
  · intro A F
    have h0U : ∅ ∈ familySet enum := ⟨0, (seq enum 0).empty_mem⟩
    have hf0 : LocalIso (F.members : Set (Finset ℕ)) (familySet enum) ∅ ∅ := by
      refine ⟨id, Set.bijOn_id _, ?_⟩
      intro T hT
      have hTeq : T = ∅ := Finset.subset_empty.mp hT
      subst hTeq
      simp only [Finset.image_empty, h0U, iff_true]
      exact F.empty_mem
    obtain ⟨B, hBU, g, _⟩ := extension_prop enum henum A F ∅ F.empty_mem ∅ h0U hf0
    exact ⟨B, hBU, ⟨g⟩⟩
  · exact extension_prop enum henum
  · intro A hAU B hBU f
    let init : Σ (A B : Finset ℕ),
        PLift (A ∈ familySet enum ∧ B ∈ familySet enum) ×
        LocalIso (familySet enum) (familySet enum) A B :=
      ⟨A, B, ⟨⟨hAU, hBU⟩⟩, f⟩
    let ch : ℕ → Σ (A B : Finset ℕ),
        PLift (A ∈ familySet enum ∧ B ∈ familySet enum) ×
        LocalIso (familySet enum) (familySet enum) A B :=
      Nat.rec init (fun n cur => bfStep enum henum n cur)
    have hA_mono : ∀ {i j : ℕ}, i ≤ j → (ch i).1 ⊆ (ch j).1 := by
      intro i j hij
      induction hij with
      | refl => exact Finset.Subset.rfl
      | @step k _ ih => exact ih.trans (bfStep_prop enum henum k (ch k)).1
    have hEq_mono : ∀ {i j : ℕ}, i ≤ j →
        Set.EqOn (ch j).2.2.2.pointMap (ch i).2.2.2.pointMap ((ch i).1 : Set ℕ) := by
      intro i j hij
      induction hij with
      | refl => exact Set.eqOn_refl _ _
      | @step k hk ih =>
        intro x hx
        have hkx : x ∈ ((ch k).1 : Set ℕ) := hA_mono hk hx
        have hstep := (bfStep_prop enum henum k (ch k)).2.2.2.2 hkx
        change (ch (k + 1)).2.2.2.pointMap x = (ch k).2.2.2.pointMap x at hstep
        rw [hstep, ih hx]
    have hmem_A : ∀ n : ℕ, n ∈ (ch (n + 1)).1 := fun n =>
      (bfStep_prop enum henum n (ch n)).2.2.1
    have hmem_B : ∀ n : ℕ, n ∈ (ch (n + 1)).2.1 := fun n =>
      (bfStep_prop enum henum n (ch n)).2.2.2.1
    let σFun : ℕ → ℕ := fun x => (ch (x + 1)).2.2.2.pointMap x
    have hσ_eq : ∀ {N : ℕ} {x : ℕ}, x ∈ (ch N).1 → x + 1 ≤ N →
        σFun x = (ch N).2.2.2.pointMap x := by
      intro N x _ hle
      have hx1 : x ∈ ((ch (x + 1)).1 : Set ℕ) := hmem_A x
      exact (hEq_mono hle hx1).symm
    have hσ_inj : Function.Injective σFun := by
      intro x y hxy
      let N := max x y + 1
      have hxN : x ∈ (ch N).1 := hA_mono (by omega : x + 1 ≤ N) (hmem_A x)
      have hyN : y ∈ (ch N).1 := hA_mono (by omega : y + 1 ≤ N) (hmem_A y)
      have h1 : σFun x = (ch N).2.2.2.pointMap x := hσ_eq hxN (by omega : x + 1 ≤ N)
      have h2 : σFun y = (ch N).2.2.2.pointMap y := hσ_eq hyN (by omega : y + 1 ≤ N)
      rw [h1, h2] at hxy
      exact (ch N).2.2.2.bijOn.injOn hxN hyN hxy
    have hσ_surj : Function.Surjective σFun := by
      intro y
      have hyB : y ∈ ((ch (y + 1)).2.1 : Set ℕ) := hmem_B y
      obtain ⟨x, hxA, hfx⟩ := (ch (y + 1)).2.2.2.bijOn.surjOn hyB
      refine ⟨x, ?_⟩
      let N := max (x + 1) (y + 1)
      have hx1 : x ∈ ((ch (x + 1)).1 : Set ℕ) := hmem_A x
      have hxN : x ∈ (ch N).1 := hA_mono (by omega : x + 1 ≤ N) hx1
      rw [hσ_eq hxN (by omega : x + 1 ≤ N), hEq_mono (by omega : y + 1 ≤ N) hxA, hfx]
    let σ : Equiv.Perm ℕ := Equiv.ofBijective σFun ⟨hσ_inj, hσ_surj⟩
    refine ⟨σ, ?_, ?_⟩
    · intro x hxA
      have hxA' : x ∈ (ch 0).1 := hxA
      have hx1 : x ∈ ((ch (x + 1)).1 : Set ℕ) := hmem_A x
      have h0 : 0 ≤ x + 1 := Nat.zero_le _
      have heq := hEq_mono h0 hxA'
      change (ch (x + 1)).2.2.2.pointMap x = (ch 0).2.2.2.pointMap x at heq
      exact heq
    · intro S
      let N := S.sup id + 1
      have hSN : S ⊆ (ch N).1 := by
        intro x hxS
        have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hxS
        exact hA_mono (by omega : x + 1 ≤ N) (hmem_A x)
      have himg : S.image σ = S.image (ch N).2.2.2.pointMap := by
        refine Finset.image_congr ?_
        intro x hxS
        have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hxS
        exact hσ_eq (hSN hxS) (by omega : x + 1 ≤ N)
      rw [himg]
      exact (ch N).2.2.2.mem_iff S hSN

end OMA.P_mo_513538

theorem OMA.solution : type_of% @OMA.S_mo_513538.main :=
  OMA.P_mo_513538.solution
