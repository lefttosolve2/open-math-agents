import OMAReductions.R_mo_200568_R1

/-!
The nested images of the composition give a compact interval containing every
composition fixed point. Both commuting factors restrict to surjections of
this interval. Exchanging the factors also identifies the two orientations
of the five landmark crossings.

Credit: @para1lel. The five-crossing setup is from @UlteriorAI's parent
reduction (PR #126548), based on Jeff Norden's MathOverflow question.
-/

open Set OMA.S_mo_200568

namespace OMA.R_mo_200568_R1_H2_R1

private def SurjectiveConfiguration (a b : ℝ) (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧
  f '' Icc a b = Icc a b ∧ g '' Icc a b = Icc a b ∧
  (∀ t ∈ Icc a b, f (g t) = g (f t)) ∧
  ({t ∈ Icc a b | f (g t) = t} : Set ℝ).Finite ∧
  ({t ∈ Icc a b | f (g t) = t} : Set ℝ).ncard ≤ 10 ∧ StrictMono x ∧
  (∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Icc a b ∧
    f (x j) = x (([3, 4, 5, 2, 1] : List ℕ).getD (j - 1) 0) ∧
    g (x j) = x (([3, 4, 5, 2, 1] : List ℕ).idxOf j + 1)) ∧
  (∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i + 1)),
    if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) ∧
  (∀ t ∈ Icc a (x 1), t ≤ f (g t)) ∧ (∀ t ∈ Icc (x 5) b, f (g t) ≤ t)

private theorem common_core (f g : ℝ → ℝ)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (mf : MapsTo f (Icc 0 1) (Icc 0 1)) (mg : MapsTo g (Icc 0 1) (Icc 0 1))
    (comm : ∀ t ∈ Icc (0 : ℝ) 1, f (g t) = g (f t)) (hn : (fixComp f g).Nonempty) :
    ∃ a b : ℝ, fixComp f g ⊆ Icc a b ∧ Icc a b ⊆ Icc 0 1 ∧
      f '' Icc a b = Icc a b ∧ g '' Icc a b = Icc a b := by
  let h := f ∘ g
  let J : ℕ → Set ℝ := Nat.rec (Icc 0 1) (fun _ s => h '' s)
  have ch : ContinuousOn h (Icc 0 1) := cf.comp cg mg
  have mh : MapsTo h (Icc 0 1) (Icc 0 1) := mf.comp mg
  have desc (n : ℕ) : J (n + 1) ⊆ J n := by
    induction n with
    | zero => exact mh.image_subset
    | succ n ih => exact image_mono ih
  have sub (n : ℕ) : J n ⊆ Icc 0 1 := (antitone_nat_of_succ_le desc) (Nat.zero_le n)
  have fixed (n : ℕ) : fixComp f g ⊆ J n := by
    induction n with
    | zero => exact fun _ ht => ht.1
    | succ n ih => exact fun t ht => ⟨t, ih ht, ht.2⟩
  have compact (n : ℕ) : IsCompact (J n) := by
    induction n with
    | zero => exact isCompact_Icc
    | succ n ih => exact ih.image_of_continuousOn (ch.mono (sub n))
  have intervals (n : ℕ) : IsPreconnected (J n) := by
    induction n with
    | zero => exact isPreconnected_Icc
    | succ n ih => exact ih.image h (ch.mono (sub n))
  let K := ⋂ n, J n
  have fixedK : fixComp f g ⊆ K := fun t ht => mem_iInter.mpr fun n => fixed n ht
  have subK : K ⊆ Icc 0 1 := iInter_subset J 0
  have closedK : IsClosed K := isClosed_iInter (fun n => (compact n).isClosed)
  have compactK : IsCompact K := isCompact_Icc.of_isClosed_subset closedK subK
  have conK : IsConnected K :=
    ⟨hn.mono fixedK, (ordConnected_iInter fun n => (intervals n).ordConnected).isPreconnected⟩
  have stable {u : ℝ → ℝ} (mu : MapsTo u (Icc 0 1) (Icc 0 1))
      (hu : ∀ t ∈ Icc (0 : ℝ) 1, u (h t) = h (u t)) (n : ℕ) : MapsTo u (J n) (J n) := by
    induction n with
    | zero => exact mu
    | succ n ih =>
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨u t, ih ht, (hu t (sub n ht)).symm⟩
  have stableF : MapsTo f K K := fun t ht => mem_iInter.mpr fun n =>
    stable mf (fun u hu => by
      change f (f (g u)) = f (g (f u))
      rw [comm u hu]) n (mem_iInter.mp ht n)
  have stableG : MapsTo g K K := fun t ht => mem_iInter.mpr fun n =>
    stable mg (fun u hu => (comm (g u) (mg hu)).symm) n (mem_iInter.mp ht n)
  have surjH : K ⊆ h '' K := by
    intro y hy
    let T (n : ℕ) := J n ∩ h ⁻¹' {y}
    have closedT (n : ℕ) : IsClosed (T n) :=
      (ch.mono (sub n)).preimage_isClosed_of_isClosed (compact n).isClosed isClosed_singleton
    have nested (n : ℕ) : T (n + 1) ⊆ T n := inter_subset_inter_left _ (desc n)
    have inhabited (n : ℕ) : (T n).Nonempty := by
      obtain ⟨z, hz, he⟩ := mem_iInter.mp hy (n + 1)
      exact ⟨z, hz, he⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      nested inhabited (isCompact_Icc.of_isClosed_subset (closedT 0) inter_subset_left) closedT
    exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩
  have ontoF : f '' K = K := by
    apply stableF.image_subset.antisymm
    rintro y hy
    obtain ⟨z, hz, he⟩ := surjH hy
    exact ⟨g z, stableG hz, he⟩
  have ontoG : g '' K = K := by
    apply stableG.image_subset.antisymm
    rintro y hy
    obtain ⟨z, hz, he⟩ := surjH hy
    exact ⟨f z, stableF hz, (comm z (subK hz)).symm.trans he⟩
  refine ⟨sInf K, sSup K, ?_⟩
  rw [← eq_Icc_of_connected_compact conK compactK]
  exact ⟨fixedK, subK, ontoF, ontoG⟩

/-- The surjective case with the first and last landmarks at the endpoints. -/
def H1 : Prop := ∀ (f g : ℝ → ℝ) (x : ℕ → ℝ),
  SurjectiveConfiguration (x 1) (x 5) f g x →
  ∃ t ∈ Icc (x 1) (x 5), f t = t ∧ g t = t

/-- The surjective case with an interval extending beyond the landmarks. -/
def H2 : Prop := ∀ (a b : ℝ) (f g : ℝ → ℝ) (x : ℕ → ℝ),
  SurjectiveConfiguration a b f g x → a < x 1 ∨ x 5 < b →
  ∃ t ∈ Icc a b, f t = t ∧ g t = t

theorem main : H1 → H2 → OMA.R_mo_200568_R1.H2 := by
  intro tight extended
  have oriented (f g : ℝ → ℝ) (cf : ContinuousOn f (Icc 0 1))
      (cg : ContinuousOn g (Icc 0 1)) (mf : MapsTo f (Icc 0 1) (Icc 0 1))
      (mg : MapsTo g (Icc 0 1) (Icc 0 1))
      (comm : ∀ t ∈ Icc (0 : ℝ) 1, f (g t) = g (f t))
      (finite : (fixComp f g).Finite) (count : (fixComp f g).ncard ≤ 10)
      (x : ℕ → ℝ) (hx : StrictMono x)
      (landmarks : ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Icc (0 : ℝ) 1 ∧
        f (x j) = x (([3, 4, 5, 2, 1] : List ℕ).getD (j - 1) 0) ∧
        g (x j) = x (([3, 4, 5, 2, 1] : List ℕ).idxOf j + 1))
      (signs : ∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i + 1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t)
      (left : ∀ t ∈ Icc 0 (x 1), t ≤ f (g t))
      (right : ∀ t ∈ Icc (x 5) 1, f (g t) ≤ t) :
      ∃ t ∈ Icc (0 : ℝ) 1, f t = t ∧ g t = t := by
    have fixLand (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 5) : x j ∈ fixComp f g := by
      refine ⟨(landmarks j hj₀ hj₁).1, ?_⟩
      interval_cases j <;>
        simp only [show g (x 1) = x 5 from (landmarks 1 (by decide) (by decide)).2.2,
          show g (x 2) = x 4 from (landmarks 2 (by decide) (by decide)).2.2,
          show g (x 3) = x 1 from (landmarks 3 (by decide) (by decide)).2.2,
          show g (x 4) = x 2 from (landmarks 4 (by decide) (by decide)).2.2,
          show g (x 5) = x 3 from (landmarks 5 (by decide) (by decide)).2.2,
          show f (x 1) = x 3 from (landmarks 1 (by decide) (by decide)).2.1,
          show f (x 2) = x 4 from (landmarks 2 (by decide) (by decide)).2.1,
          show f (x 3) = x 5 from (landmarks 3 (by decide) (by decide)).2.1,
          show f (x 4) = x 2 from (landmarks 4 (by decide) (by decide)).2.1,
          show f (x 5) = x 1 from (landmarks 5 (by decide) (by decide)).2.1]
    obtain ⟨a, b, hfixed, sub, hf, hg⟩ := common_core f g cf cg mf mg comm
      ⟨x 1, fixLand 1 (by decide) (by decide)⟩
    have h₁ := hfixed (fixLand 1 (by decide) (by decide))
    have h₅ := hfixed (fixLand 5 (by decide) (by decide))
    have ea : 0 ≤ a := (sub (left_mem_Icc.mpr (h₁.1.trans h₁.2))).1
    have eb : b ≤ 1 := (sub (right_mem_Icc.mpr (h₁.1.trans h₁.2))).2
    have eqFix : ({t ∈ Icc a b | f (g t) = t} : Set ℝ) = fixComp f g :=
      Subset.antisymm (fun _ ht => ⟨sub ht.1, ht.2⟩) (fun _ ht => ⟨hfixed ht, ht.2⟩)
    have conf : SurjectiveConfiguration a b f g x :=
      ⟨cf.mono sub, cg.mono sub, hf, hg, fun t ht => comm t (sub ht), by rwa [eqFix],
        by rwa [eqFix], hx, fun j hj hj' => ⟨hfixed (fixLand j hj hj'), (landmarks j hj hj').2⟩,
        signs, fun t ht => left t ⟨ea.trans ht.1, ht.2⟩,
        fun t ht => right t ⟨ht.1, ht.2.trans eb⟩⟩
    have hcommon : ∃ t ∈ Icc a b, f t = t ∧ g t = t := by
      by_cases h : a < x 1 ∨ x 5 < b
      · exact extended a b f g x conf h
      · have ha : a = x 1 := h₁.1.antisymm (le_of_not_gt fun p => h (Or.inl p))
        have hb : b = x 5 := (le_of_not_gt fun p => h (Or.inr p)).antisymm h₅.2
        subst a
        subst b
        exact tight f g x conf
    obtain ⟨t, ht, hft, hgt⟩ := hcommon
    exact ⟨t, sub ht, hft, hgt⟩
  intro f g cf cg mf mg comm finite count word hw x hx landmarks signs left right
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact oriented f g cf cg mf mg comm finite count x hx landmarks signs left right
  · have comm' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (comm t ht).symm
    have same : fixComp g f = fixComp f g := by
      ext t
      exact ⟨fun ht => ⟨ht.1, (comm t ht.1).trans ht.2⟩,
        fun ht => ⟨ht.1, (comm' t ht.1).trans ht.2⟩⟩
    have landmarks' (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
        x j ∈ Icc (0 : ℝ) 1 ∧
        g (x j) = x (([3, 4, 5, 2, 1] : List ℕ).getD (j - 1) 0) ∧
        f (x j) = x (([3, 4, 5, 2, 1] : List ℕ).idxOf j + 1) := by
      obtain ⟨hjx, hf, hg⟩ := landmarks j hj hj'
      refine ⟨hjx, ?_, ?_⟩ <;> interval_cases j <;> first | exact hg | exact hf
    have signs' (i : ℕ) (hi : 1 ≤ i) (hi' : i < 5) (t : ℝ)
        (ht : t ∈ Icc (x i) (x (i + 1))) :
        if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
      rw [comm' t ⟨(landmarks i hi (by omega)).1.1.trans ht.1,
        ht.2.trans (landmarks (i + 1) (by omega) (by omega)).1.2⟩]
      exact signs i hi hi' t ht
    have left' (t : ℝ) (ht : t ∈ Icc 0 (x 1)) : t ≤ g (f t) := by
      rw [comm' t ⟨ht.1, ht.2.trans (landmarks 1 (by decide) (by decide)).1.2⟩]
      exact left t ht
    have right' (t : ℝ) (ht : t ∈ Icc (x 5) 1) : g (f t) ≤ t := by
      rw [comm' t ⟨(landmarks 5 (by decide) (by decide)).1.1.trans ht.1, ht.2⟩]
      exact right t ht
    obtain ⟨t, ht, hg, hf⟩ := oriented g f cg cf mg mf comm' (by rwa [same]) (by rwa [same])
      x hx landmarks' signs' left' right'
    exact ⟨t, ht, hf, hg⟩

end OMA.R_mo_200568_R1_H2_R1
