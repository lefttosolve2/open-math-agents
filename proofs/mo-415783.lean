import OMAStatements.S_mo_415783

/-!
# Proof of MathOverflow 415783: Every Tannakian Category Over an Algebraically Closed Field Is Neutral

We prove all four parts of `OMA.S_mo_415783.main`:
1. Deligne's Noetherian T1 Inverse Limit Theorem via Zorn's Lemma on nonempty closed
   subsystems, proving surjectivity of transition maps and singleton collapse.
2. One-step extension of any partial fibre functor `(α, ω)` to `⟨α, X⟩`.
3. Deligne's Global Neutrality Theorem via a second Zorn's Lemma on partial fibre
   functors ordered by extension.
4. Necessity of the Noetherian hypothesis via the tail-interval inverse system on `ℕ`.
-/

namespace OMA

open OMA.S_mo_415783

/-! ### Part 1: Deligne's Noetherian T1 Inverse Limit Theorem -/

private structure ClosedSubsystem (I : DirectedPreorder) (S : ClosedContInvSystem I) where
  set : ∀ i : I.Idx, (S.space i).Carrier → Prop
  closed : ∀ i, (S.space i).IsClosed (set i)
  nonempty : ∀ i, ∃ x, set i x
  compat : ∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
    set j x → set i (S.map hij x)

private local instance instPreorderClosedSubsystem (I : DirectedPreorder)
    (S : ClosedContInvSystem I) : Preorder (ClosedSubsystem I S) where
  le A B := ∀ i x, B.set i x → A.set i x
  le_refl _ _ _ hx := hx
  le_trans _ _ _ hab hbc i x hx := hab i x (hbc i x hx)

private def topSubsystem (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    ClosedSubsystem I S where
  set _ _ := True
  closed i := (S.space i).closed_univ
  nonempty i := let ⟨x⟩ := (S.space i).nonempty; ⟨x, trivial⟩
  compat _ _ _ := trivial

private lemma closed_inter_two (X : NoethT1Space) (U V : X.Carrier → Prop)
    (hU : X.IsClosed U) (hV : X.IsClosed V) :
    X.IsClosed (fun x => U x ∧ V x) := by
  have hEq : (fun x => U x ∧ V x) = (fun x => ∀ W, (W = U ∨ W = V) → W x) := by
    funext x
    apply propext
    constructor
    · intro ⟨hu, hv⟩ W hW
      rcases hW with rfl | rfl
      · exact hu
      · exact hv
    · intro h
      exact ⟨h U (Or.inl rfl), h V (Or.inr rfl)⟩
  rw [hEq]
  apply X.closed_sInter
  intro W hW
  rcases hW with rfl | rfl
  · exact hU
  · exact hV

private lemma closedSubsystem_chain_bddAbove (I : DirectedPreorder) (S : ClosedContInvSystem I)
    (c : Set (ClosedSubsystem I S))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  let Mset : ∀ i : I.Idx, (S.space i).Carrier → Prop :=
    fun i x => ∀ A, A ∈ c → A.set i x
  have hMclosed : ∀ i, (S.space i).IsClosed (Mset i) := by
    intro i
    have hEq : Mset i = (fun x => ∀ U, (∃ A, A ∈ c ∧ A.set i = U) → U x) := by
      funext x
      apply propext
      constructor
      · intro hx U ⟨A, hAc, hAU⟩
        rw [← hAU]
        exact hx A hAc
      · intro hx A hAc
        exact hx (A.set i) ⟨A, hAc, rfl⟩
    rw [hEq]
    apply (S.space i).closed_sInter
    intro U ⟨A, _, hAU⟩
    rw [← hAU]
    exact A.closed i
  have hMne : ∀ i, ∃ x, Mset i x := by
    intro i
    rcases hne with ⟨A0, hA0⟩
    have hFne : ∃ U, ∃ A, A ∈ c ∧ A.set i = U := ⟨A0.set i, A0, hA0, rfl⟩
    have hFcl : ∀ U, (∃ A, A ∈ c ∧ A.set i = U) → (S.space i).IsClosed U := by
      intro U ⟨A, _, hAU⟩
      rw [← hAU]
      exact A.closed i
    rcases (S.space i).noetherian (fun U => ∃ A, A ∈ c ∧ A.set i = U) hFne hFcl with
      ⟨Umin, ⟨Amin, hAminc, hAminEq⟩, hmin⟩
    rcases Amin.nonempty i with ⟨x0, hx0⟩
    refine ⟨x0, fun A hAc => ?_⟩
    by_cases heq : A = Amin
    · rw [heq]; exact hx0
    · rcases hc hAc hAminc heq with hle | hge
      · exact hle i x0 hx0
      · have hsub : ∀ x, A.set i x → Umin x := by
          intro x hx
          rw [← hAminEq]
          exact hge i x hx
        have hback := hmin (A.set i) ⟨A, hAc, rfl⟩ hsub
        exact hback x0 (hAminEq ▸ hx0)
  have hMcompat : ∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
      Mset j x → Mset i (S.map hij x) := by
    intro i j hij x hx A hAc
    exact A.compat hij x (hx A hAc)
  let M : ClosedSubsystem I S := ⟨Mset, hMclosed, hMne, hMcompat⟩
  refine ⟨M, fun A hAc i x hx => hx A hAc⟩

private theorem deligne_inv_limit (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    (∃ A : ∀ i : I.Idx, (S.space i).Carrier → Prop,
      (∀ i, (S.space i).IsClosed (A i)) ∧
      (∀ i, ∃ x, A i x) ∧
      (∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
        A j x → A i (S.map hij x)) ∧
      (∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
        A i y → ∃ x, A j x ∧ S.map hij x = y) ∧
      (∀ i x y, A i x → A i y → x = y)) ∧
    (∃ x : ∀ i : I.Idx, (S.space i).Carrier, IsCompatibleSection S x) := by
  have : Nonempty (ClosedSubsystem I S) := ⟨topSubsystem I S⟩
  rcases zorn_le_nonempty (closedSubsystem_chain_bddAbove I S) with ⟨A, hAmax⟩
  -- Step 1: Transition maps on A are surjective
  have hSurj : ∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
      A.set i y → ∃ x, A.set j x ∧ S.map hij x = y := by
    let Bset : ∀ i : I.Idx, (S.space i).Carrier → Prop :=
      fun i y => ∀ (j : I.Idx) (hij : I.le i j), ∃ x, A.set j x ∧ S.map hij x = y
    have hBclosed : ∀ i, (S.space i).IsClosed (Bset i) := by
      intro i
      have hEq : Bset i =
          (fun y => ∀ U, (∃ (j : I.Idx) (hij : I.le i j),
            U = fun z => ∃ x, A.set j x ∧ S.map hij x = z) → U y) := by
        funext y
        apply propext
        constructor
        · intro hy U ⟨j, hij, hU⟩
          rw [hU]
          exact hy j hij
        · intro hy j hij
          exact hy _ ⟨j, hij, rfl⟩
      rw [hEq]
      apply (S.space i).closed_sInter
      intro U ⟨j, hij, hU⟩
      rw [hU]
      exact S.map_closed hij (A.set j) (A.closed j)
    have hBne : ∀ i, ∃ y, Bset i y := by
      intro i
      let F : ((S.space i).Carrier → Prop) → Prop :=
        fun U => ∃ (j : I.Idx) (hij : I.le i j),
          U = fun z => ∃ x, A.set j x ∧ S.map hij x = z
      have hFne : ∃ U, F U := ⟨_, i, I.le_refl i, rfl⟩
      have hFcl : ∀ U, F U → (S.space i).IsClosed U := by
        intro U ⟨j, hij, hU⟩
        rw [hU]
        exact S.map_closed hij (A.set j) (A.closed j)
      rcases (S.space i).noetherian F hFne hFcl with ⟨Umin, ⟨j0, hij0, hUmin⟩, hmin⟩
      rcases A.nonempty j0 with ⟨x0, hx0⟩
      refine ⟨S.map hij0 x0, fun j hij => ?_⟩
      rcases I.directed j0 j with ⟨k, hj0k, hjk⟩
      have hik : I.le i k := I.le_trans hij0 hj0k
      have hsub : ∀ z, (∃ x, A.set k x ∧ S.map hik x = z) → Umin z := by
        intro z ⟨x, hx, hxz⟩
        rw [hUmin]
        refine ⟨S.map hj0k x, A.compat hj0k x hx, ?_⟩
        rw [S.map_comp hij0 hj0k x]
        exact hxz
      have hback := hmin _ ⟨k, hik, rfl⟩ hsub
      have hyUmin : Umin (S.map hij0 x0) := by
        rw [hUmin]
        exact ⟨x0, hx0, rfl⟩
      rcases hback (S.map hij0 x0) hyUmin with ⟨xk, hxk, hxkeq⟩
      refine ⟨S.map hjk xk, A.compat hjk xk hxk, ?_⟩
      rw [S.map_comp hij hjk xk]
      exact hxkeq
    have hBcompat : ∀ {i₁ i₂ : I.Idx} (hi₁i₂ : I.le i₁ i₂) (y : (S.space i₂).Carrier),
        Bset i₂ y → Bset i₁ (S.map hi₁i₂ y) := by
      intro i₁ i₂ hi₁i₂ y hy j hi₁j
      rcases I.directed i₂ j with ⟨k, hi₂k, hjk⟩
      rcases hy k hi₂k with ⟨z, hz, hzy⟩
      refine ⟨S.map hjk z, A.compat hjk z hz, ?_⟩
      rw [S.map_comp hi₁j hjk z, ← hzy, S.map_comp hi₁i₂ hi₂k z]
    let B : ClosedSubsystem I S := ⟨Bset, hBclosed, hBne, hBcompat⟩
    have hAB : A ≤ B := by
      intro i y hy
      rcases hy i (I.le_refl i) with ⟨x, hx, hxy⟩
      rw [S.map_refl i x] at hxy
      rw [← hxy]
      exact hx
    have hBA : B ≤ A := hAmax hAB
    intro i j hij y hy
    exact hBA i y hy j hij
  -- Step 2: Every fiber A.set i is a singleton
  have hSing : ∀ i x y, A.set i x → A.set i y → x = y := by
    intro i0 x0 y0 hx0 hy0
    let D : ∀ (j : I.Idx), I.le i0 j → (S.space j).Carrier → Prop :=
      fun j h0j z => A.set j z ∧ S.map h0j z = x0
    have hDclosed : ∀ (j : I.Idx) (h0j : I.le i0 j), (S.space j).IsClosed (D j h0j) := by
      intro j h0j
      exact closed_inter_two (S.space j) (A.set j) (fun z => S.map h0j z = x0)
        (A.closed j)
        (S.map_continuous h0j (fun w => w = x0) ((S.space i0).closed_singleton x0))
    have hDne : ∀ (j : I.Idx) (h0j : I.le i0 j), ∃ z, D j h0j z := by
      intro j h0j
      exact hSurj h0j x0 hx0
    have hDcompat : ∀ {j₁ j₂ : I.Idx} (h0j₁ : I.le i0 j₁) (hj₁j₂ : I.le j₁ j₂)
        (z : (S.space j₂).Carrier), D j₂ (I.le_trans h0j₁ hj₁j₂) z →
        D j₁ h0j₁ (S.map hj₁j₂ z) := by
      intro j₁ j₂ h0j₁ hj₁j₂ z ⟨hzA, hz0⟩
      refine ⟨A.compat hj₁j₂ z hzA, ?_⟩
      rw [S.map_comp h0j₁ hj₁j₂ z]
      exact hz0
    let Cset : ∀ i : I.Idx, (S.space i).Carrier → Prop :=
      fun i y => ∀ (j : I.Idx) (hij : I.le i j) (h0j : I.le i0 j),
        ∃ z, D j h0j z ∧ S.map hij z = y
    have hCclosed : ∀ i, (S.space i).IsClosed (Cset i) := by
      intro i
      have hEq : Cset i =
          (fun y => ∀ U, (∃ (j : I.Idx) (hij : I.le i j) (h0j : I.le i0 j),
            U = fun w => ∃ z, D j h0j z ∧ S.map hij z = w) → U y) := by
        funext y
        apply propext
        constructor
        · intro hy U ⟨j, hij, h0j, hU⟩
          rw [hU]
          exact hy j hij h0j
        · intro hy j hij h0j
          exact hy _ ⟨j, hij, h0j, rfl⟩
      rw [hEq]
      apply (S.space i).closed_sInter
      intro U ⟨j, hij, h0j, hU⟩
      rw [hU]
      exact S.map_closed hij (D j h0j) (hDclosed j h0j)
    have hCne : ∀ i, ∃ y, Cset i y := by
      intro i
      let F : ((S.space i).Carrier → Prop) → Prop :=
        fun U => ∃ (j : I.Idx) (hij : I.le i j) (h0j : I.le i0 j),
          U = fun w => ∃ z, D j h0j z ∧ S.map hij z = w
      rcases I.directed i i0 with ⟨k0, hik0, h0k0⟩
      have hFne : ∃ U, F U := ⟨_, k0, hik0, h0k0, rfl⟩
      have hFcl : ∀ U, F U → (S.space i).IsClosed U := by
        intro U ⟨j, hij, h0j, hU⟩
        rw [hU]
        exact S.map_closed hij (D j h0j) (hDclosed j h0j)
      rcases (S.space i).noetherian F hFne hFcl with ⟨Umin, ⟨j0, hij0, h0j0, hUmin⟩, hmin⟩
      rcases hDne j0 h0j0 with ⟨z0, hz0⟩
      refine ⟨S.map hij0 z0, fun j hij h0j => ?_⟩
      rcases I.directed j0 j with ⟨k, hj0k, hjk⟩
      have hik : I.le i k := I.le_trans hij0 hj0k
      have h0k : I.le i0 k := I.le_trans h0j0 hj0k
      have hsub : ∀ w, (∃ z, D k h0k z ∧ S.map hik z = w) → Umin w := by
        intro w ⟨z, hz, hzw⟩
        rw [hUmin]
        refine ⟨S.map hj0k z, hDcompat h0j0 hj0k z hz, ?_⟩
        rw [S.map_comp hij0 hj0k z]
        exact hzw
      have hback := hmin _ ⟨k, hik, h0k, rfl⟩ hsub
      have hyUmin : Umin (S.map hij0 z0) := by
        rw [hUmin]
        exact ⟨z0, hz0, rfl⟩
      rcases hback (S.map hij0 z0) hyUmin with ⟨zk, hzk, hzkeq⟩
      refine ⟨S.map hjk zk, hDcompat h0j hjk zk hzk, ?_⟩
      rw [S.map_comp hij hjk zk]
      exact hzkeq
    have hCcompat : ∀ {i₁ i₂ : I.Idx} (hi₁i₂ : I.le i₁ i₂) (y : (S.space i₂).Carrier),
        Cset i₂ y → Cset i₁ (S.map hi₁i₂ y) := by
      intro i₁ i₂ hi₁i₂ y hy j hi₁j h0j
      rcases I.directed i₂ j with ⟨k, hi₂k, hjk⟩
      have h0k : I.le i0 k := I.le_trans h0j hjk
      rcases hy k hi₂k h0k with ⟨z, hz, hzy⟩
      refine ⟨S.map hjk z, hDcompat h0j hjk z hz, ?_⟩
      rw [S.map_comp hi₁j hjk z, ← hzy, S.map_comp hi₁i₂ hi₂k z]
    let C : ClosedSubsystem I S := ⟨Cset, hCclosed, hCne, hCcompat⟩
    have hAC : A ≤ C := by
      intro i y hy
      rcases I.directed i i0 with ⟨k, hik, h0k⟩
      rcases hy k hik h0k with ⟨z, ⟨hzA, _⟩, hzy⟩
      rw [← hzy]
      exact A.compat hik z hzA
    have hCA : C ≤ A := hAmax hAC
    have hy0C : Cset i0 y0 := hCA i0 y0 hy0
    rcases hy0C i0 (I.le_refl i0) (I.le_refl i0) with ⟨z, ⟨_, hz0⟩, hzy0⟩
    rw [S.map_refl i0 z] at hz0 hzy0
    exact hz0.symm.trans hzy0
  -- Step 3: Extract the unique compatible section
  refine ⟨⟨A.set, A.closed, A.nonempty, A.compat, hSurj, hSing⟩, ?_⟩
  let sec : ∀ i : I.Idx, (S.space i).Carrier := fun i => (A.nonempty i).choose
  have hsec : ∀ i, A.set i (sec i) := fun i => (A.nonempty i).choose_spec
  refine ⟨sec, fun hij => ?_⟩
  exact hSing _ (S.map hij (sec _)) (sec _) (A.compat hij (sec _) (hsec _)) (hsec _)

/-! ### Part 2: One-Step Extension of Partial Fibre Functors -/

private theorem tannakian_extend_one (T : TannakianNeutralityData)
    (α : T.Obj → Prop) (hα : T.IsTannSubcat α) (ω : T.Fib α hα) (X : T.Obj) :
    ∃ ω' : T.Fib (T.adjoin α X) (T.adjoin_subcat α X hα),
      T.res hα (T.adjoin_subcat α X hα) (T.le_adjoin α X) ω' = ω := by
  let I := finGenPreorder T.Obj T.IsFinGen T.base T.base_fingen α
    (T.base_le α hα) (T.fingen_directed α hα)
  rcases (deligne_inv_limit I (T.ext_system α hα ω X)).2 with ⟨s, hs⟩
  exact T.ext_glue α hα ω X s hs

/-! ### Part 3: Deligne's Global Neutrality Theorem -/

private structure PartialFib (T : TannakianNeutralityData)
    (α₀ : T.Obj → Prop) (hα₀ : T.IsTannSubcat α₀) (ω₀ : T.Fib α₀ hα₀) where
  sub : T.Obj → Prop
  hsub : T.IsTannSubcat sub
  fib : T.Fib sub hsub
  le0 : ∀ x, α₀ x → sub x
  res0 : T.res hα₀ hsub le0 fib = ω₀

private local instance instPreorderPartialFib (T : TannakianNeutralityData)
    (α₀ : T.Obj → Prop) (hα₀ : T.IsTannSubcat α₀) (ω₀ : T.Fib α₀ hα₀) :
    Preorder (PartialFib T α₀ hα₀ ω₀) where
  le p q := ∃ h : ∀ x, p.sub x → q.sub x, T.res p.hsub q.hsub h q.fib = p.fib
  le_refl p := ⟨fun _ hx => hx, T.res_refl p.hsub p.fib⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, hr1⟩
    rcases hqr with ⟨h2, hr2⟩
    refine ⟨fun x hx => h2 x (h1 x hx), ?_⟩
    rw [← T.res_comp p.hsub q.hsub r.hsub h1 h2 r.fib, hr2, hr1]

private lemma partialFib_chain_bddAbove (T : TannakianNeutralityData)
    (α₀ : T.Obj → Prop) (hα₀ : T.IsTannSubcat α₀) (ω₀ : T.Fib α₀ hα₀)
    (c : Set (PartialFib T α₀ hα₀ ω₀))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  let J : Type := { p : PartialFib T α₀ hα₀ ω₀ // p ∈ c }
  have hJne : Nonempty J := let ⟨p0, hp0⟩ := hne; ⟨⟨p0, hp0⟩⟩
  let subJ : J → T.Obj → Prop := fun j => j.1.sub
  let hsubJ : ∀ j : J, T.IsTannSubcat (subJ j) := fun j => j.1.hsub
  let fibJ : ∀ j : J, T.Fib (subJ j) (hsubJ j) := fun j => j.1.fib
  have hChainSub : ∀ j₁ j₂ : J,
      (∀ x, subJ j₁ x → subJ j₂ x) ∨ (∀ x, subJ j₂ x → subJ j₁ x) := by
    intro j₁ j₂
    by_cases heq : j₁.1 = j₂.1
    · left; intro x hx; dsimp only [subJ] at hx ⊢; rw [← heq]; exact hx
    · rcases hc j₁.2 j₂.2 heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  have hCompat : ∀ j₁ j₂ : J, ∀ (h : ∀ x, subJ j₁ x → subJ j₂ x),
      T.res (hsubJ j₁) (hsubJ j₂) h (fibJ j₂) = fibJ j₁ := by
    intro j₁ j₂ h
    by_cases heq : j₁.1 = j₂.1
    · cases j₁ with
      | mk p₁ hp₁ =>
      cases j₂ with
      | mk p₂ hp₂ =>
      dsimp only at heq
      subst heq
      exact T.res_refl p₁.hsub p₁.fib
    · rcases hc j₁.2 j₂.2 heq with ⟨h12, hr12⟩ | ⟨h21, hr21⟩
      · exact hr12
      · dsimp only [fibJ, hsubJ]; rw [← hr21, T.res_comp j₁.1.hsub j₂.1.hsub j₁.1.hsub h h21 j₁.1.fib]
        exact T.res_refl (hsubJ j₁) (fibJ j₁)
  rcases T.chain_glue J hJne subJ hsubJ fibJ hChainSub hCompat with ⟨hU, ωU, hUres⟩
  rcases hne with ⟨p0, hp0⟩
  let j0 : J := ⟨p0, hp0⟩
  have hle0 : ∀ x, α₀ x → ∃ j : J, subJ j x := fun x hx => ⟨j0, p0.le0 x hx⟩
  have hres0 : T.res hα₀ hU hle0 ωU = ω₀ := by
    have hcomp := T.res_comp hα₀ p0.hsub hU p0.le0 (fun _ hx => ⟨j0, hx⟩) ωU
    rw [hUres j0, p0.res0] at hcomp
    exact hcomp.symm
  let U : PartialFib T α₀ hα₀ ω₀ := ⟨fun x => ∃ j : J, subJ j x, hU, ωU, hle0, hres0⟩
  refine ⟨U, fun p hp => ?_⟩
  exact ⟨fun _ hx => ⟨⟨p, hp⟩, hx⟩, hUres ⟨p, hp⟩⟩

private theorem tannakian_global_extension (T : TannakianNeutralityData)
    (α₀ : T.Obj → Prop) (hα₀ : T.IsTannSubcat α₀) (ω₀ : T.Fib α₀ hα₀) :
    ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
      T.res hα₀ T.univ_subcat (fun _ _ => trivial) ω_top = ω₀ := by
  let p0 : PartialFib T α₀ hα₀ ω₀ :=
    ⟨α₀, hα₀, ω₀, fun _ hx => hx, T.res_refl hα₀ ω₀⟩
  have : Nonempty (PartialFib T α₀ hα₀ ω₀) := ⟨p0⟩
  rcases zorn_le_nonempty (partialFib_chain_bddAbove T α₀ hα₀ ω₀) with ⟨m, hmmax⟩
  have hmAll : ∀ X : T.Obj, m.sub X := by
    intro X
    rcases tannakian_extend_one T m.sub m.hsub m.fib X with ⟨ω', hω'⟩
    have hle0' : ∀ x, α₀ x → T.adjoin m.sub X x :=
      fun x hx => T.le_adjoin m.sub X x (m.le0 x hx)
    have hres0' : T.res hα₀ (T.adjoin_subcat m.sub X m.hsub) hle0' ω' = ω₀ := by
      have hcomp := T.res_comp hα₀ m.hsub (T.adjoin_subcat m.sub X m.hsub)
        m.le0 (T.le_adjoin m.sub X) ω'
      rw [hω', m.res0] at hcomp
      exact hcomp.symm
    let m' : PartialFib T α₀ hα₀ ω₀ :=
      ⟨T.adjoin m.sub X, T.adjoin_subcat m.sub X m.hsub, ω', hle0', hres0'⟩
    have hmm' : m ≤ m' := ⟨T.le_adjoin m.sub X, hω'⟩
    rcases hmmax hmm' with ⟨hback, _⟩
    exact hback X (T.mem_adjoin m.sub X)
  have hsubEq : m.sub = fun _ => True := by
    funext x
    exact propext ⟨fun _ => trivial, fun _ => hmAll x⟩
  cases m with
  | mk sub hsub fib le0 res0 =>
  dsimp only at hsubEq
  subst hsubEq
  exact ⟨fib, res0⟩

/-! ### Part 4: Necessity of the Noetherian Hypothesis -/

private theorem no_section_nat_tails :
    ¬ ∃ x : ℕ → ℕ, (∀ n, n ≤ x n) ∧ ∀ {n m : ℕ}, n ≤ m → x m = x n := by
  rintro ⟨x, hge, hconst⟩
  have h1 : x (x 0 + 1) = x 0 := hconst (Nat.zero_le (x 0 + 1))
  have h2 : x 0 + 1 ≤ x (x 0 + 1) := hge (x 0 + 1)
  rw [h1] at h2
  exact Nat.not_succ_le_self (x 0) h2

/-! ### Main Theorem -/

private theorem solution_aux :
    (∀ (I : DirectedPreorder) (S : ClosedContInvSystem I),
      (∃ A : ∀ i : I.Idx, (S.space i).Carrier → Prop,
        (∀ i, (S.space i).IsClosed (A i)) ∧
        (∀ i, ∃ x, A i x) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
          A j x → A i (S.map hij x)) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
          A i y → ∃ x, A j x ∧ S.map hij x = y) ∧
        (∀ i x y, A i x → A i y → x = y)) ∧
      (∃ x : ∀ i : I.Idx, (S.space i).Carrier, IsCompatibleSection S x)) ∧
    (∀ (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
      (ω : T.Fib α hα) (X : T.Obj),
      ∃ ω' : T.Fib (T.adjoin α X) (T.adjoin_subcat α X hα),
        T.res hα (T.adjoin_subcat α X hα) (T.le_adjoin α X) ω' = ω) ∧
    (∀ (T : TannakianNeutralityData),
      (∀ (α : T.Obj → Prop) (hα : T.IsTannSubcat α) (ω : T.Fib α hα),
        ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
          T.res hα T.univ_subcat (fun _ _ => trivial) ω_top = ω) ∧
      Nonempty (T.Fib (fun _ => True) T.univ_subcat)) ∧
    (¬ ∃ x : ℕ → ℕ, (∀ n, n ≤ x n) ∧ ∀ {n m : ℕ}, n ≤ m → x m = x n) := by
  refine ⟨deligne_inv_limit, tannakian_extend_one, ?_, no_section_nat_tails⟩
  intro T
  refine ⟨tannakian_global_extension T, ?_⟩
  rcases T.fingen_neutral T.base T.base_fingen with ⟨ω0⟩
  rcases tannakian_global_extension T T.base (T.fingen_subcat T.base T.base_fingen) ω0 with
    ⟨ω_top, _⟩
  exact ⟨ω_top⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_415783.main := @OMA.solution_aux
