import OMAReductions.R_mo_365240_R1

-- Step mo-365240.R1.H1: hypothesis H1 of reduction mo-365240.R1
-- Credit: @para1lel
-- H1 := ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]     [Finite X] (A : Type) [NonUnitalCStarAlgebra A],     Nonempty (A ≃+* ℂ) →     ∀ I : TwoSidedIdeal C₀(X, A), IsClosed (I : Set C₀(X, A)) →       ∃ Q : X → TwoSidedIdeal A,         (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧         ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x

open ZeroAtInfty

theorem OMA.solution : OMA.R_mo_365240_R1.H1 := by
  classical
  intro X _ _ _ _ A _ he I _
  obtain ⟨e⟩ := he
  let active (x : X) := ∃ f : C₀(X, A), f ∈ I ∧ f x ≠ 0
  let Q (x : X) : TwoSidedIdeal A := if active x then ⊤ else ⊥
  have value (f : C₀(X, A)) (hf : f ∈ I) (x : X) : f x ∈ Q x := by
    by_cases h : active x
    · rw [show Q x = ⊤ from if_pos h]
      exact TwoSidedIdeal.mem_top A
    · rw [show Q x = ⊥ from if_neg h, TwoSidedIdeal.mem_bot]
      exact by_contra fun hn => h ⟨f, hf, hn⟩
  -- Each nonzero evaluation allows an arbitrary correction at just that point.
  -- Only algebraic properties of the ring equivalence are needed.
  have localize (x : X) (a : A) (ha : a ∈ Q x) :
      ∃ g : C₀(X, A), g ∈ I ∧ g x = a ∧ ∀ y, y ≠ x → g y = 0 := by
    by_cases h : active x
    · obtain ⟨f, hf, hn⟩ := h
      let b := e.symm (e a / e (f x))
      have hb : b * f x = a := by
        apply e.injective
        rw [map_mul, show e b = e a / e (f x) from e.apply_symm_apply _,
          div_mul_cancel₀ _ (e.map_ne_zero_iff.mpr hn)]
      let p : C₀(X, A) :=
        ⟨⟨fun y => if y = x then b else 0, continuous_of_discreteTopology⟩,
          by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot⟩
      refine ⟨p * f, I.mul_mem_left p f hf, ?_, ?_⟩
      · change (if x = x then b else 0) * f x = a
        rw [if_pos rfl, hb]
      · intro y hy
        change (if y = x then b else 0) * f y = 0
        rw [if_neg hy, zero_mul]
    · rw [show Q x = ⊥ from if_neg h, TwoSidedIdeal.mem_bot] at ha
      exact ⟨0, I.zero_mem, ha.symm, fun _ _ => rfl⟩
  refine ⟨Q, ?_, fun f => ⟨value f, ?_⟩⟩
  · intro x
    have image_eq : (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)) = (Q x : Set A) := by
      ext a
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact value f hf x
      · intro ha
        obtain ⟨g, hg, hx, _⟩ := localize x a ha
        exact ⟨g, hg, hx⟩
    rw [image_eq]
    by_cases h : active x <;> simp [Q, h, TwoSidedIdeal.coe_bot, TwoSidedIdeal.coe_top]
  · intro hf
    -- Interpolate on finite subsets, correcting one value at a time.
    have interpolate (s : Finset X) : ∃ g : C₀(X, A), g ∈ I ∧ ∀ x ∈ s, g x = f x := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, I.zero_mem, by simp⟩
      | @insert x s hx ih =>
        obtain ⟨g, hg, hs⟩ := ih
        obtain ⟨p, hp, hpx, hpy⟩ :=
          localize x (f x - g x) ((Q x).sub_mem (hf x) (value g hg x))
        refine ⟨p + g, I.add_mem hp hg, ?_⟩
        intro y hy
        rw [ZeroAtInftyContinuousMap.add_apply]
        rcases Finset.mem_insert.mp hy with rfl | hys
        · rw [hpx, sub_add_cancel]
        · rw [hpy y (fun h => hx (h ▸ hys)), zero_add, hs y hys]
    let := Fintype.ofFinite X
    obtain ⟨g, hg, h⟩ := interpolate Finset.univ
    exact (ZeroAtInftyContinuousMap.ext fun x => h x (Finset.mem_univ x)) ▸ hg

