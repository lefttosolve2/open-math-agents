import OMAStatements.S_mo_501062

-- Problem: mo-501062 (statement written in this run, statements/mo-501062.lean)
-- Credit: @julianibarz

namespace CofiniteSymmetric

open Set

universe u

-- The least cut meeting an infinite set infinitely often gives a detecting function.
theorem detectOnCut {α : Type u} [LinearOrder α] (A C : Set α)
    (hInf : (A ∩ C).Infinite) (hFin : ∀ x ∈ C, (A ∩ Iio x).Finite) :
    ∃ s : ℕ → α, (∀ n, s n ∈ C) ∧ ∀ x ∈ C, ∃ n, x < s n := by
  let e := hInf.natEmbedding (A ∩ C)
  refine ⟨fun n => (e n).1, fun n => (e n).2.2, ?_⟩
  intro x hx
  by_contra! hbound
  have hle : (A ∩ Iic x).Finite := by
    apply ((hFin x hx).union (finite_singleton x)).subset
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · exact Or.inl ⟨hy.1, hlt⟩
    · exact Or.inr rfl
  have hinj : Function.Injective (fun n => (e n).1) :=
    Subtype.val_injective.comp e.injective
  have hpre : ((fun n => (e n).1) ⁻¹' (A ∩ Iic x)).Finite :=
    hle.preimage hinj.injOn
  have hall : (univ : Set ℕ) ⊆ (fun n => (e n).1) ⁻¹' (A ∩ Iic x) :=
    fun n _ => ⟨(e n).2.1, hbound n⟩
  exact infinite_univ (hpre.subset hall)

theorem selectCut {α : Type u} [LinearOrder α]
    (hw : WellFounded ((· < ·) : α → α → Prop)) {A : Set α} (hA : A.Infinite) :
    ∃ i : Option α, (A ∩ i.elim univ Iio).Infinite ∧
      ∀ x ∈ i.elim univ Iio, (A ∩ Iio x).Finite := by
  classical
  let B : Set α := {x | (A ∩ Iio x).Infinite}
  by_cases hB : B.Nonempty
  · let b := hw.min B hB
    refine ⟨some b, hw.min_mem B hB, ?_⟩
    intro x hx
    by_contra hx'
    exact (hw.not_lt_min B (show x ∈ B from hx')) hx
  · refine ⟨none, by simpa using hA, ?_⟩
    intro x _
    by_contra hx
    exact hB ⟨x, hx⟩

theorem detectionFamily {α : Type u} [LinearOrder α]
    (hw : WellFounded ((· < ·) : α → α → Prop)) :
    ∃ F : Option α → α → ℕ, ∀ A : Set α, A.Infinite →
      ∃ i, ∀ n, ∃ x ∈ A, n ≤ F i x := by
  classical
  let C (i : Option α) : Set α := i.elim univ Iio
  let P (i : Option α) (s : ℕ → α) : Prop :=
    (∀ n, s n ∈ C i) ∧ ∀ x ∈ C i, ∃ n, x < s n
  let F (i : Option α) (x : α) : ℕ :=
    if hs : ∃ s, P i s then
      if hx : ∃ n, x < hs.choose n then Nat.find hx else 0
    else 0
  refine ⟨F, ?_⟩
  intro A hA
  obtain ⟨i, hInf, hFin⟩ := selectCut hw hA
  have hs : ∃ s, P i s := detectOnCut A (C i) hInf hFin
  refine ⟨i, fun n => ?_⟩
  have hsmall : (⋃ k ∈ {k : ℕ | k ≤ n}, A ∩ Iio (hs.choose k)).Finite :=
    (finite_le_nat n).biUnion fun k _ => hFin _ (hs.choose_spec.1 k)
  obtain ⟨x, hx, hx'⟩ := hInf.exists_notMem_finite hsmall
  have hhit := hs.choose_spec.2 x hx.2
  refine ⟨x, hx.1, ?_⟩
  simp only [F, dif_pos hs, dif_pos hhit]
  by_contra! h
  exact hx' (mem_iUnion.2 ⟨Nat.find hhit, mem_iUnion.2
    ⟨le_of_lt h, hx.1, Nat.find_spec hhit⟩⟩)

-- An unbounded row over the first projection puts a full fiber in any closed set.
theorem productWeight {α : Type u} (F : α → α → ℕ)
    (hF : ∀ A : Set α, A.Infinite → ∃ i, ∀ n, ∃ x ∈ A, n ≤ F i x) :
    ∃ w : (α × ℕ) → (α × ℕ) → ℕ, (∀ x y, w x y = w y x) ∧
      ∀ S : Set (α × ℕ), S.Infinite →
        (∀ x, (∀ n, ∃ y ∈ S, n ≤ w x y) → x ∈ S) → S = univ := by
  classical
  let w (x y : α × ℕ) : ℕ := max (max (F x.1 y.1) (F y.1 x.1)) (max x.2 y.2)
  refine ⟨w, fun x y => ?_, ?_⟩
  · dsimp only [w]
    rw [max_comm (F y.1 x.1), max_comm y.2]
  intro S hS hclosed
  have hyWeight (x y : α × ℕ) : y.2 ≤ w x y :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hall (hunb : ∀ n, ∃ y ∈ S, n ≤ y.2) : S = univ := by
    apply eq_univ_of_forall
    intro x
    apply hclosed
    intro n
    obtain ⟨y, hy, hny⟩ := hunb n
    exact ⟨y, hy, hny.trans (hyWeight x y)⟩
  apply hall
  by_contra! hbounded
  obtain ⟨m, hm⟩ := hbounded
  have hProj : (Prod.fst '' S).Infinite := by
    intro hFin
    apply hS
    apply (hFin.prod (finite_le_nat m)).subset
    intro y hy
    exact ⟨⟨y, hy, rfl⟩, le_of_lt (hm y hy)⟩
  obtain ⟨i, hi⟩ := hF _ hProj
  apply Nat.lt_irrefl m
  apply hm (i, m)
  apply hclosed
  intro n
  obtain ⟨z, ⟨y, hy, rfl⟩, hn⟩ := hi n
  exact ⟨y, hy, hn.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

theorem transportWeight {α β : Type u} (e : α ≃ β) (w : β → β → ℕ)
    (hSymm : ∀ x y, w x y = w y x)
    (hWeight : ∀ S : Set β, S.Infinite →
      (∀ x, (∀ n, ∃ y ∈ S, n ≤ w x y) → x ∈ S) → S = univ) :
    ∃ v : α → α → ℕ, (∀ x y, v x y = v y x) ∧
      ∀ S : Set α, S.Infinite →
        (∀ x, (∀ n, ∃ y ∈ S, n ≤ v x y) → x ∈ S) → S = univ := by
  refine ⟨fun x y => w (e x) (e y), fun x y => hSymm _ _, ?_⟩
  intro S hS hclosed
  have hImage : e '' S = univ := by
    apply hWeight _ (hS.image e.injective.injOn)
    intro x hx
    refine ⟨e.symm x, hclosed _ ?_, e.apply_symm_apply _⟩
    intro n
    obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := hx n
    exact ⟨y, hy, by simpa only [e.apply_symm_apply] using hn⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨y, hy, he⟩ : e x ∈ e '' S := hImage.symm ▸ mem_univ (e x)
  exact e.injective he ▸ hy

theorem infiniteEquivs (α : Type u) [Infinite α] :
    Nonempty (α ≃ Option α) ∧ Nonempty (α ≃ α × ℕ) := by
  have h := Cardinal.aleph0_le_mk α
  constructor <;> apply Cardinal.eq.mp
  · rw [Cardinal.mk_option, Cardinal.add_one_eq h]
  · rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.mul_eq_left h h Cardinal.aleph0_ne_zero]

-- Reciprocal weights turn unboundedness into arbitrarily small balls.
theorem ofWeight (X : Type*) (w : CofiniteTopology X → CofiniteTopology X → ℕ)
    (hs : ∀ x y, w x y = w y x)
    (hw : ∀ S : Set (CofiniteTopology X), S.Infinite →
      (∀ x, (∀ n, ∃ y ∈ S, n ≤ w x y) → x ∈ S) → S = univ) :
    ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      ∀ U : Set (CofiniteTopology X), IsOpen U ↔
        ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by
    dsimp [r]
    positivity
  have hr_anti : Antitone r := by
    intro n m hnm
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr hnm) 1
  let d (x y : CofiniteTopology X) : ℝ := if x = y then 0 else r (w x y)
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · simp [d, h]
    · exact (by simpa only [d, if_neg h] using (hr (w x y)).le)
  · intro x y
    by_cases h : x = y
    · simp [d, h]
    · simp [d, h, (hr (w x y)).ne']
  · intro x y
    simp [d, eq_comm (a := y) (b := x), hs y x]
  intro U
  rw [CofiniteTopology.isOpen_iff]
  constructor
  · intro hU x hx
    obtain ⟨n, hn⟩ := ((hU ⟨x, hx⟩).image (w x)).bddAbove
    refine ⟨r n, hr n, fun y hy => ?_⟩
    by_contra hyU
    have hxy : x ≠ y := fun h => hyU (h ▸ hx)
    have hle : w x y ≤ n := hn ⟨y, hyU, rfl⟩
    have hdist : r n ≤ d x y := by simpa only [d, if_neg hxy] using hr_anti hle
    exact (not_lt_of_ge hdist) hy
  · intro hU hne
    by_contra hInf
    have heq : Uᶜ = univ := by
      apply hw _ hInf
      intro x hx
      by_contra hxout
      have hxU : x ∈ U := by simpa using hxout
      obtain ⟨ε, hε, hball⟩ := hU x hxU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hy, hny⟩ := hx n
      have hxy : x ≠ y := fun h => hy (h ▸ hxU)
      apply hy
      apply hball
      change d x y < ε
      simpa only [d, if_neg hxy] using (hr_anti hny).trans_lt hn
    obtain ⟨x, hx⟩ := hne
    exact (show x ∈ Uᶜ from heq.symm ▸ mem_univ x) hx

end CofiniteSymmetric

open Set CofiniteSymmetric

theorem OMA.solution : type_of% @OMA.S_mo_501062.main := by
  classical
  intro X
  let Y := CofiniteTopology X
  rcases finite_or_infinite Y with hY | hY
  · let : Finite Y := hY
    exact ofWeight X (fun _ _ => 0) (fun _ _ => rfl)
      (fun S hS _ => False.elim (hS S.toFinite))
  · let : Infinite Y := hY
    let : LinearOrder Y := linearOrderOfSTO WellOrderingRel
    have hw : WellFounded ((· < ·) : Y → Y → Prop) := WellOrderingRel.isWellOrder.wf
    obtain ⟨F, hF⟩ := detectionFamily hw
    obtain ⟨⟨eIndex⟩, ⟨eProd⟩⟩ := infiniteEquivs Y
    have hDetect : ∀ A : Set Y, A.Infinite →
        ∃ i, ∀ n, ∃ x ∈ A, n ≤ F (eIndex i) x := by
      intro A hA
      obtain ⟨i, hi⟩ := hF A hA
      refine ⟨eIndex.symm i, ?_⟩
      simpa only [eIndex.apply_symm_apply] using hi
    obtain ⟨w, hws, hwd⟩ := productWeight (fun i => F (eIndex i)) hDetect
    obtain ⟨v, hvs, hvd⟩ := transportWeight eProd w hws hwd
    exact ofWeight X v hvs hvd
