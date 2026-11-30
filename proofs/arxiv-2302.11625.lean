import OMAStatements.S_arxiv_2302_11625

-- Johnson and Melikyan, Proposition 4.2. Statement: @unbowedgod. Proof: @my-other-github-account.
open OMA.S_arxiv_2302_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hg q d ℓ m
  dsimp only
  let A := Algebra.adjoin K {x : R | IsNormalElement x}
  have hn (e : R ≃ₐ[K] R) {x : R} (hx : IsNormalElement x) : IsNormalElement (e x) := by
    unfold IsNormalElement at *
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w,rfl⟩ := e.surjective z
      obtain ⟨v,hv⟩ := hx.le (Set.mem_range_self w)
      exact ⟨e v, by simpa using congrArg e hv⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨w,rfl⟩ := e.surjective z
      obtain ⟨v,hv⟩ := hx.ge (Set.mem_range_self w)
      exact ⟨e v, by simpa using congrArg e hv⟩
  have ha (e : R ≃ₐ[K] R) : A ≤ A.comap e.toAlgHom :=
    Algebra.adjoin_le fun _ hx => Algebra.subset_adjoin (hn e hx)
  let S := normalPiece grade d
  let c : K := ↑(q ^ m)
  have hs (y : R) : φ y ∈ S ↔ y ∈ S := by
    change (_ ∈ A ∧ _ ∈ grade d) ↔ (_ ∈ A ∧ _ ∈ grade d)
    constructor
    · intro ⟨h,k⟩
      exact ⟨by simpa using (show φ.symm (φ y) ∈ A from ha φ.symm h), (hg _ _).mp k⟩
    · intro ⟨h,k⟩; exact ⟨ha φ h, (hg _ _).mpr k⟩
  have he (x y : R) : φ x * φ y = c • (φ y * φ x) ↔ x*y = c • (y*x) := by
    simpa only [map_mul, AlgEquiv.toLinearEquiv_apply, map_smul] using (φ.injective.eq_iff (a := x*y) (b := c • (y*x)))
  have mapped (P Q : Submodule K R) (h : ∀ x, φ x ∈ Q ↔ x ∈ P) :
      P.map φ.toLinearEquiv.toLinearMap = Q := by
    ext z; obtain ⟨x,rfl⟩ := φ.surjective z
    constructor
    · rintro ⟨y,hy,hyx⟩; obtain rfl := φ.injective (show φ y = φ x from hyx); exact (h _).mpr hy
    · exact fun hx => ⟨x,(h x).mp hx,rfl⟩
  constructor
  · apply mapped
    intro x
    change (φ x ∈ grade 1 ∧ ∀ y ∈ S, _) ↔ (x ∈ grade 1 ∧ ∀ y ∈ S, _)
    rw [hg]; apply and_congr_right; intro _; constructor
    · intro h y hy; exact (he _ _).mp (h _ ((hs y).mpr hy))
    · intro h z hz; obtain ⟨y,rfl⟩ := φ.surjective z; exact (he _ _).mpr (h _ ((hs y).mp hz))
  · have hr (x : R) : Module.rank K (commutingWith S c x) = Module.rank K (commutingWith S c (φ x)) := by
      apply LinearEquiv.rank_eq
      apply φ.toLinearEquiv.ofSubmodules
      apply mapped; intro y
      exact and_congr (hs y) (he x y)
    ext z; obtain ⟨x,rfl⟩ := φ.surjective z
    constructor
    · rintro ⟨y,⟨hy,hd⟩,hyx⟩; obtain rfl := φ.injective hyx
      exact ⟨(hg _ _).mpr hy,(hr _).symm.trans hd⟩
    · rintro ⟨hy,hd⟩; exact ⟨x,⟨(hg _ _).mp hy,(hr _).trans hd⟩,rfl⟩
