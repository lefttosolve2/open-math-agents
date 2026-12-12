import OMAStatements.S_mo_212111
import Mathlib

open OMA.S_mo_212111
universe u

theorem OMA.p1 : (∀ (R₁ R₂ R' : Type u) [CommRing R₁] [CommRing R₂] [CommRing R']
      (f₁ : R₁ →+* R') (f₂ : R₂ →+* R'),
      Function.Surjective f₁ →
      ∃ (inst : CommRing (MilnorPullback f₁ f₂))
        (p₁ : @RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _)
        (p₂ : @RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _),
        (∀ x, f₁ (p₁ x) = f₂ (p₂ x)) ∧
        Function.Surjective p₂ ∧
        (∀ a : R₁, ∀ b : R₂, f₁ a = f₂ b → ∃! x : MilnorPullback f₁ f₂,
          p₁ x = a ∧ p₂ x = b) ∧
        (∀ r' : R', ∃ (a : R₁) (b : R₂), f₁ a - f₂ b = r')) := by
  intro R₁ R₂ R' _ _ _ f₁ f₂ hf
  let S : Subring (R₁ × R₂) := (f₁.comp (RingHom.fst R₁ R₂)).eqLocus (f₂.comp (RingHom.snd R₁ R₂))
  let inst : CommRing (MilnorPullback f₁ f₂) := (inferInstance : CommRing S)
  let p₁ : @RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _ :=
    (RingHom.fst R₁ R₂).comp S.subtype
  let p₂ : @RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _ :=
    (RingHom.snd R₁ R₂).comp S.subtype
  refine ⟨inst, p₁, p₂, fun x => x.2, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := hf (f₂ b)
    exact ⟨⟨(a, b), ha⟩, rfl⟩
  · intro a b h
    refine ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨a', b'⟩, h'⟩ ⟨e1, e2⟩
    change a' = a at e1
    change b' = b at e2
    subst e1; subst e2; rfl
  · intro r'
    obtain ⟨a, ha⟩ := hf r'
    exact ⟨a, 0, by simp [ha]⟩

theorem OMA.p2 : ((∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Function.Surjective f → Function.Surjective B.toFun) ∧
     (∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Subsingleton M → Subsingleton M')) := by
  constructor
  · intro R R' _ _ f M _ _ M' _ _ B hf m'
    obtain ⟨l, hl⟩ := B.span m'
    subst hl
    induction l with
    | nil => exact ⟨0, B.map_zero⟩
    | cons p l ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨r, hr⟩ := hf p.1
      refine ⟨r • p.2 + m, ?_⟩
      simp only [List.map_cons, List.foldr_cons]
      rw [B.map_add, B.map_smul, hm, hr]
  · intro R R' _ _ f M _ _ M' _ _ B hM
    have h0 : ∀ m : M, B.toFun m = 0 := fun m => by rw [Subsingleton.elim m 0, B.map_zero]
    have key : ∀ m' : M', m' = 0 := by
      intro m'
      obtain ⟨l, hl⟩ := B.span m'
      subst hl
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [h0, smul_zero, zero_add]; exact ih
    exact ⟨fun a b => by rw [key a, key b]⟩

theorem OMA.step (T : CofiberHomotopyTriple.{u}) (n : ℤ)
    (H : ∀ k < n, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)) :
    Subsingleton (T.G₁ n) ∧ Subsingleton (T.G₂ n) ∧ Subsingleton (T.G' n) := by
  let _ := T.inst₁ n
  let _ := T.inst₂ n
  let _ := T.inst' n
  have hs := T.bottom_surj₁ n H
  have hinj := (T.mv_bij n).1
  have h2 : ∀ b : T.G₂ n, b = 0 := by
    intro b
    obtain ⟨a, ha⟩ := hs (T.α₂ n b)
    have := @hinj (a, b) (0, 0) (by simp [ha])
    exact (Prod.ext_iff.mp this).2
  have s2 : Subsingleton (T.G₂ n) := ⟨fun x y => by rw [h2 x, h2 y]⟩
  have s' := T.bottom_zero₂ n H s2
  have h1 : ∀ a : T.G₁ n, a = 0 := by
    intro a
    have := @hinj (a, 0) (0, 0) (by simp only [map_zero, sub_zero]; exact Subsingleton.elim _ _)
    exact (Prod.ext_iff.mp this).1
  exact ⟨⟨fun x y => by rw [h1 x, h1 y]⟩, s2, s'⟩

theorem OMA.p3 : (∀ (T : CofiberHomotopyTriple.{u}),
      IsConnective T →
      ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)) := by
  intro T ⟨n₀, h₀⟩
  have key : ∀ n, n₀ ≤ n → ∀ k < n,
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    intro n hn
    induction n, hn using Int.le_induction with
    | base => exact h₀
    | succ n hn ih =>
      intro k hk
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk) with h | h
      · exact ih k h
      · subst h; exact OMA.step T k ih
  intro k
  exact key (max n₀ (k+1)) (le_max_left _ _) k (lt_of_lt_of_le (lt_add_one k) (le_max_right _ _))

theorem OMA.p4 : (∀ (C D : SmallCat.{u}) (F : SmallFunctor C D) (R : SmallFunctor D C),
      MilnorDescentAdjunction C D F R → Nonempty (CatEquivalence C D F R)) := by
  intro C D F R A
  exact ⟨{
    η := A.η, η_iso := A.η_iso, η_nat := A.η_nat, ε := A.ε,
    ε_iso := fun Y => A.ε_iso_of_cofiber_zero Y (OMA.p3 _ (A.cofiber_conn Y)),
    ε_nat := A.ε_nat }⟩

theorem OMA.p5 : (∃ (T : CofiberHomotopyTriple.{0}),
      ∀ k : ℤ, ¬ Subsingleton (T.G₁ k) ∧ ¬ Subsingleton (T.G₂ k) ∧ ¬ Subsingleton (T.G' k)) := by
  have nz : ¬ Subsingleton ℤ := fun h => absurd (h.elim 0 1) (by decide)
  have nz2 : ¬ Subsingleton (ℤ × ℤ) := fun h => absurd (h.elim (0,0) (1,0)) (by decide)
  refine ⟨{
    G₁ := fun _ => ℤ, G₂ := fun _ => ℤ, G' := fun _ => ℤ × ℤ,
    inst₁ := fun _ => inferInstance, inst₂ := fun _ => inferInstance,
    inst' := fun _ => inferInstance,
    α₁ := fun _ => AddMonoidHom.inl ℤ ℤ, α₂ := fun _ => -AddMonoidHom.inr ℤ ℤ,
    mv_bij := ?_, bottom_surj₁ := ?_, bottom_zero₂ := ?_ }, ?_⟩
  · intro k
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp [Prod.ext_iff] at h
      simp [h]
    · rintro ⟨a, b⟩
      exact ⟨(a, b), by simp [Prod.ext_iff]⟩
  · intro n H
    exact absurd (H (n-1) (by omega)).1 nz
  · intro n H
    exact absurd (H (n-1) (by omega)).1 nz
  · intro k
    exact ⟨nz, nz, nz2⟩

theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  exact ⟨OMA.p1, OMA.p2, OMA.p3, OMA.p4, OMA.p5⟩
