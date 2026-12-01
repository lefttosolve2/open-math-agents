import OMAStatements.S_mo_330178

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OMA.P_mo_330178

universe u

private structure X : Type u where
  val : Option ℕ

private def tail (n : ℕ) : Set X.{u} :=
  {x | x = ⟨none⟩ ∨ ∃ k, n < k ∧ x = ⟨some k⟩}

private def init (n : ℕ) : Set X.{u} :=
  {x | ∃ k ≤ n, x = ⟨some k⟩}

private lemma tail_compl (n : ℕ) : (tail.{u} n)ᶜ = init.{u} n := by
  ext ⟨v⟩
  cases v with
  | none => simp [tail, init]
  | some k =>
    simp only [Set.mem_compl_iff, tail, init, Set.mem_setOf_eq, X.mk.injEq, reduceCtorEq, false_or,
      Option.some.injEq]
    constructor
    · intro h
      refine ⟨k, ?_, rfl⟩
      by_contra hlt
      exact h ⟨k, by omega, rfl⟩
    · rintro ⟨m, hm, hmk⟩ ⟨j, hj, hjk⟩
      omega

private lemma init_compl (n : ℕ) : (init.{u} n)ᶜ = tail.{u} n := by
  rw [← tail_compl, compl_compl]

private lemma tail_inter (m n : ℕ) : tail.{u} m ∩ tail.{u} n = tail.{u} (max m n) := by
  ext ⟨v⟩
  cases v with
  | none => simp [tail]
  | some k =>
    simp only [Set.mem_inter_iff, tail, Set.mem_setOf_eq, X.mk.injEq, reduceCtorEq, false_or,
      Option.some.injEq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨k, by omega, rfl⟩, ⟨k, by omega, rfl⟩⟩

private lemma tail_subset_tail {m n : ℕ} (h : n ≤ m) : tail.{u} m ⊆ tail.{u} n := by
  rintro ⟨v⟩ hv
  cases v with
  | none => left; rfl
  | some k =>
    rcases hv with h0 | ⟨a, ha, hka⟩
    · cases h0
    · right; exact ⟨a, by omega, hka⟩

private lemma tail_strictMono_rev {m n : ℕ} (h : m < n) : tail.{u} n ⊂ tail.{u} m := by
  refine ⟨tail_subset_tail (le_of_lt h), ?_⟩
  intro hsub
  have hm : (⟨some n⟩ : X.{u}) ∈ tail.{u} m := Or.inr ⟨n, h, rfl⟩
  have hn := hsub hm
  rcases hn with h0 | ⟨k, hk, hkn⟩
  · cases h0
  · cases hkn; omega

private lemma tail_ne_empty (n : ℕ) : tail.{u} n ≠ ∅ := by
  intro h
  have : (⟨none⟩ : X.{u}) ∈ tail.{u} n := Or.inl rfl
  rw [h] at this
  exact this

private lemma tail_ne_univ (n : ℕ) : tail.{u} n ≠ Set.univ := by
  intro h
  have : (⟨some 0⟩ : X.{u}) ∈ tail.{u} n := by rw [h]; trivial
  rcases this with h0 | ⟨k, hk, hk0⟩
  · cases h0
  · cases hk0; omega

private def isOpenX (U : Set X.{u}) : Prop :=
  U = ∅ ∨ U = Set.univ ∨ ∃ n : ℕ, U = tail.{u} n

private local instance instTopologicalSpaceX : TopologicalSpace X.{u} where
  IsOpen := isOpenX.{u}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | ⟨m, rfl⟩
    · left; simp
    · simpa using ht
    · rcases ht with rfl | rfl | ⟨n, rfl⟩
      · left; simp
      · right; right; exact ⟨m, by simp⟩
      · right; right; exact ⟨max m n, tail_inter m n⟩
  isOpen_sUnion S hS := by
    classical
    by_cases huniv : Set.univ ∈ S
    · right; left
      exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨Set.univ, huniv, trivial⟩
    · by_cases htail : ∃ n : ℕ, tail.{u} n ∈ S
      · right; right
        let n0 := Nat.find htail
        have hn0 : tail.{u} n0 ∈ S := Nat.find_spec htail
        refine ⟨n0, Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem hn0)⟩
        intro x hx
        rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
        rcases hS U hUS with rfl | rfl | ⟨m, rfl⟩
        · exact hxU.elim
        · exact absurd hUS huniv
        · have hle : n0 ≤ m := Nat.find_min' htail hUS
          exact tail_subset_tail hle hxU
      · left
        ext x
        simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro U hUS hxU
        rcases hS U hUS with rfl | rfl | ⟨m, rfl⟩
        · exact hxU
        · exact huniv hUS
        · exact htail ⟨m, hUS⟩

private lemma isClosed_iff_X (F : Set X.{u}) :
    IsClosed F ↔ F = ∅ ∨ F = Set.univ ∨ ∃ n : ℕ, F = init.{u} n := by
  rw [← isOpen_compl_iff]
  change isOpenX Fᶜ ↔ _
  unfold isOpenX
  constructor
  · rintro (h | h | ⟨n, h⟩)
    · right; left; exact Set.compl_empty_iff.mp h
    · left; exact Set.compl_univ_iff.mp h
    · right; right; exact ⟨n, by rw [← compl_compl F, h, tail_compl]⟩
  · rintro (rfl | rfl | ⟨n, rfl⟩)
    · right; left; simp
    · left; simp
    · right; right; exact ⟨n, init_compl n⟩

private lemma closure_singleton_some (n : ℕ) :
    closure ({(⟨some n⟩ : X.{u})} : Set X.{u}) = init.{u} n := by
  have hcl : IsClosed (init.{u} n) := (isClosed_iff_X _).mpr (Or.inr (Or.inr ⟨n, rfl⟩))
  have hmem : (⟨some n⟩ : X.{u}) ∈ init.{u} n := ⟨n, le_rfl, rfl⟩
  refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr hmem) hcl) ?_
  have hc := isClosed_closure (s := ({(⟨some n⟩ : X.{u})} : Set X.{u}))
  rcases (isClosed_iff_X _).mp hc with h0 | huniv | ⟨m, hm⟩
  · exfalso
    have : (⟨some n⟩ : X.{u}) ∈ closure ({(⟨some n⟩ : X.{u})} : Set X.{u}) :=
      subset_closure (Set.mem_singleton _)
    rw [h0] at this; exact this
  · rw [huniv]; exact Set.subset_univ _
  · rw [hm]
    have hmem' : (⟨some n⟩ : X.{u}) ∈ init.{u} m := by
      rw [← hm]; exact subset_closure (Set.mem_singleton _)
    rcases hmem' with ⟨k, hkm, hkn⟩
    cases hkn
    rintro x ⟨j, hjn, rfl⟩
    exact ⟨j, le_trans hjn hkm, rfl⟩

private lemma closure_singleton_none :
    closure ({(⟨none⟩ : X.{u})} : Set X.{u}) = Set.univ := by
  have hc := isClosed_closure (s := ({(⟨none⟩ : X.{u})} : Set X.{u}))
  rcases (isClosed_iff_X _).mp hc with h0 | huniv | ⟨m, hm⟩
  · exfalso
    have : (⟨none⟩ : X.{u}) ∈ closure ({(⟨none⟩ : X.{u})} : Set X.{u}) :=
      subset_closure (Set.mem_singleton _)
    rw [h0] at this; exact this
  · exact huniv
  · exfalso
    have : (⟨none⟩ : X.{u}) ∈ init.{u} m := by
      rw [← hm]; exact subset_closure (Set.mem_singleton _)
    rcases this with ⟨k, _, hk⟩
    cases hk

private local instance instNoetherianSpaceX : NoetherianSpace X.{u} := by
  refine ⟨⟨fun U => ?_⟩⟩
  have hacc_univ : Acc (fun a b : Opens X.{u} => b < a) ⊤ := by
    refine Acc.intro ⊤ fun b hb => ?_
    exact absurd hb (not_lt_of_ge le_top)
  have hacc_tail : ∀ n : ℕ, ∀ V : Opens X.{u}, (V : Set X.{u}) = tail.{u} n →
      Acc (fun a b : Opens X.{u} => b < a) V := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V hV
      refine Acc.intro V fun W hW => ?_
      rcases W.isOpen with h0 | huniv | ⟨m, hm⟩
      · exfalso
        have hsub : (V : Set X.{u}) ⊆ (W : Set X.{u}) := hW.le
        rw [hV, h0] at hsub
        exact tail_ne_empty n (Set.subset_empty_iff.mp hsub)
      · have htop : W = ⊤ := Opens.ext huniv
        rw [htop]
        exact hacc_univ
      · have hmn : m < n := by
          by_contra hge
          have hle : n ≤ m := Nat.le_of_not_lt hge
          have hsub1 : (W : Set X.{u}) ⊆ (V : Set X.{u}) := by
            rw [hm, hV]; exact tail_subset_tail hle
          exact not_lt_of_ge hsub1 hW
        exact ih m hmn W hm
  rcases U.isOpen with h0 | huniv | ⟨n, hn⟩
  · refine Acc.intro U fun W hW => ?_
    rcases W.isOpen with hW0 | hWuniv | ⟨n, hn⟩
    · exfalso
      have heq : U = W := Opens.ext (h0.trans hW0.symm)
      exact ne_of_lt hW heq
    · have htop : W = ⊤ := Opens.ext hWuniv
      rw [htop]; exact hacc_univ
    · exact hacc_tail n W hn
  · have htop : U = ⊤ := Opens.ext huniv
    rw [htop]; exact hacc_univ
  · exact hacc_tail n U hn

private local instance instT0SpaceX : T0Space X.{u} := by
  refine ⟨fun x y hxy => ?_⟩
  have hcl : closure ({x} : Set X.{u}) = closure ({y} : Set X.{u}) :=
    inseparable_iff_closure_eq.mp hxy
  rcases x with ⟨vx⟩
  rcases y with ⟨vy⟩
  cases vx with
  | none =>
    cases vy with
    | none => rfl
    | some n =>
      rw [closure_singleton_none, closure_singleton_some] at hcl
      have : (⟨none⟩ : X.{u}) ∈ init.{u} n := by rw [← hcl]; trivial
      rcases this with ⟨k, _, hk⟩; cases hk
  | some m =>
    cases vy with
    | none =>
      rw [closure_singleton_none, closure_singleton_some] at hcl
      have : (⟨none⟩ : X.{u}) ∈ init.{u} m := by rw [hcl]; trivial
      rcases this with ⟨k, _, hk⟩; cases hk
    | some n =>
      rw [closure_singleton_some, closure_singleton_some] at hcl
      have hm : (⟨some m⟩ : X.{u}) ∈ init.{u} n := by rw [← hcl]; exact ⟨m, le_rfl, rfl⟩
      have hn : (⟨some n⟩ : X.{u}) ∈ init.{u} m := by rw [hcl]; exact ⟨n, le_rfl, rfl⟩
      rcases hm with ⟨a, han, ham⟩
      rcases hn with ⟨b, hbm, hbn⟩
      cases ham; cases hbn
      congr 2; omega

private local instance instQuasiSoberX : QuasiSober X.{u} := by
  refine ⟨fun {S} hSirr hScl => ?_⟩
  rcases (isClosed_iff_X S).mp hScl with rfl | rfl | ⟨n, rfl⟩
  · exact absurd hSirr.nonempty Set.not_nonempty_empty
  · exact ⟨⟨none⟩, by rw [IsGenericPoint, closure_singleton_none]⟩
  · exact ⟨⟨some n⟩, by rw [IsGenericPoint, closure_singleton_some]⟩

private local instance instPrespectralSpaceX : PrespectralSpace X.{u} where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.1) ?_
    intro x U hx hU
    exact ⟨U, ⟨hU, NoetherianSpace.isCompact U⟩, hx, le_rfl⟩

private local instance instQuasiSeparatedSpaceX : QuasiSeparatedSpace X.{u} where
  inter_isCompact _ _ _ _ _ _ := NoetherianSpace.isCompact _

private local instance instSpectralSpaceX : SpectralSpace X.{u} where

private lemma no_homeo_primeSpectrum (R : Type u) [CommRing R] [IsNoetherianRing R]
    (e : PrimeSpectrum R ≃ₜ X.{u}) : False := by
  let p : ℕ → PrimeSpectrum R := fun n => e.symm ⟨some n⟩
  have hstrict : ∀ n : ℕ, (p (n + 1)).asIdeal < (p n).asIdeal := by
    intro n
    have hle : (p (n + 1)).asIdeal ≤ (p n).asIdeal := by
      have hmemX : (⟨some n⟩ : X.{u}) ∈ closure ({(⟨some (n + 1)⟩ : X.{u})} : Set X.{u}) := by
        rw [closure_singleton_some]
        exact ⟨n, Nat.le_succ n, rfl⟩
      have hmemP : p n ∈ closure ({p (n + 1)} : Set (PrimeSpectrum R)) := by
        have h1 : e.symm ⟨some n⟩ ∈ e.symm '' closure ({(⟨some (n + 1)⟩ : X.{u})} : Set X.{u}) :=
          ⟨⟨some n⟩, hmemX, rfl⟩
        rw [e.symm.image_closure, Set.image_singleton] at h1
        exact h1
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at hmemP
      exact hmemP
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hpeq : p (n + 1) = p n := PrimeSpectrum.ext heq
    have hxeq : (⟨some (n + 1)⟩ : X.{u}) = ⟨some n⟩ := e.symm.injective hpeq
    cases hxeq
  have hne_top : (p 0).asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hind : ∀ n : ℕ, (p n).asIdeal.height + n ≤ (p 0).asIdeal.height := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (p (n + 1)).asIdeal.height + 1 ≤ (p n).asIdeal.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime (hstrict n)
      calc (p (n + 1)).asIdeal.height + (n + 1 : ℕ)
          = (p (n + 1)).asIdeal.height + 1 + (n : ℕ) := by push_cast; ring
        _ ≤ (p n).asIdeal.height + (n : ℕ) := add_le_add h1 le_rfl
        _ ≤ (p 0).asIdeal.height := ih
  have hbad := hind (k + 1)
  rw [← hk] at hbad
  have hle : ((k + 1 : ℕ) : ENat) ≤ (k : ENat) := le_trans le_add_self hbad
  have hnat : k + 1 ≤ k := by exact_mod_cast hle
  omega

private lemma main_proof :
    ¬ ∃ G : OMA.S_mo_330178.SpectralObject.{u} ⥤ OMA.S_mo_330178.AffineObject.{u},
      G ⋙ OMA.S_mo_330178.underlying = OMA.S_mo_330178.inclusion := by
  rintro ⟨G, hG⟩
  let Xobj : OMA.S_mo_330178.SpectralObject.{u} :=
    ⟨TopCat.of X.{u}, inferInstance, inferInstance⟩
  have hobj : Scheme.forgetToTop.obj (G.obj Xobj).scheme = TopCat.of X.{u} := by
    have h := congr_arg (fun F => F.obj Xobj) hG
    exact h
  obtain ⟨R, hNoeth, ⟨iso⟩⟩ := (G.obj Xobj).presentation
  haveI : IsNoetherianRing R := hNoeth
  let isoTop : Scheme.forgetToTop.obj (Spec R) ≅ TopCat.of X.{u} :=
    (Scheme.forgetToTop.mapIso iso.symm).trans (eqToIso hobj)
  let e : PrimeSpectrum R ≃ₜ X.{u} := TopCat.homeoOfIso isoTop
  exact no_homeo_primeSpectrum R e

end OMA.P_mo_330178

theorem OMA.solution : type_of% @OMA.S_mo_330178.main :=
  OMA.P_mo_330178.main_proof
