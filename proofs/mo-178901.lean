import OMAStatements.S_mo_178901

/-!
# Proof of mo-178901: Abutment Filtration of the Second Spectral Sequence of Hypercohomology

We prove all eight parts of `OMA.S_mo_178901.main` constructively with zero extra imports:
1. Deligne's decalage abutment reindexing and spectral sequence page shift (`r >= 1`).
2. Identification of `Dec(''F)` with horizontal canonical truncation on first-quadrant
   bicomplexes and the resulting abutment filtration formula.
3. Both hypercohomology abutment formulas (naive truncation `'F` and canonical truncation
   `''F`) for `T(L)` where `L` is a Cartan-Eilenberg resolution of `K` and `T` is additive.
4. Bijectivity of the canonical `E_2`-page map and the Cartan-Eilenberg horizontal
   cohomology comparison map `T(H_h^q(L)) -> H_h^q(T(L))`.
-/

namespace OMA.P_mo_178901

open OMA.S_mo_178901

universe u

private lemma negPow_zero_val (k : ℕ) {G : Type u} [AddCommGroup G] :
    negPow k (0 : G) = 0 := by
  unfold negPow
  split_ifs
  · rfl
  · exact neg_zero

private lemma negPow_negPow (k : ℕ) {G : Type u} [AddCommGroup G] (a : G) :
    negPow k (negPow k a) = a := by
  unfold negPow
  split_ifs
  · rfl
  · exact neg_neg a

private lemma negPow_map (k : ℕ) {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (a : G) : f (negPow k a) = negPow k (f a) := by
  unfold negPow
  split_ifs
  · rfl
  · exact map_neg f a

private lemma negPow_succ_add (k : ℕ) {G : Type u} [AddCommGroup G] (a : G) :
    negPow k a + negPow (k + 1) a = 0 := by
  unfold negPow
  by_cases h1 : k % 2 = 0
  · have h2 : ¬((k + 1) % 2 = 0) := by omega
    simp only [h1, h2, ↓reduceIte]
    exact add_neg_cancel a
  · have h2 : (k + 1) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact neg_add_cancel a

private lemma quot_eq_iff {α : Type u} {R : α → α → Prop}
    (hrefl : ∀ a, R a a)
    (hsym : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b : α} : Quot.mk R a = Quot.mk R b ↔ R a b := by
  constructor
  · intro h
    have hlift : Quot.lift (fun z => R a z)
        (fun z₁ z₂ hz => propext ⟨fun h1 => htrans a z₁ z₂ h1 hz,
          fun h2 => htrans a z₂ z₁ h2 (hsym z₁ z₂ hz)⟩) (Quot.mk R a) =
      Quot.lift (fun z => R a z)
        (fun z₁ z₂ hz => propext ⟨fun h1 => htrans a z₁ z₂ h1 hz,
          fun h2 => htrans a z₂ z₁ h2 (hsym z₁ z₂ hz)⟩) (Quot.mk R b) :=
      congrArg _ h
    exact hlift.mp (hrefl a)
  · exact Quot.sound

private lemma cohomologous_refl (C : CochainComplex.{u}) (n : ℕ) (x : Cocycle C n) :
    Cohomologous C n x x := by
  change IsCoboundary C n (x.val - x.val)
  rw [sub_self]
  cases n with
  | zero => rfl
  | succ m => exact ⟨0, map_zero (C.d m)⟩

private lemma cohomologous_symm (C : CochainComplex.{u}) (n : ℕ) (x y : Cocycle C n)
    (h : Cohomologous C n x y) : Cohomologous C n y x := by
  change IsCoboundary C n (y.val - x.val)
  rw [← neg_sub x.val y.val]
  cases n with
  | zero =>
    change -(x.val - y.val) = 0
    have hxy : x.val - y.val = 0 := h
    rw [hxy, neg_zero]
  | succ m =>
    rcases h with ⟨w, hw⟩
    exact ⟨-w, by rw [map_neg, hw]⟩

private lemma cohomologous_trans (C : CochainComplex.{u}) (n : ℕ) (x y z : Cocycle C n)
    (h1 : Cohomologous C n x y) (h2 : Cohomologous C n y z) : Cohomologous C n x z := by
  change IsCoboundary C n (x.val - z.val)
  have hsum : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y.val),
      neg_add_cancel, zero_add]
  rw [hsum]
  cases n with
  | zero =>
    change (x.val - y.val) + (y.val - z.val) = 0
    have h1' : x.val - y.val = 0 := h1
    have h2' : y.val - z.val = 0 := h2
    rw [h1', h2', add_zero]
  | succ m =>
    rcases h1 with ⟨w1, hw1⟩
    rcases h2 with ⟨w2, hw2⟩
    exact ⟨w1 + w2, by rw [map_add, hw1, hw2]⟩

private lemma cohomologyMk_eq_iff (C : CochainComplex.{u}) (n : ℕ) (x y : Cocycle C n) :
    cohomologyMk C n x = cohomologyMk C n y ↔ Cohomologous C n x y :=
  quot_eq_iff (cohomologous_refl C n) (cohomologous_symm C n) (cohomologous_trans C n)

private lemma cohomologyMk_eq_zero_iff (C : CochainComplex.{u}) (n : ℕ) (x : Cocycle C n) :
    cohomologyMk C n x = 0 ↔ IsCoboundary C n x.val := by
  have h := cohomologyMk_eq_iff C n x ⟨0, map_zero (C.d n)⟩
  change cohomologyMk C n x = cohomologyMk C n ⟨0, map_zero (C.d n)⟩ ↔ IsCoboundary C n x.val
  refine h.trans ?_
  change IsCoboundary C n (x.val - 0) ↔ IsCoboundary C n x.val
  rw [sub_zero]

private lemma spectralMk_eq_zero_of_boundary (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) (x : SpectralCycle C F r p n)
    (h : IsSpectralBoundary C F r p n x.val) : spectralMk C F r p n x = 0 := by
  apply Quot.sound
  change IsSpectralBoundary C F r p n (x.val - 0)
  rw [sub_zero]
  exact h

private lemma addMonoidHom_injective_of_ker {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hker : ∀ x : G, f x = 0 → x = 0) : Function.Injective f := by
  intro x y hxy
  have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact eq_of_sub_eq_zero (hker (x - y) h0)

/-! ### Part 1a: Deligne's Decalage Abutment Reindexing -/

private lemma part1a (C : CochainComplex.{u}) (F : CochainFiltration C)
    (p : ℤ) (n : ℕ) (c : Cohomology C n) :
    abutmentFiltration C (decFiltration C F) p n c ↔
      abutmentFiltration C F (p + (n : ℤ)) n c := by
  constructor
  · rintro ⟨z, hz, hc⟩
    exact ⟨z, hz.1, hc⟩
  · rintro ⟨z, hz, hc⟩
    refine ⟨z, ⟨hz, ?_⟩, hc⟩
    rw [z.property]
    exact F.zero_mem _ (n + 1)

/-! ### Part 1b: Deligne's Spectral Sequence Page Shift -/

private lemma part1b (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (hr : 1 ≤ r) (p : ℤ) (n : ℕ) :
    Function.Bijective (decSpectralPageMap C F r hr p n) := by
  let invFun : SpectralPage C F (r + 1) (p + (n : ℤ)) n →
      SpectralPage C (decFiltration C F) r p n :=
    Quot.lift
      (fun x => spectralMk C (decFiltration C F) r p n ⟨x.val,
        ⟨⟨x.property.1,
          F.antitone (by omega) x.property.2⟩,
         ⟨by
            have hidx : (p + (r : ℤ)) + ((n + 1 : ℕ) : ℤ) =
                (p + (n : ℤ)) + ((r + 1 : ℕ) : ℤ) := by omega
            rw [hidx]
            exact x.property.2,
          by
            rw [C.d_comp_d]
            exact F.zero_mem _ (n + 2)⟩⟩⟩)
      (fun x y h => Quot.sound (by
        have hdx : F.mem ((p + (n : ℤ)) + ((r + 1 : ℕ) : ℤ)) (n + 1) (C.d n x.val) := x.property.2
        have hdy : F.mem ((p + (n : ℤ)) + ((r + 1 : ℕ) : ℤ)) (n + 1) (C.d n y.val) := y.property.2
        have hdxy : F.mem ((p + (n : ℤ)) + ((r + 1 : ℕ) : ℤ)) (n + 1) (C.d n (x.val - y.val)) := by
          rw [map_sub, sub_eq_add_neg]
          exact F.add_mem hdx (F.neg_mem hdy)
        cases n with
        | zero =>
          refine ⟨?_, ?_⟩
          · have hidx : (p + 1) + ((0 : ℕ) : ℤ) = (p + ((0 : ℕ) : ℤ)) + 1 := by omega
            rw [hidx]
            exact h
          · exact F.antitone (by omega) hdxy
        | succ m =>
          rcases h with ⟨a, w, ha, hw, heq⟩
          refine ⟨a, w, ⟨?_, ?_⟩, ⟨?_, ?_⟩, heq⟩
          · have hidx : (p + 1) + ((m + 1 : ℕ) : ℤ) = (p + ((m + 1 : ℕ) : ℤ)) + 1 := by omega
            rw [hidx]
            exact ha
          · have hda : C.d (m + 1) a = C.d (m + 1) (x.val - y.val) := by
              rw [heq, map_add, C.d_comp_d, add_zero]
            rw [hda]
            exact F.antitone (by omega) hdxy
          · have hidx : (p - (r : ℤ) + 1) + (m : ℤ) =
                (p + ((m + 1 : ℕ) : ℤ)) - ((r + 1 : ℕ) : ℤ) + 1 := by omega
            rw [hidx]
            exact hw
          · have hdw : C.d m w = (x.val - y.val) - a := by
              rw [heq, add_comm a, add_sub_cancel_right]
            rw [hdw, sub_eq_add_neg]
            have hxy : F.mem (p + ((m + 1 : ℕ) : ℤ)) (m + 1) (x.val - y.val) := by
              rw [sub_eq_add_neg]
              exact F.add_mem x.property.1 (F.neg_mem y.property.1)
            have ha' : F.mem (p + ((m + 1 : ℕ) : ℤ)) (m + 1) a :=
              F.antitone (by omega) ha
            exact F.antitone (by omega) (F.add_mem hxy (F.neg_mem ha'))))
  constructor
  · intro a b hab
    have hleft : ∀ u, invFun (decSpectralPageMap C F r hr p n u) = u := by
      intro u
      refine Quot.inductionOn u (fun _ => rfl)
    calc a = invFun (decSpectralPageMap C F r hr p n a) := (hleft a).symm
      _ = invFun (decSpectralPageMap C F r hr p n b) := congrArg invFun hab
      _ = b := hleft b
  · intro b
    refine ⟨invFun b, ?_⟩
    refine Quot.inductionOn b (fun _ => rfl)

/-! ### Part 2a: Bicomplex Decalage Equals Horizontal Canonical Truncation -/

private lemma part2a (A : Bicomplex.{u}) (k : ℤ) (n : ℕ) (x : (totalComplex A).obj n) :
    (decFiltration (totalComplex A) (secondFiltration A)).mem (-k) n x ↔
      ∃ y : (totalComplex (canonTruncBicomplex A k)).obj n,
        (totalComplexMap (canonTruncIncl A k)).f n y = x := by
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨fun i j h => ⟨x i j h, ⟨?_, ?_⟩⟩, rfl⟩
    · intro hik
      have hd := hx2 (i + 1) j (by omega) (by omega)
      cases j with
      | zero => exact hd
      | succ j' =>
        have h0 : x (i + 1) j' (by omega) = 0 := hx1 (i + 1) j' (by omega) (by omega)
        change A.dh i (j' + 1) (x i (j' + 1) h) +
          negPow (i + 1) (A.dv (i + 1) j' (x (i + 1) j' (by omega))) = 0 at hd
        rw [h0, map_zero, negPow_zero_val, add_zero] at hd
        exact hd
    · intro hki
      exact hx1 i j h (by omega)
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j h hj
      exact (y i j h).property.2 (by omega)
    · intro i j h hj
      match i, j, h with
      | 0, 0, h => exact absurd h (by omega)
      | 0, j + 1, h =>
        have hk : k < (0 : ℤ) := by omega
        show A.dv 0 j (y 0 j (by omega)).val = 0
        rw [(y 0 j (by omega)).property.2 hk, map_zero]
      | i + 1, 0, h =>
        show A.dh i 0 (y i 0 (by omega)).val = 0
        by_cases hik : (i : ℤ) = k
        · exact (y i 0 (by omega)).property.1 hik
        · rw [(y i 0 (by omega)).property.2 (by omega), map_zero]
      | i + 1, j + 1, h =>
        show A.dh i (j + 1) (y i (j + 1) (by omega)).val +
          negPow (i + 1) (A.dv (i + 1) j (y (i + 1) j (by omega)).val) = 0
        have h1 : A.dh i (j + 1) (y i (j + 1) (by omega)).val = 0 := by
          by_cases hik : (i : ℤ) = k
          · exact (y i (j + 1) (by omega)).property.1 hik
          · rw [(y i (j + 1) (by omega)).property.2 (by omega), map_zero]
        have h2 : (y (i + 1) j (by omega)).val = 0 :=
          (y (i + 1) j (by omega)).property.2 (by omega)
        rw [h1, h2, map_zero, negPow_zero_val, add_zero]

/-! ### Part 2b: Abutment Filtration of the Second Spectral Sequence on Any Bicomplex -/

private lemma part2b (A : Bicomplex.{u}) (p : ℤ) (n : ℕ) (c : Cohomology (totalComplex A) n) :
    abutmentFiltration (totalComplex A) (secondFiltration A) p n c ↔
      ∃ c' : Cohomology (totalComplex (canonTruncBicomplex A ((n : ℤ) - p))) n,
        cohomologyMap (totalComplexMap (canonTruncIncl A ((n : ℤ) - p))) n c' = c := by
  have hdec : abutmentFiltration (totalComplex A) (secondFiltration A) p n c ↔
      abutmentFiltration (totalComplex A) (decFiltration (totalComplex A) (secondFiltration A))
        (-((n : ℤ) - p)) n c := by
    have h1 := part1a (totalComplex A) (secondFiltration A) (-((n : ℤ) - p)) n c
    have heq : -((n : ℤ) - p) + (n : ℤ) = p := by omega
    rw [heq] at h1
    exact h1.symm
  rw [hdec]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ := (part2a A ((n : ℤ) - p) n z.val).mp hz
    have hy_cocycle : IsCocycle (totalComplex (canonTruncBicomplex A ((n : ℤ) - p))) n y := by
      funext i j h
      apply Subtype.ext
      have hcomm := congrFun (congrFun (congrFun ((totalComplexMap (canonTruncIncl A ((n : ℤ) - p))).comm n y) i) j) h
      have hz0 : ((totalComplex A).d n z.val) i j h = 0 := congrFun (congrFun (congrFun z.property i) j) h
      rw [← hy] at hz0
      exact hcomm.trans hz0
    refine ⟨cohomologyMk _ n ⟨y, hy_cocycle⟩, ?_⟩
    exact congrArg (cohomologyMk (totalComplex A) n) (Subtype.ext hy)
  · rintro ⟨c', rfl⟩
    refine Quot.inductionOn c' (fun y => ?_)
    refine ⟨⟨(totalComplexMap (canonTruncIncl A ((n : ℤ) - p))).f n y.val, ?_⟩, ?_, rfl⟩
    · change (totalComplex A).d n ((totalComplexMap (canonTruncIncl A ((n : ℤ) - p))).f n y.val) = 0
      rw [← (totalComplexMap (canonTruncIncl A ((n : ℤ) - p))).comm, y.property, map_zero]
    · exact (part2a A ((n : ℤ) - p) n _).mpr ⟨y.val, rfl⟩

/-! ### Part 3a: First Spectral Sequence Abutment for `T(L)` via Naive Truncation -/

private lemma functor_zero_obj (T : AdditiveFunctor.{u}) {G : Type u} [AddCommGroup G]
    (hG : ∀ x : G, x = 0) (t : T.obj G) : t = 0 := by
  have hid : AddMonoidHom.id G = 0 := AddMonoidHom.ext hG
  calc t = T.map (AddMonoidHom.id G) t := (T.map_id t).symm
    _ = T.map (0 : G →+ G) t := congrArg (fun f => T.map f t) hid
    _ = 0 := T.map_zero t

private lemma part3a (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (p : ℤ) (n : ℕ)
    (c : Cohomology (totalComplex (mapBicomplex T CE.L)) n) :
    abutmentFiltration (totalComplex (mapBicomplex T CE.L))
      (firstFiltration (mapBicomplex T CE.L)) p n c ↔
      ∃ c' : Cohomology (totalComplex (mapBicomplex T (naiveTruncBicomplex CE.L p))) n,
        cohomologyMap (totalComplexMap (mapBicomplexMap T (naiveTruncIncl CE.L p))) n c' = c := by
  let toNaive : ∀ (i j : ℕ), CE.L.obj i j →+ (naiveTruncBicomplex CE.L p).obj i j := fun i j =>
    if h : (i : ℤ) < p then 0
    else
      { toFun := fun x => ⟨x, fun hi => absurd hi h⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let ψ : BicomplexMap (naiveTruncBicomplex (mapBicomplex T CE.L) p)
      (mapBicomplex T (naiveTruncBicomplex CE.L p)) :=
    { f := fun i j =>
        { toFun := fun x => T.map (toNaive i j) x.val
          map_zero' := map_zero (T.map (toNaive i j))
          map_add' := fun a b => map_add (T.map (toNaive i j)) a.val b.val }
      comm_h := fun i j x => by
        let xval : T.obj (CE.L.obj i j) := x.val
        by_cases h1 : (i : ℤ) < p
        · have hx0 : xval = 0 := x.property h1
          show T.map (toNaive (i + 1) j) (T.map (CE.L.dh i j) xval) =
            T.map ((naiveTruncBicomplex CE.L p).dh i j) (T.map (toNaive i j) xval)
          rw [hx0, map_zero, map_zero, map_zero, map_zero]
        · have h2 : ¬(((i + 1 : ℕ) : ℤ) < p) := by omega
          have hEq : (toNaive (i + 1) j).comp (CE.L.dh i j) =
              ((naiveTruncBicomplex CE.L p).dh i j).comp (toNaive i j) := by
            apply AddMonoidHom.ext; intro a
            dsimp only [toNaive, AddMonoidHom.comp_apply]
            rw [dif_neg h1, dif_neg h2]; rfl
          calc T.map (toNaive (i + 1) j) (T.map (CE.L.dh i j) xval)
              = T.map ((toNaive (i + 1) j).comp (CE.L.dh i j)) xval := (T.map_comp _ _ xval).symm
            _ = T.map (((naiveTruncBicomplex CE.L p).dh i j).comp (toNaive i j)) xval :=
                congrArg (fun f => T.map f xval) hEq
            _ = T.map ((naiveTruncBicomplex CE.L p).dh i j) (T.map (toNaive i j) xval) :=
                T.map_comp _ _ xval
      comm_v := fun i j x => by
        let xval : T.obj (CE.L.obj i j) := x.val
        by_cases h1 : (i : ℤ) < p
        · have hx0 : xval = 0 := x.property h1
          show T.map (toNaive i (j + 1)) (T.map (CE.L.dv i j) xval) =
            T.map ((naiveTruncBicomplex CE.L p).dv i j) (T.map (toNaive i j) xval)
          rw [hx0, map_zero, map_zero, map_zero, map_zero]
        · have hEq : (toNaive i (j + 1)).comp (CE.L.dv i j) =
              ((naiveTruncBicomplex CE.L p).dv i j).comp (toNaive i j) := by
            apply AddMonoidHom.ext; intro a
            dsimp only [toNaive, AddMonoidHom.comp_apply]
            rw [dif_neg h1, dif_neg h1]; rfl
          calc T.map (toNaive i (j + 1)) (T.map (CE.L.dv i j) xval)
              = T.map ((toNaive i (j + 1)).comp (CE.L.dv i j)) xval := (T.map_comp _ _ xval).symm
            _ = T.map (((naiveTruncBicomplex CE.L p).dv i j).comp (toNaive i j)) xval :=
                congrArg (fun f => T.map f xval) hEq
            _ = T.map ((naiveTruncBicomplex CE.L p).dv i j) (T.map (toNaive i j) xval) :=
                T.map_comp _ _ xval }
  have hcomp_incl : ∀ (i j : ℕ) (x : NaiveTruncObj (mapBicomplex T CE.L) p i j),
      (mapBicomplexMap T (naiveTruncIncl CE.L p)).f i j (ψ.f i j x) = x.val := by
    intro i j x
    let xval : T.obj (CE.L.obj i j) := x.val
    by_cases h : (i : ℤ) < p
    · have hx0 : xval = 0 := x.property h
      show T.map ((naiveTruncIncl CE.L p).f i j) (T.map (toNaive i j) xval) = xval
      rw [hx0, map_zero, map_zero]
    · have hid : ((naiveTruncIncl CE.L p).f i j).comp (toNaive i j) = AddMonoidHom.id (CE.L.obj i j) := by
        apply AddMonoidHom.ext; intro a
        dsimp only [toNaive, AddMonoidHom.comp_apply]
        rw [dif_neg h]; rfl
      calc T.map ((naiveTruncIncl CE.L p).f i j) (T.map (toNaive i j) xval)
          = T.map (((naiveTruncIncl CE.L p).f i j).comp (toNaive i j)) xval := (T.map_comp _ _ xval).symm
        _ = T.map (AddMonoidHom.id (CE.L.obj i j)) xval := congrArg (fun f => T.map f xval) hid
        _ = xval := T.map_id xval
  constructor
  · rintro ⟨z, hz, rfl⟩
    let y₀ : (totalComplex (naiveTruncBicomplex (mapBicomplex T CE.L) p)).obj n :=
      fun i j h => ⟨z.val i j h, hz i j h⟩
    have hy₀ : IsCocycle (totalComplex (naiveTruncBicomplex (mapBicomplex T CE.L) p)) n y₀ := by
      funext i j h
      apply Subtype.ext
      have hcomm := congrFun (congrFun (congrFun
        ((totalComplexMap (naiveTruncIncl (mapBicomplex T CE.L) p)).comm n y₀) i) j) h
      have hz0 := congrFun (congrFun (congrFun z.property i) j) h
      exact hcomm.trans hz0
    refine ⟨cohomologyMap (totalComplexMap ψ) n (cohomologyMk _ n ⟨y₀, hy₀⟩), ?_⟩
    apply congrArg (cohomologyMk (totalComplex (mapBicomplex T CE.L)) n)
    apply Subtype.ext
    funext i j h
    exact hcomp_incl i j (y₀ i j h)
  · rintro ⟨c', rfl⟩
    refine Quot.inductionOn c' (fun y => ?_)
    refine ⟨⟨(totalComplexMap (mapBicomplexMap T (naiveTruncIncl CE.L p))).f n y.val, ?_⟩, ?_, rfl⟩
    · change (totalComplex (mapBicomplex T CE.L)).d n _ = 0
      rw [← (totalComplexMap (mapBicomplexMap T (naiveTruncIncl CE.L p))).comm, y.property, map_zero]
    · intro i j h hi
      let yij : T.obj ((naiveTruncBicomplex CE.L p).obj i j) := y.val i j h
      change T.map ((naiveTruncIncl CE.L p).f i j) yij = 0
      have hzero : yij = 0 :=
        functor_zero_obj T (fun u : (naiveTruncBicomplex CE.L p).obj i j => Subtype.ext (u.property hi)) yij
      rw [hzero, map_zero]

/-! ### Part 3b: Second Spectral Sequence Abutment for `T(L)` via Canonical Truncation (Illusie's Formula) -/

private lemma part3b (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (p : ℤ) (n : ℕ)
    (c : Cohomology (totalComplex (mapBicomplex T CE.L)) n) :
    abutmentFiltration (totalComplex (mapBicomplex T CE.L))
      (secondFiltration (mapBicomplex T CE.L)) p n c ↔
      ∃ c' : Cohomology (totalComplex (mapBicomplex T (canonTruncBicomplex CE.L ((n : ℤ) - p)))) n,
        cohomologyMap (totalComplexMap (mapBicomplexMap T (canonTruncIncl CE.L ((n : ℤ) - p)))) n c' = c := by
  rw [part2b (mapBicomplex T CE.L) p n c]
  let k : ℤ := (n : ℤ) - p
  change (∃ c' : Cohomology (totalComplex (canonTruncBicomplex (mapBicomplex T CE.L) k)) n,
      cohomologyMap (totalComplexMap (canonTruncIncl (mapBicomplex T CE.L) k)) n c' = c) ↔
    ∃ c' : Cohomology (totalComplex (mapBicomplex T (canonTruncBicomplex CE.L k))) n,
      cohomologyMap (totalComplexMap (mapBicomplexMap T (canonTruncIncl CE.L k))) n c' = c
  let toCanonObj : ∀ (i j : ℕ), CE.L.obj i j →+ (canonTruncBicomplex CE.L k).obj i j := fun i j =>
    if h1 : (i : ℤ) < k then
      { toFun := fun x => ⟨x, ⟨fun heq => absurd heq (by omega), fun hlt => absurd hlt (by omega)⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    else if h2 : (i : ℤ) = k then
      { toFun := fun x => ⟨(CE.splitRetract i j x).val,
          ⟨fun _ => (CE.splitRetract i j x).property, fun hlt => absurd hlt (by omega)⟩⟩
        map_zero' := Subtype.ext (show (CE.splitRetract i j 0).val = 0 by rw [map_zero]; rfl)
        map_add' := fun a b => Subtype.ext (show (CE.splitRetract i j (a + b)).val =
          (CE.splitRetract i j a).val + (CE.splitRetract i j b).val by rw [map_add]; rfl) }
    else
      0
  have hto_incl_eq : ∀ (i j : ℕ) (x : CanonTruncObj (mapBicomplex T CE.L) k i j),
      T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) x.val) = x.val := by
    intro i j x
    let xval : T.obj (CE.L.obj i j) := x.val
    by_cases h1 : (i : ℤ) < k
    · have hid : ((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j) = AddMonoidHom.id (CE.L.obj i j) := by
        apply AddMonoidHom.ext; intro a
        dsimp only [toCanonObj, AddMonoidHom.comp_apply]
        rw [dif_pos h1]; rfl
      calc T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) xval)
          = T.map (((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j)) xval := (T.map_comp _ _ xval).symm
        _ = T.map (AddMonoidHom.id (CE.L.obj i j)) xval := congrArg (fun f => T.map f xval) hid
        _ = xval := T.map_id xval
    · by_cases h2 : (i : ℤ) = k
      · have hsplit : AddMonoidHom.id (CE.L.obj i j) =
            addHom (((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j))
              ((CE.splitSection i j).comp (CE.L.dh i j)) := by
          apply AddMonoidHom.ext; intro a
          change a = ((canonTruncIncl CE.L k).f i j) (toCanonObj i j a) + CE.splitSection i j (CE.L.dh i j a)
          dsimp only [toCanonObj]
          rw [dif_neg h1, dif_pos h2]
          exact (CE.split_decomp i j a).symm
        have hdh0 : T.map (CE.L.dh i j) xval = 0 := x.property.1 h2
        have hsec0 : T.map ((CE.splitSection i j).comp (CE.L.dh i j)) xval = 0 := by
          rw [T.map_comp, hdh0, map_zero]
        calc T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) xval)
            = T.map (((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j)) xval := (T.map_comp _ _ xval).symm
          _ = T.map (((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j)) xval +
              T.map ((CE.splitSection i j).comp (CE.L.dh i j)) xval := by rw [hsec0, add_zero]
          _ = T.map (addHom (((canonTruncIncl CE.L k).f i j).comp (toCanonObj i j))
                ((CE.splitSection i j).comp (CE.L.dh i j))) xval := (T.map_add _ _ xval).symm
          _ = T.map (AddMonoidHom.id (CE.L.obj i j)) xval := congrArg (fun f => T.map f xval) hsplit.symm
          _ = xval := T.map_id xval
      · have hzero : xval = 0 := x.property.2 (by omega)
        show T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) xval) = xval
        rw [hzero, map_zero, map_zero]
  have hincl_to_eq : ∀ (i j : ℕ),
      (toCanonObj i j).comp ((canonTruncIncl CE.L k).f i j) =
        AddMonoidHom.id ((canonTruncBicomplex CE.L k).obj i j) := by
    intro i j
    apply AddMonoidHom.ext; intro a
    change toCanonObj i j a.val = a
    apply Subtype.ext
    by_cases h1 : (i : ℤ) < k
    · dsimp only [toCanonObj]; rw [dif_pos h1]; rfl
    · by_cases h2 : (i : ℤ) = k
      · dsimp only [toCanonObj]; rw [dif_neg h1, dif_pos h2]
        change ((CE.splitRetract i j) a.val).val = a.val
        exact congrArg Subtype.val (CE.retract_incl i j ⟨a.val, a.property.1 h2⟩)
      · dsimp only [toCanonObj]; rw [dif_neg h1, dif_neg h2]
        exact (a.property.2 (by omega)).symm
  let ψ : BicomplexMap (canonTruncBicomplex (mapBicomplex T CE.L) k)
      (mapBicomplex T (canonTruncBicomplex CE.L k)) :=
    { f := fun i j =>
        { toFun := fun x => T.map (toCanonObj i j) x.val
          map_zero' := map_zero (T.map (toCanonObj i j))
          map_add' := fun a b => map_add (T.map (toCanonObj i j)) a.val b.val }
      comm_h := fun i j x => by
        have h1 : T.map ((canonTruncIncl CE.L k).f (i + 1) j)
            (T.map (toCanonObj (i + 1) j) (T.map (CE.L.dh i j) x.val)) =
          T.map ((canonTruncIncl CE.L k).f (i + 1) j)
            (T.map ((canonTruncBicomplex CE.L k).dh i j) (T.map (toCanonObj i j) x.val)) := by
          have hlhs := hto_incl_eq (i + 1) j (((canonTruncBicomplex (mapBicomplex T CE.L) k).dh i j) x)
          have hrhs : T.map ((canonTruncIncl CE.L k).f (i + 1) j)
              (T.map ((canonTruncBicomplex CE.L k).dh i j) (T.map (toCanonObj i j) x.val)) =
            T.map (CE.L.dh i j) x.val := by
            calc T.map ((canonTruncIncl CE.L k).f (i + 1) j)
                  (T.map ((canonTruncBicomplex CE.L k).dh i j) (T.map (toCanonObj i j) x.val))
                = T.map (((canonTruncIncl CE.L k).f (i + 1) j).comp ((canonTruncBicomplex CE.L k).dh i j))
                    (T.map (toCanonObj i j) x.val) := (T.map_comp _ _ _).symm
              _ = T.map ((CE.L.dh i j).comp ((canonTruncIncl CE.L k).f i j))
                    (T.map (toCanonObj i j) x.val) :=
                  congrArg (fun f => T.map f _) (AddMonoidHom.ext fun _ => rfl)
              _ = T.map (CE.L.dh i j) (T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) x.val)) :=
                  T.map_comp _ _ _
              _ = T.map (CE.L.dh i j) x.val := congrArg (T.map (CE.L.dh i j)) (hto_incl_eq i j x)
          exact hlhs.trans hrhs.symm
        have hinj : Function.Injective (T.map ((canonTruncIncl CE.L k).f (i + 1) j)) := by
          intro u v huv
          have hleft : ∀ w, T.map (toCanonObj (i + 1) j) (T.map ((canonTruncIncl CE.L k).f (i + 1) j) w) = w := by
            intro w
            calc T.map (toCanonObj (i + 1) j) (T.map ((canonTruncIncl CE.L k).f (i + 1) j) w)
                = T.map ((toCanonObj (i + 1) j).comp ((canonTruncIncl CE.L k).f (i + 1) j)) w :=
                  (T.map_comp _ _ w).symm
              _ = T.map (AddMonoidHom.id _) w := congrArg (fun f => T.map f w) (hincl_to_eq (i + 1) j)
              _ = w := T.map_id w
          calc u = T.map (toCanonObj (i + 1) j) (T.map ((canonTruncIncl CE.L k).f (i + 1) j) u) := (hleft u).symm
            _ = T.map (toCanonObj (i + 1) j) (T.map ((canonTruncIncl CE.L k).f (i + 1) j) v) :=
                congrArg (T.map (toCanonObj (i + 1) j)) huv
            _ = v := hleft v
        exact hinj h1
      comm_v := fun i j x => by
        have h1 : T.map ((canonTruncIncl CE.L k).f i (j + 1))
            (T.map (toCanonObj i (j + 1)) (T.map (CE.L.dv i j) x.val)) =
          T.map ((canonTruncIncl CE.L k).f i (j + 1))
            (T.map ((canonTruncBicomplex CE.L k).dv i j) (T.map (toCanonObj i j) x.val)) := by
          have hlhs := hto_incl_eq i (j + 1) (((canonTruncBicomplex (mapBicomplex T CE.L) k).dv i j) x)
          have hrhs : T.map ((canonTruncIncl CE.L k).f i (j + 1))
              (T.map ((canonTruncBicomplex CE.L k).dv i j) (T.map (toCanonObj i j) x.val)) =
            T.map (CE.L.dv i j) x.val := by
            calc T.map ((canonTruncIncl CE.L k).f i (j + 1))
                  (T.map ((canonTruncBicomplex CE.L k).dv i j) (T.map (toCanonObj i j) x.val))
                = T.map (((canonTruncIncl CE.L k).f i (j + 1)).comp ((canonTruncBicomplex CE.L k).dv i j))
                    (T.map (toCanonObj i j) x.val) := (T.map_comp _ _ _).symm
              _ = T.map ((CE.L.dv i j).comp ((canonTruncIncl CE.L k).f i j))
                    (T.map (toCanonObj i j) x.val) :=
                  congrArg (fun f => T.map f _) (AddMonoidHom.ext fun _ => rfl)
              _ = T.map (CE.L.dv i j) (T.map ((canonTruncIncl CE.L k).f i j) (T.map (toCanonObj i j) x.val)) :=
                  T.map_comp _ _ _
              _ = T.map (CE.L.dv i j) x.val := congrArg (T.map (CE.L.dv i j)) (hto_incl_eq i j x)
          exact hlhs.trans hrhs.symm
        have hinj : Function.Injective (T.map ((canonTruncIncl CE.L k).f i (j + 1))) := by
          intro u v huv
          have hleft : ∀ w, T.map (toCanonObj i (j + 1)) (T.map ((canonTruncIncl CE.L k).f i (j + 1)) w) = w := by
            intro w
            calc T.map (toCanonObj i (j + 1)) (T.map ((canonTruncIncl CE.L k).f i (j + 1)) w)
                = T.map ((toCanonObj i (j + 1)).comp ((canonTruncIncl CE.L k).f i (j + 1))) w :=
                  (T.map_comp _ _ w).symm
              _ = T.map (AddMonoidHom.id _) w := congrArg (fun f => T.map f w) (hincl_to_eq i (j + 1))
              _ = w := T.map_id w
          calc u = T.map (toCanonObj i (j + 1)) (T.map ((canonTruncIncl CE.L k).f i (j + 1)) u) := (hleft u).symm
            _ = T.map (toCanonObj i (j + 1)) (T.map ((canonTruncIncl CE.L k).f i (j + 1)) v) :=
                congrArg (T.map (toCanonObj i (j + 1))) huv
            _ = v := hleft v
        exact hinj h1 }
  let φ : BicomplexMap (mapBicomplex T (canonTruncBicomplex CE.L k))
      (canonTruncBicomplex (mapBicomplex T CE.L) k) :=
    { f := fun i j =>
        { toFun := fun t => ⟨T.map ((canonTruncIncl CE.L k).f i j) t,
            ⟨fun hik => by
              have h0 : (CE.L.dh i j).comp ((canonTruncIncl CE.L k).f i j) = 0 :=
                AddMonoidHom.ext fun a => a.property.1 hik
              calc T.map (CE.L.dh i j) (T.map ((canonTruncIncl CE.L k).f i j) t)
                  = T.map ((CE.L.dh i j).comp ((canonTruncIncl CE.L k).f i j)) t := (T.map_comp _ _ t).symm
                _ = T.map (0 : CanonTruncObj CE.L k i j →+ CE.L.obj (i + 1) j) t :=
                    congrArg (fun f => T.map f t) h0
                _ = 0 := T.map_zero t,
             fun hki => by
              have h0 : (canonTruncIncl CE.L k).f i j = 0 :=
                AddMonoidHom.ext fun a => a.property.2 hki
              calc T.map ((canonTruncIncl CE.L k).f i j) t
                  = T.map (0 : CanonTruncObj CE.L k i j →+ CE.L.obj i j) t :=
                    congrArg (fun f => T.map f t) h0
                _ = 0 := T.map_zero t⟩⟩
          map_zero' := Subtype.ext (map_zero (T.map ((canonTruncIncl CE.L k).f i j)))
          map_add' := fun a b => Subtype.ext (map_add (T.map ((canonTruncIncl CE.L k).f i j)) a b) }
      comm_h := fun i j t => Subtype.ext ((mapBicomplexMap T (canonTruncIncl CE.L k)).comm_h i j t)
      comm_v := fun i j t => Subtype.ext ((mapBicomplexMap T (canonTruncIncl CE.L k)).comm_v i j t) }
  constructor
  · rintro ⟨c', rfl⟩
    refine ⟨cohomologyMap (totalComplexMap ψ) n c', ?_⟩
    refine Quot.inductionOn c' (fun y => ?_)
    apply congrArg (cohomologyMk (totalComplex (mapBicomplex T CE.L)) n)
    apply Subtype.ext
    funext i j h
    exact hto_incl_eq i j (y.val i j h)
  · rintro ⟨c', rfl⟩
    refine ⟨cohomologyMap (totalComplexMap φ) n c', ?_⟩
    refine Quot.inductionOn c' (fun _ => rfl)

/-! ### Part 4a: Explicit `E_2`-Page Identification on Any Bicomplex -/

private lemma part4a (A : Bicomplex.{u}) (p q : ℕ) :
    Function.Bijective (secondSpectralE2Map A p q) := by
  constructor
  · apply addMonoidHom_injective_of_ker
    intro c hc
    refine Quot.inductionOn c (fun x => ?_) hc
    intro hx
    have hx := (cohomologyMk_eq_zero_iff (horizCohomComplex A q) p _).mp hx
    cases p with
    | zero =>
      have hx := (cohomologyMk_eq_zero_iff (horizRow A 0) q _).mp hx
      cases q with
      | zero =>
        apply spectralMk_eq_zero_of_boundary
        intro i j h hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        exact hx
      | succ q' =>
        rcases hx with ⟨u, hu⟩
        apply spectralMk_eq_zero_of_boundary
        let w : TotObj A q' := fun i j _ =>
          if hi : i = q' then
            if hj : j = 0 then hi ▸ hj ▸ u else 0
          else 0
        let xval : TotObj A (q' + 1) := x.val
        refine ⟨xval - totDiff A q' w, w, ?_, ?_, (sub_add_cancel xval _).symm⟩
        · intro i j h hj
          have hj0 : j = 0 := by omega
          have hi : i = q' + 1 := by omega
          subst hj0; subst hi
          show x.val (q' + 1) 0 h - A.dh q' 0 (w q' 0 (by omega)) = 0
          have hw0 : w q' 0 (by omega) = u := by
            simp only [w, ↓reduceDIte]; rfl
          have hu' : A.dh q' 0 u = x.val (q' + 1) 0 h := hu
          rw [hw0, hu', sub_self]
        · intro i j h hj
          omega
    | succ p' =>
      rcases hx with ⟨c₀, hc₀⟩
      refine Quot.inductionOn c₀ (fun v => ?_) hc₀
      intro hv
      have hv_eq : cohomologyMk (horizRow A (p' + 1)) q
          ⟨A.dv q p' v.val,
            (A.dh_dv q p' v.val).trans (by have hv0 : A.dh q p' v.val = 0 := v.property; rw [hv0, map_zero]; rfl)⟩ =
        cohomologyMk (horizRow A (p' + 1)) q
          ⟨x.val q (p' + 1) rfl, by
            have hd := x.property.2 (q + 1) (p' + 1) (by omega) (by omega)
            have h0 : x.val (q + 1) p' (by omega) = 0 :=
              x.property.1 (q + 1) p' (by omega) (by omega)
            change A.dh q (p' + 1) _ + negPow (q + 1) (A.dv (q + 1) p' (x.val (q + 1) p' _)) = 0 at hd
            rw [h0, map_zero, negPow_zero_val, add_zero] at hd
            exact hd⟩ := hv
      replace hv_eq := (cohomologyMk_eq_iff (horizRow A (p' + 1)) q _ _).mp hv_eq
      cases q with
      | zero =>
        let vval : A.obj 0 p' := v.val
        have hv0 : A.dh 0 p' vval = 0 := v.property
        have hdv : A.dv 0 p' vval = x.val 0 (p' + 1) rfl := eq_of_sub_eq_zero hv_eq
        apply spectralMk_eq_zero_of_boundary
        let w : TotObj A (0 + p') := fun i j _ =>
          if hi : i = 0 then
            if hj : j = p' then hi ▸ hj ▸ vval else 0
          else 0
        let xval : TotObj A (0 + p' + 1) := x.val
        refine ⟨xval - totDiff A (0 + p') w, w, ?_, ?_, (sub_add_cancel xval _).symm⟩
        · intro i j h hj
          have h' : i + j = p' + 1 := by simpa [Nat.zero_add] using h
          by_cases hjp : j < p' + 1
          · have hx0 : x.val i j h = 0 := x.property.1 i j h (by omega)
            have hdw0 : totDiff A (0 + p') w i j h = 0 := by
              match i, j, h with
              | 0, 0, h => exact absurd h' (by omega)
              | 0, j + 1, h => omega
              | i + 1, 0, h =>
                show A.dh i 0 (w i 0 (by omega)) = 0
                by_cases hi0 : i = 0
                · subst hi0
                  by_cases hp0 : p' = 0
                  · subst hp0
                    have hw : w 0 0 (by omega) = vval := by dsimp only [w]; rw [dif_pos rfl, dif_pos rfl]
                    rw [hw]; exact hv0
                  · have hw : w 0 0 (by omega) = 0 := by
                      have hne : (0 : ℕ) ≠ p' := Ne.symm hp0
                      simp only [w, hne, ↓reduceDIte]
                    rw [hw, map_zero]
                · have hw : w i 0 (by omega) = 0 := by simp only [w, hi0, ↓reduceDIte]
                  rw [hw, map_zero]
              | i + 1, j + 1, h =>
                show A.dh i (j + 1) (w i (j + 1) (by omega)) +
                  negPow (i + 1) (A.dv (i + 1) j (w (i + 1) j (by omega))) = 0
                have h2 : w (i + 1) j (by omega) = 0 := by
                  have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
                  simp only [w, hne, ↓reduceDIte]
                have h1 : A.dh i (j + 1) (w i (j + 1) (by omega)) = 0 := by
                  by_cases hi0 : i = 0
                  · subst hi0
                    by_cases hjp' : j + 1 = p'
                    · subst hjp'
                      have hw : w 0 (j + 1) (by omega) = vval := by dsimp only [w]; rw [dif_pos rfl, dif_pos rfl]
                      rw [hw]; exact hv0
                    · have hw : w 0 (j + 1) (by omega) = 0 := by simp only [w, hjp', ↓reduceDIte]
                      rw [hw, map_zero]
                  · have hw : w i (j + 1) (by omega) = 0 := by simp only [w, hi0, ↓reduceDIte]
                    rw [hw, map_zero]
                rw [h1, h2, map_zero, negPow_zero_val, add_zero]
            show x.val i j h - totDiff A (0 + p') w i j h = 0
            rw [hx0, hdw0, sub_self]
          · have hjeq : j = p' + 1 := by omega
            have hi0 : i = 0 := by omega
            subst hjeq; subst hi0
            show x.val 0 (p' + 1) h - A.dv 0 p' (w 0 p' (by omega)) = 0
            have hw : w 0 p' (by omega) = vval := by dsimp only [w]; rw [dif_pos rfl, dif_pos rfl]
            rw [hw, hdv, sub_self]
        · intro i j h hj
          have hne : j ≠ p' := by omega
          by_cases hi : i = 0 <;> simp only [w, hi, hne, ↓reduceDIte]
      | succ q' =>
        rcases hv_eq with ⟨u, hu⟩
        let vval : A.obj (q' + 1) p' := v.val
        let uval : A.obj q' (p' + 1) := u
        have hv0 : A.dh (q' + 1) p' vval = 0 := v.property
        apply spectralMk_eq_zero_of_boundary
        let w : TotObj A ((q' + 1) + p') := fun i j _ =>
          if hi1 : i = q' + 1 then
            if hj1 : j = p' then hi1 ▸ hj1 ▸ negPow (q' + 1) vval else 0
          else if hi2 : i = q' then
            if hj2 : j = p' + 1 then hi2 ▸ hj2 ▸ (-uval) else 0
          else 0
        have hw_eval1 : ∀ (h : (q' + 1) + p' = (q' + 1) + p'),
            w (q' + 1) p' h = negPow (q' + 1) vval := fun _ => by
          dsimp only [w]; rw [dif_pos rfl, dif_pos rfl]
        have hw_eval2 : ∀ (h : q' + (p' + 1) = (q' + 1) + p'),
            w q' (p' + 1) h = -uval := fun _ => by
          have hne : q' ≠ q' + 1 := by omega
          dsimp only [w]; rw [dif_neg hne, dif_pos rfl, dif_pos rfl]
        have hw_other : ∀ (i j : ℕ) (h : i + j = (q' + 1) + p'),
            (i ≠ q' + 1 ∨ j ≠ p') → (i ≠ q' ∨ j ≠ p' + 1) → w i j h = 0 := by
          intro i j h h1 h2
          by_cases hi1 : i = q' + 1
          · have hj1 : j ≠ p' := h1.resolve_left (not_not.mpr hi1)
            simp only [w, hi1, hj1, ↓reduceDIte]
          · by_cases hi2 : i = q'
            · have hj2 : j ≠ p' + 1 := h2.resolve_left (not_not.mpr hi2)
              dsimp only [w]; rw [dif_neg hi1, dif_pos hi2, dif_neg hj2]
            · simp only [w, hi1, hi2, ↓reduceDIte]
        let xval : TotObj A ((q' + 1) + p' + 1) := x.val
        refine ⟨xval - totDiff A ((q' + 1) + p') w, w, ?_, ?_, (sub_add_cancel xval _).symm⟩
        · intro i j h hj
          have h' : i + j = (q' + 1) + p' + 1 := by simpa only [Nat.add_eq] using h
          by_cases hjeq : j = p' + 1
          · have hieq : i = q' + 1 := by omega
            subst hjeq; subst hieq
            show x.val (q' + 1) (p' + 1) h -
              (A.dh q' (p' + 1) (w q' (p' + 1) (by omega)) +
                negPow (q' + 1) (A.dv (q' + 1) p' (w (q' + 1) p' (by omega)))) = 0
            have hu' : A.dh q' (p' + 1) uval = A.dv (q' + 1) p' vval - x.val (q' + 1) (p' + 1) h := hu
            rw [hw_eval2 (by omega), hw_eval1 rfl, map_neg, negPow_map, negPow_negPow, hu', neg_sub]
            rw [sub_add_cancel, sub_self]
          · have hjlt : j < p' + 1 := by omega
            have hx0 : x.val i j h = 0 := x.property.1 i j h (by omega)
            have hdw0 : totDiff A ((q' + 1) + p') w i j h = 0 := by
              match i, j, h with
              | 0, 0, h => exact absurd h' (by omega)
              | 0, j + 1, h => omega
              | i + 1, 0, h =>
                show A.dh i 0 (w i 0 (by omega)) = 0
                by_cases h1 : i = q' + 1 ∧ p' = 0
                · rcases h1 with ⟨rfl, rfl⟩
                  rw [hw_eval1 rfl, negPow_map, hv0, negPow_zero_val]
                · rw [hw_other i 0 (by omega) (by omega) (by omega), map_zero]
              | i + 1, j + 1, h =>
                show A.dh i (j + 1) (w i (j + 1) (by omega)) +
                  negPow (i + 1) (A.dv (i + 1) j (w (i + 1) j (by omega))) = 0
                have h2 : w (i + 1) j (by omega) = 0 :=
                  hw_other (i + 1) j (by omega) (by omega) (by omega)
                have h1 : A.dh i (j + 1) (w i (j + 1) (by omega)) = 0 := by
                  by_cases hcase : i = q' + 1 ∧ j + 1 = p'
                  · rcases hcase with ⟨rfl, rfl⟩
                    rw [hw_eval1 rfl, negPow_map, hv0, negPow_zero_val]
                  · rw [hw_other i (j + 1) (by omega) (by omega) (by omega), map_zero]
                rw [h1, h2, map_zero, negPow_zero_val, add_zero]
            show x.val i j h - totDiff A ((q' + 1) + p') w i j h = 0
            rw [hx0, hdw0, sub_self]
        · intro i j h hj
          exact hw_other i j h (by omega) (by omega)
  · intro c
    refine Quot.inductionOn c (fun cz => ?_)
    rcases cz with ⟨c₀, hc₀⟩
    refine Quot.inductionOn c₀ (fun z => ?_) hc₀
    intro hz
    have hz := (cohomologyMk_eq_zero_iff (horizRow A (p + 1)) q ⟨A.dv q p z.val,
      (A.dh_dv q p z.val).trans (by have hz0 : A.dh q p z.val = 0 := z.property; rw [hz0, map_zero]; rfl)⟩).mp hz
    cases q with
    | zero =>
      have hdv0 : A.dv 0 p z.val = 0 := hz
      let x : TotObj A (0 + p) := fun i j _ =>
        if hi : i = 0 then
          if hj : j = p then hi ▸ hj ▸ z.val else 0
        else 0
      have hx_mem1 : (secondFiltration A).mem (p : ℤ) (0 + p) x := by
        intro i j _ hj
        have hne : j ≠ p := by omega
        by_cases hi : i = 0 <;> simp only [x, hi, hne, ↓reduceDIte]
      have hx_mem2 : (secondFiltration A).mem ((p : ℤ) + (2 : ℕ)) (0 + p + 1) (totDiff A (0 + p) x) := by
        intro i j h hj
        match i, j, h with
        | 0, 0, h => exact absurd h (by omega)
        | 0, j + 1, h =>
          show A.dv 0 j (x 0 j (by omega)) = 0
          have hjp : j = p := by omega
          subst j
          have hx0 : x 0 p (by omega) = z.val := by simp only [x, ↓reduceDIte]; rfl
          rw [hx0, hdv0]
        | i + 1, 0, h =>
          show A.dh i 0 (x i 0 (by omega)) = 0
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hp0 : p = 0
            · subst hp0
              have hx0 : x 0 0 (by omega) = z.val := by simp only [x, ↓reduceDIte]; rfl
              rw [hx0]; exact z.property
            · have hx0 : x 0 0 (by omega) = 0 := by
                have hne : (0 : ℕ) ≠ p := Ne.symm hp0
                simp only [x, hne, ↓reduceDIte]
              rw [hx0, map_zero]
          · have hx0 : x i 0 (by omega) = 0 := by simp only [x, hi0, ↓reduceDIte]
            rw [hx0, map_zero]
        | i + 1, j + 1, h =>
          show A.dh i (j + 1) (x i (j + 1) (by omega)) +
            negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j (by omega))) = 0
          have h2 : x (i + 1) j (by omega) = 0 := by
            have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
            simp only [x, hne, ↓reduceDIte]
          have h1 : A.dh i (j + 1) (x i (j + 1) (by omega)) = 0 := by
            by_cases hi0 : i = 0
            · subst hi0
              by_cases hjp : j + 1 = p
              · subst hjp
                have hx0 : x 0 (j + 1) (by omega) = z.val := by simp only [x, ↓reduceDIte]; rfl
                rw [hx0]; exact z.property
              · have hx0 : x 0 (j + 1) (by omega) = 0 := by simp only [x, hjp, ↓reduceDIte]
                rw [hx0, map_zero]
            · have hx0 : x i (j + 1) (by omega) = 0 := by simp only [x, hi0, ↓reduceDIte]
              rw [hx0, map_zero]
          rw [h1, h2, map_zero, negPow_zero_val, add_zero]
      refine ⟨spectralMk (totalComplex A) (secondFiltration A) 2 (p : ℤ) (0 + p)
        ⟨x, ⟨hx_mem1, hx_mem2⟩⟩, ?_⟩
      apply congrArg (cohomologyMk (horizCohomComplex A 0) p)
      apply Subtype.ext
      apply congrArg (cohomologyMk (horizRow A p) 0)
      apply Subtype.ext
      simp only [x, ↓reduceDIte]
    | succ q' =>
      rcases hz with ⟨b, hb⟩
      let x : TotObj A ((q' + 1) + p) := fun i j _ =>
        if hi1 : i = q' + 1 then
          if hj1 : j = p then hi1 ▸ hj1 ▸ z.val else 0
        else if hi2 : i = q' then
          if hj2 : j = p + 1 then hi2 ▸ hj2 ▸ negPow (q' + 2) b else 0
        else 0
      have hx_eval1 : ∀ (h : (q' + 1) + p = (q' + 1) + p), x (q' + 1) p h = z.val :=
        fun _ => by simp only [x, ↓reduceDIte]; rfl
      have hx_eval2 : ∀ (h : q' + (p + 1) = (q' + 1) + p), x q' (p + 1) h = negPow (q' + 2) b :=
        fun _ => by
          have hne : q' ≠ q' + 1 := by omega
          simp only [x, hne, ↓reduceDIte]; rfl
      have hx_other : ∀ (i j : ℕ) (h : i + j = (q' + 1) + p),
          (i ≠ q' + 1 ∨ j ≠ p) → (i ≠ q' ∨ j ≠ p + 1) → x i j h = 0 := by
        intro i j h h1 h2
        by_cases hi1 : i = q' + 1
        · have hj1 : j ≠ p := h1.resolve_left (not_not.mpr hi1)
          dsimp only [x]; rw [dif_pos hi1, dif_neg hj1]
        · by_cases hi2 : i = q'
          · have hj2 : j ≠ p + 1 := h2.resolve_left (not_not.mpr hi2)
            dsimp only [x]; rw [dif_neg hi1, dif_pos hi2, dif_neg hj2]
          · dsimp only [x]; rw [dif_neg hi1, dif_neg hi2]
      have hx_mem1 : (secondFiltration A).mem (p : ℤ) ((q' + 1) + p) x := by
        intro i j h hj
        exact hx_other i j h (by omega) (by omega)
      have hx_mem2 : (secondFiltration A).mem ((p : ℤ) + (2 : ℕ)) ((q' + 1) + p + 1)
          (totDiff A ((q' + 1) + p) x) := by
        intro i j h hj
        match i, j, h with
        | 0, 0, h => exact absurd h (by omega)
        | 0, j + 1, h => omega
        | i + 1, 0, h =>
          show A.dh i 0 (x i 0 (by omega)) = 0
          by_cases h1 : i = q' + 1 ∧ p = 0
          · rcases h1 with ⟨rfl, rfl⟩
            rw [hx_eval1 rfl]; exact z.property
          · rw [hx_other i 0 (by omega) (by omega) (by omega), map_zero]
        | i + 1, j + 1, h =>
          show A.dh i (j + 1) (x i (j + 1) (by omega)) +
            negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j (by omega))) = 0
          by_cases hjp : j = p
          · subst j
            have hiq : i = q' := by omega
            subst i
            rw [hx_eval2 (by omega), hx_eval1 rfl]
            let bval : A.obj q' (p + 1) := b
            change A.dh q' (p + 1) (negPow (q' + 2) bval) + negPow (q' + 1) (A.dv (q' + 1) p z.val) = 0
            have hb' : A.dh q' (p + 1) bval = A.dv (q' + 1) p z.val := hb
            rw [negPow_map, hb', add_comm]
            exact negPow_succ_add (q' + 1) (A.dv (q' + 1) p z.val)
          · have h2 : x (i + 1) j (by omega) = 0 :=
              hx_other (i + 1) j (by omega) (by omega) (by omega)
            have h1 : A.dh i (j + 1) (x i (j + 1) (by omega)) = 0 := by
              by_cases hcase : i = q' + 1 ∧ j + 1 = p
              · rcases hcase with ⟨rfl, rfl⟩
                rw [hx_eval1 rfl]; exact z.property
              · rw [hx_other i (j + 1) (by omega) (by omega) (by omega), map_zero]
            rw [h1, h2, map_zero, negPow_zero_val, add_zero]
      refine ⟨spectralMk (totalComplex A) (secondFiltration A) 2 (p : ℤ) ((q' + 1) + p)
        ⟨x, ⟨hx_mem1, hx_mem2⟩⟩, ?_⟩
      apply congrArg (cohomologyMk (horizCohomComplex A (q' + 1)) p)
      apply Subtype.ext
      apply congrArg (cohomologyMk (horizRow A p) (q' + 1))
      apply Subtype.ext
      exact hx_eval1 rfl

/-! ### Part 4b: Cartan-Eilenberg Horizontal Cohomology Comparison Isomorphism -/

private lemma part4b (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (p q : ℕ) :
    Function.Bijective (cohomologyMap (ceHorizCohomMap CE T q) p) := by
  let proj : ∀ j : ℕ, CE.L.obj q j →+ Cohomology (horizRow CE.L j) q := fun j =>
    { toFun := fun x => cohomologyMk (horizRow CE.L j) q (CE.splitRetract q j x)
      map_zero' := congrArg (cohomologyMk (horizRow CE.L j) q) (map_zero (CE.splitRetract q j))
      map_add' := fun a b => congrArg (cohomologyMk (horizRow CE.L j) q) (map_add (CE.splitRetract q j) a b) }
  let invRow : ∀ j : ℕ, Cohomology (horizRow (mapBicomplex T CE.L) j) q →+
      T.obj (Cohomology (horizRow CE.L j) q) := fun j =>
    { toFun :=
        Quot.lift
          (fun u => T.map (proj j) u.val)
          (fun u v huv => by
            apply eq_of_sub_eq_zero
            let uval : T.obj (CE.L.obj q j) := u.val
            let vval : T.obj (CE.L.obj q j) := v.val
            change T.map (proj j) uval - T.map (proj j) vval = 0
            rw [← map_sub]
            cases q with
            | zero =>
              have h0 : uval - vval = 0 := huv
              rw [h0, map_zero]
            | succ q' =>
              rcases huv with ⟨w, hw⟩
              have hw' : T.map (CE.L.dh q' j) w = uval - vval := hw
              rw [← hw']
              have h0 : (proj j).comp (CE.L.dh q' j) = 0 := by
                apply AddMonoidHom.ext; intro a
                show cohomologyMk (horizRow CE.L j) (q' + 1) (CE.splitRetract (q' + 1) j (CE.L.dh q' j a)) = 0
                have hret := CE.retract_incl (q' + 1) j ⟨CE.L.dh q' j a, CE.L.dh_dh q' j a⟩
                rw [hret]
                exact (cohomologyMk_eq_zero_iff (horizRow CE.L j) (q' + 1) _).mpr ⟨a, rfl⟩
              calc T.map (proj j) (T.map (CE.L.dh q' j) w)
                  = T.map ((proj j).comp (CE.L.dh q' j)) w := (T.map_comp _ _ w).symm
                _ = T.map (0 : CE.L.obj q' j →+ Cohomology (horizRow CE.L j) (q' + 1)) w :=
                    congrArg (fun f => T.map f w) h0
                _ = 0 := T.map_zero w)
      map_zero' := map_zero (T.map (proj j))
      map_add' := fun a b => by
        refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
        exact map_add (T.map (proj j)) u.val v.val }
  have hleft : ∀ (j : ℕ) (t : T.obj (Cohomology (horizRow CE.L j) q)),
      invRow j ((ceHorizCohomMap CE T q).f j t) = t := by
    intro j t
    have hid : (proj j).comp (CE.cohomSection q j) = AddMonoidHom.id (Cohomology (horizRow CE.L j) q) := by
      apply AddMonoidHom.ext; intro c
      show cohomologyMk (horizRow CE.L j) q (CE.splitRetract q j (CE.cohomSection q j c)) = c
      have hret := CE.retract_incl q j ⟨CE.cohomSection q j c, CE.cohomSection_dh q j c⟩
      rw [hret]
      exact CE.cohomSection_right_inv q j c
    calc T.map (proj j) (T.map (CE.cohomSection q j) t)
        = T.map ((proj j).comp (CE.cohomSection q j)) t := (T.map_comp _ _ t).symm
      _ = T.map (AddMonoidHom.id _) t := congrArg (fun f => T.map f t) hid
      _ = t := T.map_id t
  have hright : ∀ (j : ℕ) (c : Cohomology (horizRow (mapBicomplex T CE.L) j) q),
      (ceHorizCohomMap CE T q).f j (invRow j c) = c := by
    intro j c
    refine Quot.inductionOn c (fun u => ?_)
    change cohomologyMk (horizRow (mapBicomplex T CE.L) j) q
      ⟨T.map (CE.cohomSection q j) (T.map (proj j) u.val), _⟩ =
      cohomologyMk (horizRow (mapBicomplex T CE.L) j) q u
    apply Quot.sound
    cases q with
    | zero =>
      let uval : T.obj (CE.L.obj 0 j) := u.val
      change T.map (CE.cohomSection 0 j) (T.map (proj j) uval) - uval = 0
      have hsplit : AddMonoidHom.id (CE.L.obj 0 j) =
          addHom ((CE.cohomSection 0 j).comp (proj j))
            ((CE.splitSection 0 j).comp (CE.L.dh 0 j)) := by
        apply AddMonoidHom.ext; intro a
        have h1 : CE.cohomSection 0 j (proj j a) = (CE.splitRetract 0 j a).val := by
          have hmk : cohomologyMk (horizRow CE.L j) 0 ⟨CE.cohomSection 0 j (proj j a), CE.cohomSection_dh 0 j _⟩ =
              cohomologyMk (horizRow CE.L j) 0 (CE.splitRetract 0 j a) :=
            CE.cohomSection_right_inv 0 j (proj j a)
          have hmk' := (cohomologyMk_eq_iff (horizRow CE.L j) 0 _ _).mp hmk
          exact eq_of_sub_eq_zero hmk'
        show a = CE.cohomSection 0 j (proj j a) + CE.splitSection 0 j (CE.L.dh 0 j a)
        rw [h1]
        exact (CE.split_decomp 0 j a).symm
      have hu0 : T.map (CE.L.dh 0 j) uval = 0 := u.property
      have heq : uval = T.map (CE.cohomSection 0 j) (T.map (proj j) uval) := by
        calc uval = T.map (AddMonoidHom.id (CE.L.obj 0 j)) uval := (T.map_id uval).symm
          _ = T.map (addHom ((CE.cohomSection 0 j).comp (proj j))
                ((CE.splitSection 0 j).comp (CE.L.dh 0 j))) uval :=
              congrArg (fun f => T.map f uval) hsplit
          _ = T.map ((CE.cohomSection 0 j).comp (proj j)) uval +
              T.map ((CE.splitSection 0 j).comp (CE.L.dh 0 j)) uval := T.map_add _ _ uval
          _ = T.map (CE.cohomSection 0 j) (T.map (proj j) uval) +
              T.map (CE.splitSection 0 j) (T.map (CE.L.dh 0 j) uval) :=
              congrArg₂ (· + ·) (T.map_comp _ _ uval) (T.map_comp _ _ uval)
          _ = T.map (CE.cohomSection 0 j) (T.map (proj j) uval) := by
              rw [hu0, map_zero, add_zero]
      rw [← heq, sub_self]
    | succ q' =>
      let uval : T.obj (CE.L.obj (q' + 1) j) := u.val
      refine ⟨-T.map ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j)) uval, ?_⟩
      change T.map (CE.L.dh q' j) (-T.map ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j)) uval) =
        T.map (CE.cohomSection (q' + 1) j) (T.map (proj j) uval) - uval
      have hsplit : AddMonoidHom.id (CE.L.obj (q' + 1) j) =
          addHom
            (addHom ((CE.cohomSection (q' + 1) j).comp (proj j))
              ((CE.L.dh q' j).comp ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j))))
            ((CE.splitSection (q' + 1) j).comp (CE.L.dh (q' + 1) j)) := by
        apply AddMonoidHom.ext; intro a
        show a = (CE.cohomSection (q' + 1) j (cohomologyMk (horizRow CE.L j) (q' + 1) (CE.splitRetract (q' + 1) j a)) +
            CE.L.dh q' j (CE.cohom_split_coboundary q' j (CE.splitRetract (q' + 1) j a))) +
          CE.splitSection (q' + 1) j (CE.L.dh (q' + 1) j a)
        rw [← CE.cohom_split_eq q' j (CE.splitRetract (q' + 1) j a)]
        exact (CE.split_decomp (q' + 1) j a).symm
      have hu0 : T.map (CE.L.dh (q' + 1) j) uval = 0 := u.property
      have heq : uval = T.map (CE.cohomSection (q' + 1) j) (T.map (proj j) uval) +
          T.map (CE.L.dh q' j) (T.map ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j)) uval) := by
        calc uval = T.map (AddMonoidHom.id (CE.L.obj (q' + 1) j)) uval := (T.map_id uval).symm
          _ = T.map (addHom
                (addHom ((CE.cohomSection (q' + 1) j).comp (proj j))
                  ((CE.L.dh q' j).comp ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j))))
                ((CE.splitSection (q' + 1) j).comp (CE.L.dh (q' + 1) j))) uval :=
              congrArg (fun f => T.map f uval) hsplit
          _ = T.map (addHom ((CE.cohomSection (q' + 1) j).comp (proj j))
                ((CE.L.dh q' j).comp ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j)))) uval +
              T.map ((CE.splitSection (q' + 1) j).comp (CE.L.dh (q' + 1) j)) uval := T.map_add _ _ uval
          _ = (T.map ((CE.cohomSection (q' + 1) j).comp (proj j)) uval +
                T.map ((CE.L.dh q' j).comp ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j))) uval) +
              T.map (CE.splitSection (q' + 1) j) (T.map (CE.L.dh (q' + 1) j) uval) :=
              congrArg₂ (· + ·) (T.map_add _ _ uval) (T.map_comp _ _ uval)
          _ = T.map (CE.cohomSection (q' + 1) j) (T.map (proj j) uval) +
              T.map (CE.L.dh q' j) (T.map ((CE.cohom_split_coboundary q' j).comp (CE.splitRetract (q' + 1) j)) uval) := by
              rw [hu0, map_zero, add_zero]
              exact congrArg₂ (· + ·) (T.map_comp _ _ uval) (T.map_comp _ _ uval)
      have hneg_sub : ∀ {G : Type u} [AddCommGroup G] (a b c : G), c = a + b → -b = a - c := by
        intro G _ a b c h
        rw [h, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
      exact (map_neg _ _).trans (hneg_sub _ _ _ heq)
  let invMap : CochainMap (horizCohomComplex (mapBicomplex T CE.L) q)
      (mapCochainComplex T (horizCohomComplex CE.L q)) :=
    { f := invRow
      comm := fun j c => by
        have h1 := (ceHorizCohomMap CE T q).comm j (invRow j c)
        rw [hright j c] at h1
        exact (congrArg (invRow (j + 1)) h1.symm).trans (hleft (j + 1) _) }
  constructor
  · intro a b hab
    have hinv : ∀ u, cohomologyMap invMap p (cohomologyMap (ceHorizCohomMap CE T q) p u) = u := by
      intro u
      refine Quot.inductionOn u (fun z => ?_)
      exact congrArg (cohomologyMk _ p) (Subtype.ext (hleft p z.val))
    calc a = cohomologyMap invMap p (cohomologyMap (ceHorizCohomMap CE T q) p a) := (hinv a).symm
      _ = cohomologyMap invMap p (cohomologyMap (ceHorizCohomMap CE T q) p b) :=
          congrArg (cohomologyMap invMap p) hab
      _ = b := hinv b
  · intro b
    refine ⟨cohomologyMap invMap p b, ?_⟩
    refine Quot.inductionOn b (fun z => ?_)
    exact congrArg (cohomologyMk _ p) (Subtype.ext (hright p z.val))

end OMA.P_mo_178901

theorem OMA.solution : type_of% @OMA.S_mo_178901.main :=
  ⟨OMA.P_mo_178901.part1a,
   OMA.P_mo_178901.part1b,
   OMA.P_mo_178901.part2a,
   OMA.P_mo_178901.part2b,
   OMA.P_mo_178901.part3a,
   OMA.P_mo_178901.part3b,
   OMA.P_mo_178901.part4a,
   OMA.P_mo_178901.part4b⟩
