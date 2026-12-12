import OMAStatements.S_mo_485558

open OMA.S_mo_485558
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_485558.main := by
  have cancel {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
      (i : R →+* R') (hi : Function.Injective i) (a b : A →+* R)
      (h : i.comp a = i.comp b) : a = b := by
    ext x
    exact hi (DFunLike.congr_fun h x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R R' A _ _ _ i hi a b
    exact ⟨cancel i hi a b, fun h => congrArg (i.comp) h⟩
  · intro R K S A _ _ _ _ j f
    constructor
    · intro h a b hs hk
      exact ⟨R, inferInstance, RingHom.id R, fun _ _ e => e,
        congrArg (RingHom.comp (RingHom.id R)) (h a b hs hk)⟩
    · intro h a b hs hk
      obtain ⟨R', _, i, hi, he⟩ := h a b hs hk
      exact cancel i hi a b he
  · intro S A R _ _ _ _ _ a b
    have left (h : A →ₐ[S] R)
        (e : h.comp (lmul' S) = lift a b (fun _ _ => Commute.all _ _)) : h = a := by
      ext x
      simpa using DFunLike.congr_fun e (includeLeft (R := S) (S := S) (A := A) (B := A) x)
    have right (h : A →ₐ[S] R)
        (e : h.comp (lmul' S) = lift a b (fun _ _ => Commute.all _ _)) : h = b := by
      ext x
      simpa using DFunLike.congr_fun e (includeRight (R := S) (A := A) (B := A) x)
    refine ⟨⟨?_, ?_⟩, left⟩
    · rintro ⟨h, e⟩
      exact (left h e).symm.trans (right h e)
    · rintro rfl
      refine ⟨a, Algebra.TensorProduct.ext' ?_⟩
      intro x y
      simp
  · intro R R' K K' _ _ _ _ _ _ _ _ _ _ _ I hd hs hk γ
    let left := includeLeft (R := R) (S := R) (A := R') (B := R')
    let right := includeRight (R := R) (A := R') (B := R')
    let leftK := includeLeft (R := K) (S := K) (A := K') (B := K')
    let rightK := includeRight (R := K) (A := K') (B := K')
    let p := IsScalarTower.toAlgHom R R' K'
    let q := IsScalarTower.toAlgHom R K K'
    let m := tensorSquareMap R R' K K'
    have hl : m.comp left = (leftK.restrictScalars R).comp p := by
      simp [m, left, leftK, p, tensorSquareMap]
    have hr : m.comp right = (rightK.restrictScalars R).comp p := by
      simp [m, right, rightK, p, tensorSquareMap]
    have hgeneric : (leftK.restrictScalars R).comp q =
        (rightK.restrictScalars R).comp q := by
      apply AlgHom.ext
      intro x
      change leftK (algebraMap K K' x) = rightK (algebraMap K K' x)
      exact (leftK.commutes x).trans (rightK.commutes x).symm
    have cocycle (z : I.obj R') (hz : I.map p z = I.map q γ) :
        I.map left z = I.map right z := by
      apply hs
      change I.map m (I.map left z) = I.map m (I.map right z)
      rw [← I.map_comp, ← I.map_comp, hl, hr, I.map_comp, I.map_comp, hz,
        ← I.map_comp, ← I.map_comp, hgeneric]
    have hbase : p.comp (Algebra.ofId R R') = q.comp (Algebra.ofId R K) := by
      apply AlgHom.ext
      intro x
      exact (p.commutes x).trans (q.commutes x).symm
    have hmap (z : I.obj R) :
        I.map p (I.map (Algebra.ofId R R') z) =
          I.map q (I.map (Algebra.ofId R K) z) := by
      rw [← I.map_comp, ← I.map_comp, hbase]
    refine ⟨cocycle, ⟨?_, ?_⟩, fun _ _ e => hd.1 e⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, hw⟩ := hd.2 z (cocycle z hz)
      refine ⟨w, hk ?_⟩
      rw [← hmap, hw, hz]
    · rintro ⟨w, hw⟩
      exact ⟨I.map (Algebra.ofId R R') w, (hmap w).trans (congrArg (I.map q) hw)⟩
  · intro R K _ _ _ _ hRK t ht0 ht
    dsimp only
    refine ⟨⟨(1 : Rˣ)⟩, ?_⟩
    intro R' K' _ _ _ _ _ _ _ _ _ _ hi
    refine ⟨⟨(1 : R'ˣ)⟩, ?_⟩
    rintro ⟨w, hw⟩
    change R'ˣ at w
    have he := congrArg (fun x : K'ˣ => (x : K')) hw
    change algebraMap R' K' (w : R') = algebraMap K K' (algebraMap R K t) at he
    have h₁ := DFunLike.congr_fun (IsScalarTower.algebraMap_eq R R' K') t
    have h₂ := DFunLike.congr_fun (IsScalarTower.algebraMap_eq R K K') t
    have hval : (w : R') = algebraMap R R' t :=
      hi (he.trans (h₂.symm.trans h₁))
    apply ht (IsUnit.of_map (algebraMap R R') t ?_)
    rw [← hval]
    exact w.isUnit
