import OMAStatements.S_mo_325476
import Mathlib

-- Problem: mo-325476
-- Upstream: https://mathoverflow.net/questions/325476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_325476

open OMA.S_mo_325476 Matrix Module

variable {K : Type*} [Field K]

private theorem coordinateFinrank (n : ℕ) : finrank K (Fin n → K) = n := by
  simp

private theorem intermediate {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Submodule K V} (hab : A ≤ B) (n : ℕ)
    (ha : finrank K A ≤ n) (hb : n ≤ finrank K B) :
    ∃ W : Submodule K V, finrank K W = n ∧ A ≤ W ∧ W ≤ B := by
  induction n with
  | zero =>
    exact ⟨A, by omega, le_rfl, hab⟩
  | succ n ih =>
    by_cases h : finrank K A ≤ n
    · obtain ⟨W, hw, haw, hwb⟩ := ih h (by omega)
      have hlt : W < B := lt_of_le_of_ne hwb (fun e => by rw [e] at hw; omega)
      obtain ⟨x, hxb, hxw⟩ := SetLike.exists_of_lt hlt
      refine ⟨W ⊔ Submodule.span K {x}, ?_, haw.trans le_sup_left, ?_⟩
      · rw [Submodule.finrank_sup_span_singleton hxw, hw]
      · exact sup_le hwb (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxb))
    · exact ⟨A, by omega, le_rfl, hab⟩

private theorem squareZero {v w : ℕ} (X : Matrix (Fin w) (Fin w) K)
    {i : Matrix (Fin v) (Fin w) K} {j : Matrix (Fin w) (Fin v) K}
    (hij : i * j = 0) (hji : j * i = X) : X * X = 0 := by
  rw [← hji, Matrix.mul_assoc j i (j * i), ← Matrix.mul_assoc i j i, hij,
    Matrix.zero_mul, Matrix.mul_zero]

private theorem rangeLeKer {w : ℕ} {X : Matrix (Fin w) (Fin w) K} (h : X * X = 0) :
    LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

private theorem nullity {w : ℕ} (X : Matrix (Fin w) (Fin w) K) :
    X.rank + finrank K (LinearMap.ker X.mulVecLin) = w := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, coordinateFinrank]

private theorem affine {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) :
    InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X := by
  constructor
  · rintro ⟨i, j, hij, hji⟩
    have hs := squareZero X hij hji
    have hr : X.rank ≤ v := by
      rw [← hji]
      exact (Matrix.rank_mul_le_left j i).trans (by simpa using j.rank_le_card_width)
    have hsum : X.rank + X.rank ≤ w := by
      simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero hs
    exact ⟨hs, Nat.le_min.mpr ⟨hr, by omega⟩⟩
  · rintro ⟨hs, hr⟩
    let R := LinearMap.range X.mulVecLin
    have hdim : finrank K R ≤ finrank K (Fin v → K) := by
      rw [coordinateFinrank]
      exact (Nat.le_min.mp hr).1
    obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := K)).mp hdim
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let i := f.comp X.mulVecLin.rangeRestrict
    let j := R.subtype.comp g
    refine ⟨i.toMatrix', j.toMatrix', ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', map_zero]
      apply LinearMap.ext
      intro x
      funext a
      have hz : X.mulVecLin (g x : Fin w → K) = 0 :=
        (rangeLeKer hs) (g x).property
      change f (X.mulVecLin.rangeRestrict (g x : Fin w → K)) a = 0
      have hz' : X.mulVecLin.rangeRestrict (g x : Fin w → K) = 0 := Subtype.ext hz
      rw [hz', map_zero]
      rfl
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
      have hgj (x : R) : g (f x) = x := LinearMap.congr_fun hg x
      apply LinearMap.ext
      intro x
      funext a
      change (g (f (X.mulVecLin.rangeRestrict x)) : Fin w → K) a = X.mulVecLin x a
      rw [hgj]
      rfl

private theorem springer {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ ∃ W : Submodule K (Fin w → K),
      finrank K W = v ∧ LinearMap.range X.mulVecLin ≤ W ∧ W ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · rintro ⟨i, j, hij, hji, hj⟩
    have hr : LinearMap.range j.mulVecLin ≤ LinearMap.ker i.mulVecLin := by
      rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hij, Matrix.mulVecLin_zero]
    refine ⟨LinearMap.range j.mulVecLin, ?_, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hj, coordinateFinrank]
    · rw [← hji, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · intro x hx
      have hx' := LinearMap.mem_ker.mp (hr hx)
      rw [LinearMap.mem_ker, ← hji, Matrix.mulVecLin_mul, LinearMap.comp_apply, hx', map_zero]
  · rintro ⟨W, hW, hr, hk⟩
    let e : (Fin v → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _
      (by rw [coordinateFinrank, hW])
    let i := e.symm.toLinearMap.comp (X.mulVecLin.codRestrict W (fun x => hr ⟨x, rfl⟩))
    let j := W.subtype.comp e.toLinearMap
    refine ⟨i.toMatrix', j.toMatrix', ?_, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', map_zero]
      apply LinearMap.ext
      intro x
      funext a
      have hz : X.mulVecLin (e x : Fin w → K) = 0 := hk (e x).property
      change e.symm (X.mulVecLin.codRestrict W _ (e x : Fin w → K)) a = 0
      rw [show X.mulVecLin.codRestrict W _ (e x : Fin w → K) = 0 from Subtype.ext hz, map_zero]
      rfl
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro x
      funext a
      change (e (e.symm (X.mulVecLin.codRestrict W _ x)) : Fin w → K) a = X.mulVecLin x a
      rw [e.apply_symm_apply]
      rfl
    · intro x y he
      apply e.injective
      apply Subtype.ext
      change j x = j y
      simpa only [LinearMap.toMatrix'_mulVec] using he

private theorem pos {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (hvw : v ≤ w) :
    InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  constructor
  · intro h
    obtain ⟨W, hd, hr, hk⟩ := (springer X).mp h
    obtain ⟨i, j, hij, hji, _⟩ := h
    have h1 : X.rank ≤ v := (Submodule.finrank_mono hr).trans_eq hd
    have h2 := Submodule.finrank_mono hk
    have hn := nullity X
    exact ⟨squareZero X hij hji, Nat.le_min.mpr ⟨h1, by omega⟩⟩
  · rintro ⟨hs, hr⟩
    obtain ⟨hr1, hr2⟩ := Nat.le_min.mp hr
    have hn := nullity X
    exact (springer X).mpr (intermediate (rangeLeKer hs) v hr1 (by omega))

private theorem posEmpty {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (h : w < v) :
    ¬ InM1Pos v w X := by
  intro hp
  obtain ⟨W, hd, _, _⟩ := (springer X).mp hp
  have hw := W.finrank_le
  rw [coordinateFinrank, hd] at hw
  omega

private theorem transposeInjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Function.Injective A.transpose.mulVec ↔ Function.Surjective A.mulVec := by
  have h : Function.Injective A.transpose.mulVec ↔ A.transpose.rank = m := by
    change Function.Injective A.transpose.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hn := A.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [coordinateFinrank] at hn
    change A.transpose.rank + _ = m at hn
    omega
  rw [h, Matrix.rank_transpose]
  change A.rank = m ↔ Function.Surjective A.mulVecLin
  rw [← LinearMap.range_eq_top]
  constructor
  · intro ha
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, coordinateFinrank]
    exact ha.ge
  · intro ha
    rw [Matrix.rank, ha, finrank_top, coordinateFinrank]

private theorem transposePos {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) :
    InM1Neg v w X ↔ InM1Pos v w X.transpose := by
  constructor
  · rintro ⟨i, j, hij, hji, hi⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, (transposeInjective i).mpr hi⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji]
  · rintro ⟨i, j, hij, hji, hj⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, (transposeInjective j.transpose).mp ?_⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji, Matrix.transpose_transpose]
    · simpa only [Matrix.transpose_transpose] using hj

private theorem neg {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (hvw : v ≤ w) :
    InM1Neg v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  rw [transposePos, pos _ hvw]
  unfold InNilpOrbitClosure
  rw [Matrix.rank_transpose, ← Matrix.transpose_mul]
  constructor
  · rintro ⟨hs, hr⟩
    exact ⟨Matrix.transpose_injective (hs.trans Matrix.transpose_zero.symm), hr⟩
  · rintro ⟨hs, hr⟩
    exact ⟨(congrArg Matrix.transpose hs).trans Matrix.transpose_zero, hr⟩

private theorem negEmpty {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (h : w < v) :
    ¬ InM1Neg v w X :=
  fun hn => posEmpty X.transpose h ((transposePos X).mp hn)

private theorem stdApply {w r : ℕ} (h : 2 * r ≤ w) (x : Fin w → K) (a : Fin w) :
    (stdNilp K w r).mulVecLin x a = if ha : a.val < r then x ⟨a.val + r, by omega⟩ else 0 := by
  change (∑ b : Fin w, (stdNilp K w r) a b * x b) = _
  split_ifs with ha
  · let b : Fin w := ⟨a.val + r, by omega⟩
    change (∑ c : Fin w, (stdNilp K w r) a c * x c) = x b
    rw [Finset.sum_eq_single b]
    · simp [stdNilp, ha, b]
    · intro c _ hcb
      have hc : c.val ≠ a.val + r := fun he => hcb (Fin.ext he)
      simp [stdNilp, hc]
    · simp
  · simp [stdNilp, ha]

private theorem standard {w r : ℕ} (h : 2 * r ≤ w) :
    stdNilp K w r * stdNilp K w r = 0 ∧ (stdNilp K w r).rank = r := by
  let X := stdNilp K w r
  let left : Fin r → Fin w := fun a => ⟨a.val, by have := a.isLt; omega⟩
  let right : Fin r → Fin w := fun b => ⟨b.val + r, by have := b.isLt; omega⟩
  change X * X = 0 ∧ X.rank = r
  constructor
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_zero]
    apply LinearMap.ext
    intro x
    funext a
    change X.mulVecLin (X.mulVecLin x) a = 0
    rw [stdApply h]
    split_ifs with ha
    · rw [stdApply h]
      exact dif_neg (by change ¬ a.val + r < r; omega)
    · rfl
  · apply le_antisymm
    · let f := (LinearMap.funLeft K K left).comp (LinearMap.range X.mulVecLin).subtype
      have hf : Function.Injective f := by
        intro x y he
        apply Subtype.ext
        funext a
        by_cases ha : a.val < r
        · exact congrFun he ⟨a.val, ha⟩
        · obtain ⟨x₀, hx⟩ := x.property
          obtain ⟨y₀, hy⟩ := y.property
          rw [← hx, ← hy, stdApply h, stdApply h, dif_neg ha, dif_neg ha]
      have hfr := LinearMap.finrank_le_finrank_of_injective hf
      rw [coordinateFinrank] at hfr
      exact hfr
    · have he : X.submatrix left right = (1 : Matrix (Fin r) (Fin r) K) := by
        ext a b
        rw [Matrix.submatrix_apply, Matrix.one_apply]
        change (if a.val < r ∧ b.val + r = a.val + r then (1 : K) else 0) = _
        simp [a.isLt, Fin.ext_iff, eq_comm]
      have hs := Matrix.rank_submatrix_le X left right
      rw [he, Matrix.rank_one, Fintype.card_fin] at hs
      exact hs

private theorem posAffine {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (hvw : v ≤ w) :
    InM1Pos v w X ↔ InM0 (min v (w - v)) w X := by
  rw [pos X hvw, affine X, min_eq_left (show min v (w - v) ≤ w / 2 by omega)]

private theorem surjectivity (v w : ℕ) :
    (∀ X : Matrix (Fin w) (Fin w) K, InM1Pos v w X ↔ InM0 v w X) ↔ 2 * v ≤ w + 1 := by
  constructor
  · intro h
    by_cases hvw : v ≤ w
    · let r := min v (w / 2)
      obtain ⟨hs, hr⟩ := standard (K := K) (w := w) (r := r) (by dsimp [r]; omega)
      have ha := (affine (v := v) (stdNilp K w r)).mpr ⟨hs, hr.le⟩
      have hp := (pos (stdNilp K w r) hvw).mp ((h _).mpr ha)
      have hb := hp.2
      rw [hr] at hb
      dsimp [r] at hb
      omega
    · have ha : InM0 v w (0 : Matrix (Fin w) (Fin w) K) := by
        exact ⟨0, 0, by simp, by simp⟩
      exact False.elim (posEmpty _ (by omega) ((h _).mpr ha))
  · intro h X
    rw [pos X (by omega), affine X, show min v (w - v) = min v (w / 2) by omega]

private theorem reflected {v w : ℕ} (X : Matrix (Fin w) (Fin w) K) (hvw : v ≤ w) :
    InM1Pos v w X ↔ InM1Neg (w - v) w X := by
  rw [pos X hvw, neg X (Nat.sub_le _ _), show w - (w - v) = v by omega, min_comm]

end OMA.Aux_mo_325476

open OMA.S_mo_325476 OMA.Aux_mo_325476 in
theorem OMA.solution : type_of% @OMA.S_mo_325476.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ v w X
    refine ⟨affine X, pos X, posEmpty X, neg X, negEmpty X, ?_, posAffine X⟩
    intro h
    exact (pos X h).trans (neg X h).symm
  · intro K _ v w
    exact ⟨surjectivity v w, fun _ h => standard h⟩
  · intro K _ v w X hvw
    refine ⟨reflected X hvw, ?_, springer X⟩
    intro h
    have hm : min v (w - v) = w - v := min_eq_right (by omega)
    have hm' : min (w - v) (w - (w - v)) = w - v := min_eq_left (by omega)
    constructor
    · simpa only [hm] using posAffine X hvw
    · exact (pos X (Nat.sub_le _ _)).trans (by
        rw [hm', affine X, min_eq_left (show w - v ≤ w / 2 by omega)])
  · intro K _
    have ha (X : Matrix (Fin 6) (Fin 6) K) :
        InM0 4 6 X ↔ InNilpOrbitClosure 6 3 X := affine X
    have hp (X : Matrix (Fin 6) (Fin 6) K) :
        InM1Pos 4 6 X ↔ InNilpOrbitClosure 6 2 X := pos X (by decide)
    obtain ⟨hs, hr⟩ := standard (K := K) (w := 6) (r := 3) (by decide)
    refine ⟨ha, hp, ⟨(ha _).mpr ⟨hs, hr.le⟩, ?_⟩, ?_⟩
    · intro h
      have hb := ((hp _).mp h).2
      omega
    · intro X
      exact ⟨reflected X (by decide), (neg (v := 2) X (by decide)).trans (affine (v := 2) X).symm⟩
