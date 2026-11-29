import OMAStatements.S_mo_244054

open OMA.S_mo_244054 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_244054.main := by
  classical
  constructor
  · intro p hp d ν _ _ flux
    have row (w : Plane) (s : Fin 2) :
        ((edges p) *ᵥ w) s = p s.succ ⬝ᵥ w - p 0 ⬝ᵥ w := by
      exact sub_dotProduct (p s.succ) (p 0) w
    constructor
    · rintro ⟨c, w, hw, hf⟩
      have he : (edges p) *ᵥ w = differences d := by
        funext s
        rw [row]
        dsimp [differences]
        linarith [hw s.succ, hw 0]
      rwa [← he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp), one_mulVec]
    · intro hf
      let w := (edges p)⁻¹ *ᵥ differences d
      have he : (edges p) *ᵥ w = differences d := by
        simp only [w, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp), one_mulVec]
      refine ⟨d 0 - p 0 ⬝ᵥ w, w, ?_, hf⟩
      intro i
      refine Fin.cases (by ring) (fun s => ?_) i
      have hs := congrFun he s
      rw [row] at hs
      dsimp [differences] at hs
      linarith
  · intro n m p v hJ hconn D hD
    let G := weightedGradient p v D
    let B := LinearMap.toMatrix' G
    have kerG : LinearMap.ker G = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      let val (a : Fin n) := valueAt D a u
      have constantTri (t : Fin m) (i : Fin 3) : val (v t i) = val (v t 0) := by
        refine Fin.cases rfl (fun s => ?_) i
        let J := edges (p ∘ v t)
        let z : Plane := fun j => val (v t j.succ) - val (v t 0)
        have hscale : Real.sqrt (|J.det| / 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (by have h := abs_pos.mpr (hJ t); dsimp [J]; positivity))
        have hz : J⁻¹ *ᵥ z = 0 := by
          funext j
          have e := congrFun hu (t,j)
          change Real.sqrt (|J.det| / 2) * (J⁻¹ *ᵥ z) j = 0 at e
          exact (mul_eq_zero.mp e).resolve_left hscale
        have h := congrArg (fun z' => J *ᵥ z') hz
        simp only [mulVec_mulVec, mul_nonsing_inv J (isUnit_iff_ne_zero.mpr (hJ t)),
          one_mulVec, mulVec_zero] at h
        exact sub_eq_zero.mp (congrFun h s)
      obtain ⟨a, ha⟩ := hD
      have eqAlong (b : Fin n) : val b = val a := by
        induction hconn a b with
        | refl => rfl
        | tail _ e ih =>
          obtain ⟨t, i, j, rfl, rfl⟩ := e
          exact (constantTri t j).trans ((constantTri t i).symm.trans ih)
      funext b
      simpa [val, valueAt, b.property, ha] using eqAlong b.val
    have hB : B.mulVecLin = G := Matrix.toLin'_toMatrix' G
    have hk : LinearMap.ker (Bᵀ * B).mulVecLin = ⊥ := by
      rw [ker_mulVecLin_transpose_mul_self, hB, kerG]
    have inj := LinearMap.ker_eq_bot.mp hk
    have sur := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp inj)
    change ∀ rhs : Free D → ℝ, ∃! u : Free D → ℝ, (Bᵀ * B) *ᵥ u = rhs
    intro rhs
    obtain ⟨u, hu⟩ := sur rhs
    exact ⟨u, hu, fun z hz => inj (hz.trans hu.symm)⟩
