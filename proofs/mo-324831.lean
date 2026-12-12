import OMAStatements.S_mo_324831
import Mathlib

namespace OMA.Sol324831
open OMA.S_mo_324831

theorem ps {K : Type} [CommRing K] (n : ℕ) (t : Fin n → K) (s : Fin n → Bool) :
    prodSelected n t s = ∏ i, if s i then t i else 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.prod_univ_castSucc]; simp only [prodSelected, ih]; rfl

theorem pa {K : Type} [CommRing K] (n : ℕ) (t : Fin n → K) : prodAll n t = ∏ i, t i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.prod_univ_castSucc]; simp only [prodAll, ih]; rfl

variable {K : Type} [CommRing K]

theorem cE1 (i j : Fin 4) : (cliffE1 (K := K)) i j =
    if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem cE2 (i j : Fin 4) : (cliffE2 (K := K)) i j =
    if (i.val = 2 ∧ j.val = 0) then 1 else if (i.val = 3 ∧ j.val = 1) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem cF1 (i j : Fin 4) : (cliffF1 (K := K)) i j =
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem cF2 (i j : Fin 4) : (cliffF2 (K := K)) i j =
    if (i.val = 0 ∧ j.val = 2) then 1 else if (i.val = 1 ∧ j.val = 3) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem eB (A B : Mat2 K) (i j : Fin 4) : evenBlock A B i j =
    if i.val = 0 ∧ j.val = 0 then A.a else if i.val = 0 ∧ j.val = 3 then A.b else
    if i.val = 3 ∧ j.val = 0 then A.c else if i.val = 3 ∧ j.val = 3 then A.d else
    if i.val = 1 ∧ j.val = 1 then B.a else if i.val = 1 ∧ j.val = 2 then B.b else
    if i.val = 2 ∧ j.val = 1 then B.c else if i.val = 2 ∧ j.val = 2 then B.d else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem o4 (i j : Fin 4) : (mat4One (K := K)) i j = if i.val = j.val then 1 else 0 := by
  simp only [mat4One, Fin.val_inj]

end OMA.Sol324831

/-- Group part: `Φ` is a homomorphism by centrality of `ι`, injective by applying `π`, surjective
via `(s (π m))⁻¹ * m ∈ ker π`; the 4×4 Clifford / Siegel identities are entrywise ring identities;
the converse reads seven entries of the hypotheses; √2 irrationality; the conjugate of `E₁E₂` by an
even block has zero `(1,2)` entry; torus parts via `∏`-formulas for `prodSelected`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324831.main := by
  open OMA.S_mo_324831 OMA.Sol324831 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Z M _ _ _ ι π s hι hinj hcent hπ hker hs hsec Φ
    have π1 : π 1 = 1 := by
      have := hπ 1 1; rw [mul_one] at this; exact mul_left_cancel (this.symm.trans (mul_one _).symm)
    have hιk : ∀ z, π (ι z) = 1 := fun z => (hker _).mpr ⟨z, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨g1, z1⟩ ⟨g2, z2⟩
      simp only [Φ]
      rw [hs, hι]
      simp only [mul_assoc]
      rw [← mul_assoc (s g2) (ι z1), ← hcent z1 (s g2), mul_assoc]
    · rintro ⟨g1, z1⟩ ⟨g2, z2⟩ h
      simp only [Φ] at h
      have hg : g1 = g2 := by
        have := congrArg π h
        rwa [hπ, hπ, hιk, hιk, mul_one, mul_one, hsec, hsec] at this
      subst hg
      rw [hinj _ _ (mul_left_cancel h)]
    · intro m
      have pinv : ∀ x, π x⁻¹ = (π x)⁻¹ := fun x =>
        eq_inv_of_mul_eq_one_left (by rw [← hπ, inv_mul_cancel, π1])
      obtain ⟨z, hz⟩ := (hker ((s (π m))⁻¹ * m)).mp (by rw [hπ, pinv, hsec, inv_mul_cancel])
      exact ⟨(π m, z), by simp only [Φ]; rw [hz, mul_inv_cancel_left]⟩
    · intro ν detG hν hνι hνs p
      simp only [Φ]
      rw [hν, hνs, hνι]
  · intro K _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, cE1]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, cE2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, cF1]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, cF2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, mat4Zero, cE1, cE2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, mat4Zero, cF1, cF2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, o4, cE1, cF1]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, o4, cE2, cF2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, mat4Zero, cE1, cF2]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Add, mat4Mul, mat4Zero, cE2, cF1]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [o4, eB, siegelEmbed, mat2Smul, mat2Det, mat2One]
    · intro g₁ g₂ l₁ l₂; funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, eB, siegelEmbed, mat2Smul, mat2Det, mat2Mul] <;> ring
    · intro g lam; funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Smul, o4, eB, siegelEmbed, evenRev, mat2Adj, mat2Smul, mat2Det] <;> ring
    · intro g lam
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Add, mat4Smul, cE1, cE2, eB, siegelEmbed, mat2Smul, mat2Det] <;> ring
      · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Add, mat4Smul, cE1, cE2, eB, siegelEmbed, mat2Smul, mat2Det] <;> ring
      · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Add, mat4Smul, cF1, cF2, eB, siegelEmbed, mat2Smul, mat2Det] <;> ring
      · funext i j; fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Add, mat4Smul, cF1, cF2, eB, siegelEmbed, mat2Smul, mat2Det] <;> ring
    · intro A B g h lamInv hl h1 h2 h3
      have x1 := congrFun (congrFun h1 0) 2
      have x2 := congrFun (congrFun h1 1) 0
      have x3 := congrFun (congrFun h1 2) 0
      have x4 := congrFun (congrFun h2 1) 0
      have x5 := congrFun (congrFun h2 2) 0
      have x6 := congrFun (congrFun h2 3) 1
      have x7 := congrFun (congrFun h3 3) 1
      simp [mat4Mul, mat4Add, mat4Smul, cE1, cE2, cF1, cF2, eB] at x1 x2 x3 x4 x5 x6 x7
      obtain ⟨Aa, Ab, Ac, Ad⟩ := A
      obtain ⟨Ba, Bb, Bc, Bd⟩ := B
      obtain ⟨ga, gb, gc, gd⟩ := g
      simp only at x1 x2 x3 x4 x5 x6 x7 hl ⊢
      have hAb : Ab = 0 := by linear_combination x1
      have hBa : Ba = Aa * ga := by linear_combination x2
      have hBc : Bc = Aa * gc := by linear_combination x3
      have hBb : Bb = Aa * gb := by linear_combination x4
      have hBd : Bd = Aa * gd := by linear_combination x5
      have hAc : Ac = 0 := by linear_combination x7
      subst hAb hBa hBc hBb hBd hAc
      have hAd : Ad = Aa * (ga * gd - gb * gc) := by
        first | linear_combination x6 | linear_combination -x6
      subst hAd
      refine ⟨?_, fun g' lam' hg => ?_⟩
      · funext i j; fin_cases i <;> fin_cases j <;>
          simp [eB, siegelEmbed, mat2Smul, mat2Det]
      · have y0 := congrFun (congrFun hg 0) 0
        have y1 := congrFun (congrFun hg 1) 1
        have y2 := congrFun (congrFun hg 1) 2
        have y3 := congrFun (congrFun hg 2) 1
        have y4 := congrFun (congrFun hg 2) 2
        simp [eB, siegelEmbed, mat2Smul, mat2Det] at y0 y1 y2 y3 y4
        subst y0
        obtain ⟨g'a, g'b, g'c, g'd⟩ := g'
        simp only at y1 y2 y3 y4
        have cancel : ∀ x y : K, lam' * x = lam' * y → x = y := fun x y hxy => by
          have := congrArg (fun t => lamInv * t) hxy
          simp only [← mul_assoc, mul_comm lamInv lam', hl, one_mul] at this
          exact this
        refine ⟨rfl, ?_⟩
        rw [cancel _ _ y1, cancel _ _ y2, cancel _ _ y3, cancel _ _ y4]
  · intro p q hq h
    have hp : p ≠ 0 := by rintro rfl; simp at h; exact hq (by nlinarith [sq_nonneg q])
    apply irrational_sqrt_two.ne_rational |q| |p|
    have hpos : (0 : ℝ) < (|q| : ℤ) / (|p| : ℤ) := by
      push_cast; exact div_pos (by positivity) (by positivity)
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hpos]
    have hp' : ((|p| : ℤ) : ℝ) ≠ 0 := by positivity
    field_simp
    have : ((|q| * |q| : ℤ) : ℝ) = ((2 * (|p| * |p|) : ℤ) : ℝ) := by
      congr 1; rw [abs_mul_abs_self, abs_mul_abs_self]; exact h.symm
    push_cast at this ⊢
    rw [abs_mul_abs_self, abs_mul_abs_self] at this
    rw [sq_abs, sq_abs]; nlinarith [this]
  · intro K _ hK A B Ainv Binv hinv ⟨c, hc, hc0⟩
    have := congrFun (congrFun hc 1) 2
    simp [mat4Mul, mat4Smul, eB, cE1, cE2, cF2] at this
    exact hc0 (by simpa using this.symm)
  · intro K _ n
    refine ⟨fun t₁ t₂ l₁ l₂ s => ?_, fun t lam s => ?_, fun t₁ t₂ l₁ l₂ l₁Inv hl h => ?_⟩
    · simp only [torusEmbed, ps]
      have : ∏ i, (if s i then t₁ i * t₂ i else 1) =
          (∏ i, if s i then t₁ i else 1) * ∏ i, if s i then t₂ i else 1 := by
        rw [← Finset.prod_mul_distrib]; congr 1; funext i; split_ifs <;> simp
      rw [this]; ring
    · simp only [torusEmbed, ps, pa]
      have : (∏ i, if s i then t i else 1) * (∏ i, if !s i then t i else 1) = ∏ i, t i := by
        rw [← Finset.prod_mul_distrib]; congr 1; funext i; cases s i <;> simp
      rw [← this]; ring
    · have h0 := congrFun h (fun _ => false)
      simp [torusEmbed, ps] at h0
      refine ⟨h0, funext fun i => ?_⟩
      have hi := congrFun h (fun j => decide (j = i))
      simp [torusEmbed, ps, Finset.prod_ite_eq'] at hi
      rw [← h0] at hi
      have := congrArg (fun x => l₁Inv * x) hi
      simp only [← mul_assoc, mul_comm l₁Inv l₁, hl, one_mul] at this
      exact this
