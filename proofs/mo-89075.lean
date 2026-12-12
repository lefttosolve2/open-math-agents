import OMAStatements.S_mo_89075
import Mathlib

/-!
All claims are reduced to polynomial identities in the matrix entries. A local `CommRing`
instance is built from the ring data, the entries of the fixed matrices (`J`, `α'`, `α`, the
coordinate parametrizations) are recorded as definitional equations, and every matrix identity is
checked entrywise by `ring` or `linear_combination` (using `2 * inv2 = 1` where needed).
Membership in `𝔰𝔭₄` and `𝔪₅` is turned into explicit linear relations between entries.
The `Sp(4)`-conjugation part is transported to Mathlib matrices, where it follows from
associativity, `gᵀ J g = J`, `g g⁻¹ = g⁻¹ g = 1`, `α'³ = α'` and cyclicity of the trace.
For the dual numbers the witness is `E₀₃ + ε (E₁₀ - E₃₂)`, whose square is `ε (E₁₃ - E₀₂)`.
-/

set_option maxHeartbeats 1600000 in
open OMA.S_mo_89075 in
theorem OMA.solution : type_of% @OMA.S_mo_89075.main := by
  intro R r inv2 h2
  let _ : CommRing R := @CommRing.ofMinimalAxioms R ⟨r.add⟩ ⟨r.mul⟩ ⟨r.neg⟩ ⟨r.zero⟩ ⟨r.one⟩
    r.add_assoc r.zero_add r.add_left_neg r.mul_assoc r.mul_comm r.one_mul r.left_distrib
  have hA : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hZ : r.zero = 0 := rfl
  have hS : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have h2' : (1 + 1) * inv2 = 1 := h2
  have bMul : ∀ A B : Mat4 R, Matrix.of (mat4Mul r A B) = Matrix.of A * Matrix.of B := by
    intro A B
    ext i j
    show (A i 0 * B 0 j + A i 1 * B 1 j) + (A i 2 * B 2 j + A i 3 * B 3 j) = ∑ k, A i k * B k j
    rw [Fin.sum_univ_four]
    ring
  have bSmul : ∀ (c : R) (A : Mat4 R), Matrix.of (mat4Smul r c A) = c • Matrix.of A := by
    intro c A
    ext i j
    rfl
  have bTr : ∀ A : Mat4 R, Matrix.of (mat4Trans A) = (Matrix.transpose (Matrix.of A)) := by
    intro A
    ext i j
    rfl
  have bNeg : ∀ A : Mat4 R, Matrix.of (mat4Neg r A) = -Matrix.of A := by
    intro A
    ext i j
    rfl
  have bId : Matrix.of (mat4Id r) = 1 := by
    ext i j
    rfl
  have bTrace : ∀ A : Mat4 R, mat4Trace r A = Matrix.trace (Matrix.of A) := by
    intro A
    show (A 0 0 + A 1 1) + (A 2 2 + A 3 3) = ∑ i, A i i
    rw [Fin.sum_univ_four]
    ring
  have hJ : J4 r 0 0 = 0 ∧ J4 r 0 1 = 0 ∧ J4 r 0 2 = 0 ∧ J4 r 0 3 = 1 ∧
      J4 r 1 0 = 0 ∧ J4 r 1 1 = 0 ∧ J4 r 1 2 = 1 ∧ J4 r 1 3 = 0 ∧
      J4 r 2 0 = 0 ∧ J4 r 2 1 = -1 ∧ J4 r 2 2 = 0 ∧ J4 r 2 3 = 0 ∧
      J4 r 3 0 = -1 ∧ J4 r 3 1 = 0 ∧ J4 r 3 2 = 0 ∧ J4 r 3 3 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsp : ∀ c : Fin 10 → R,
      sp4OfCoords r c 0 0 = c 0 ∧ sp4OfCoords r c 0 1 = c 2 ∧ sp4OfCoords r c 0 2 = c 3 ∧
      sp4OfCoords r c 0 3 = c 4 ∧ sp4OfCoords r c 1 0 = c 5 ∧ sp4OfCoords r c 1 1 = c 1 ∧
      sp4OfCoords r c 1 2 = c 6 ∧ sp4OfCoords r c 1 3 = c 3 ∧ sp4OfCoords r c 2 0 = c 7 ∧
      sp4OfCoords r c 2 1 = c 8 ∧ sp4OfCoords r c 2 2 = -c 1 ∧ sp4OfCoords r c 2 3 = -c 2 ∧
      sp4OfCoords r c 3 0 = c 9 ∧ sp4OfCoords r c 3 1 = c 7 ∧ sp4OfCoords r c 3 2 = -c 5 ∧
      sp4OfCoords r c 3 3 = -c 0 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm5 : ∀ c : Fin 5 → R,
      m5OfCoords r c 0 0 = c 0 ∧ m5OfCoords r c 0 1 = c 1 ∧ m5OfCoords r c 0 2 = c 2 ∧
      m5OfCoords r c 0 3 = 0 ∧ m5OfCoords r c 1 0 = c 3 ∧ m5OfCoords r c 1 1 = -c 0 ∧
      m5OfCoords r c 1 2 = 0 ∧ m5OfCoords r c 1 3 = -c 2 ∧ m5OfCoords r c 2 0 = c 4 ∧
      m5OfCoords r c 2 1 = 0 ∧ m5OfCoords r c 2 2 = -c 0 ∧ m5OfCoords r c 2 3 = c 1 ∧
      m5OfCoords r c 3 0 = 0 ∧ m5OfCoords r c 3 1 = -c 4 ∧ m5OfCoords r c 3 2 = c 3 ∧
      m5OfCoords r c 3 3 = c 0 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hαP : alphaPrime r 0 0 = 1 ∧ alphaPrime r 0 1 = 0 ∧ alphaPrime r 0 2 = 0 ∧
      alphaPrime r 0 3 = 0 ∧ alphaPrime r 1 0 = 0 ∧ alphaPrime r 1 1 = 0 ∧
      alphaPrime r 1 2 = 0 ∧ alphaPrime r 1 3 = 0 ∧ alphaPrime r 2 0 = 0 ∧
      alphaPrime r 2 1 = 0 ∧ alphaPrime r 2 2 = 0 ∧ alphaPrime r 2 3 = 0 ∧
      alphaPrime r 3 0 = 0 ∧ alphaPrime r 3 1 = 0 ∧ alphaPrime r 3 2 = 0 ∧
      alphaPrime r 3 3 = -1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hαL : alphaLevi r 0 0 = 1 ∧ alphaLevi r 0 1 = 0 ∧ alphaLevi r 0 2 = 0 ∧
      alphaLevi r 0 3 = 0 ∧ alphaLevi r 1 0 = 0 ∧ alphaLevi r 1 1 = 1 ∧
      alphaLevi r 1 2 = 0 ∧ alphaLevi r 1 3 = 0 ∧ alphaLevi r 2 0 = 0 ∧
      alphaLevi r 2 1 = 0 ∧ alphaLevi r 2 2 = -1 ∧ alphaLevi r 2 3 = 0 ∧
      alphaLevi r 3 0 = 0 ∧ alphaLevi r 3 1 = 0 ∧ alphaLevi r 3 2 = 0 ∧
      alphaLevi r 3 3 = -1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hspE : ∀ X : Mat4 R, InSp4 r X →
      X 1 3 = X 0 2 ∧ X 2 2 = -X 1 1 ∧ X 2 3 = -X 0 1 ∧ X 3 1 = X 2 0 ∧
      X 3 2 = -X 1 0 ∧ X 3 3 = -X 0 0 := by
    intro X h
    have h' : mat4Mul r (mat4Trans X) (J4 r) = mat4Neg r (mat4Mul r (J4 r) X) := h
    have k01 := congrFun (congrFun h' 0) 1
    have k02 := congrFun (congrFun h' 0) 2
    have k03 := congrFun (congrFun h' 0) 3
    have k12 := congrFun (congrFun h' 1) 2
    have k13 := congrFun (congrFun h' 1) 3
    have k23 := congrFun (congrFun h' 2) 3
    simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, hJ, hA, hM,
        hN] at k01 k02 k03 k12 k13 k23
    exact ⟨by linear_combination -k23, by linear_combination k12, by linear_combination k13,
      by linear_combination k01, by linear_combination k02, by linear_combination k03⟩
  have hm5E : ∀ X : Mat4 R, InM5 r X →
      X 0 3 = 0 ∧ X 1 1 = -X 0 0 ∧ X 1 2 = 0 ∧ X 1 3 = -X 0 2 ∧ X 2 1 = 0 ∧
      X 2 2 = -X 0 0 ∧ X 2 3 = X 0 1 ∧ X 3 0 = 0 ∧ X 3 1 = -X 2 0 ∧ X 3 2 = X 1 0 ∧
      X 3 3 = X 0 0 := by
    intro X h
    obtain ⟨ht, h'⟩ := h
    have ht' : X 0 0 + X 1 1 + (X 2 2 + X 3 3) = 0 := ht
    have h'' : mat4Mul r (mat4Trans X) (J4 r) = mat4Mul r (J4 r) X := h'
    have k00 := congrFun (congrFun h'' 0) 0
    have k01 := congrFun (congrFun h'' 0) 1
    have k02 := congrFun (congrFun h'' 0) 2
    have k03 := congrFun (congrFun h'' 0) 3
    have k11 := congrFun (congrFun h'' 1) 1
    have k12 := congrFun (congrFun h'' 1) 2
    have k13 := congrFun (congrFun h'' 1) 3
    have k22 := congrFun (congrFun h'' 2) 2
    have k23 := congrFun (congrFun h'' 2) 3
    have k33 := congrFun (congrFun h'' 3) 3
    simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, hJ, hA,
        hM] at k00 k01 k02 k03 k11 k12 k13 k22 k23 k33
    exact ⟨by linear_combination inv2 * k33 - X 0 3 * h2',
      by linear_combination inv2 * (ht' + k03 + k12) - (X 1 1 + X 0 0) * h2',
      by linear_combination inv2 * k22 - X 1 2 * h2',
      by linear_combination k23,
      by linear_combination (-inv2) * k11 - X 2 1 * h2',
      by linear_combination -k12 + inv2 * (ht' + k03 + k12) - (X 1 1 + X 0 0) * h2',
      by linear_combination -k13,
      by linear_combination (-inv2) * k00 - X 3 0 * h2',
      by linear_combination -k01,
      by linear_combination -k02,
      by linear_combination -k03⟩
  have hsp_in : ∀ c : Fin 10 → R, InSp4 r (sp4OfCoords r c) := by
    intro c
    unfold InSp4
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, hJ, hsp, hA, hM, hN] <;> ring
  have hm5_in : ∀ c : Fin 5 → R, InM5 r (m5OfCoords r c) := by
    intro c
    unfold InM5 InSl4
    refine ⟨?_, ?_⟩
    · simp only [Fin.reduceFinMk, mat4Trace, sum4, hm5, hA, hZ]; ring
    · funext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, hJ,
          hm5, hA, hM] <;> ring
  have hspαP : InSp4 r (alphaPrime r) := by
    unfold InSp4
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, hJ, hαP, hA, hM, hN] <;> ring
  have hspαL : InSp4 r (alphaLevi r) := by
    unfold InSp4
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, hJ, hαL, hA, hM, hN] <;> ring
  have hLP : InLeviPrime r (alphaPrime r) := by
    unfold InLeviPrime
    exact ⟨hspαP, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hLL : InLevi r (alphaLevi r) := by
    unfold InLevi
    exact ⟨hspαL, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hLαP : InLevi r (alphaPrime r) := by
    unfold InLevi
    exact ⟨hspαP, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAsym : ∀ v w : Fin 4 → R, coverProjSp4 r inv2 w v = coverProjSp4 r inv2 v w := by
    intro v w
    funext i j
    simp only [coverProjSp4, mat4Smul, mat4Add, hA, hM]; ring
  refine ⟨?_, hsp_in, ?_, ?_, hm5_in, ?_, ?_, ?_, ?_, ?_, ⟨hLP, hLL⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1a) sp4 ⊆ sl4
  · intro X h
    obtain ⟨_, e2, _, _, _, e6⟩ := hspE X h
    show X 0 0 + X 1 1 + (X 2 2 + X 3 3) = 0
    linear_combination e2 + e6
  -- (1c) normal form in sp4
  · intro X h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hspE X h
    refine ⟨![X 0 0, X 1 1, X 0 1, X 0 2, X 0 3, X 1 0, X 1 2, X 2 0, X 2 1, X 3 0], ?_⟩
    funext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1.symm, rfl, rfl, e2.symm, e3.symm, rfl, e4.symm,
      e5.symm, e6.symm]
  -- (1d) injectivity of the sp4 coordinates
  · intro c1 c2 h
    funext k
    fin_cases k
    exacts [congrFun (congrFun h 0) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 0) 1,
      congrFun (congrFun h 0) 2, congrFun (congrFun h 0) 3, congrFun (congrFun h 1) 0,
      congrFun (congrFun h 1) 2, congrFun (congrFun h 2) 0, congrFun (congrFun h 2) 1,
      congrFun (congrFun h 3) 0]
  -- (1f) normal form in m5
  · intro X h
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hm5E X h
    refine ⟨![X 0 0, X 0 1, X 0 2, X 1 0, X 2 0], ?_⟩
    funext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, rfl, rfl, f1.symm, rfl, f2.symm, f3.symm, f4.symm, rfl, f5.symm, f6.symm, f7.symm,
      f8.symm, f9.symm, f10.symm, f11.symm]
  -- (1g) injectivity of the m5 coordinates
  · intro c1 c2 h
    funext k
    fin_cases k
    exacts [congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 2) 0]
  -- (1h) [sp4, m5] ⊆ m5
  · intro A B hAs hBm
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hspE A hAs
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hm5E B hBm
    unfold InM5 InSl4
    refine ⟨?_, ?_⟩
    · simp only [Fin.reduceFinMk, mat4Trace, sum4, mat4Bracket, mat4Sub, mat4Mul, hS, e1, e2, e3,
        e4, e5, e6,
        f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, hA, hM, hZ]; ring
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Bracket, mat4Sub, hS, hJ, e1,
            e2, e3, e4, e5, e6,
          f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, hA, hM] <;> ring
  -- (1i) squares of sp4 elements
  · intro A hAs
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hspE A hAs
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, hJ, e1, e2, e3, e4, e5, e6, hA,
          hM] <;> ring
  -- (1j) decomposition sl4 = sp4 ⊕ m5
  · intro X hX
    have ht : X 0 0 + X 1 1 + (X 2 2 + X 3 3) = 0 := hX
    obtain ⟨ca, hca⟩ : ∃ c : Fin 10 → R, c 0 = inv2 * (X 0 0 - X 3 3) ∧
        c 1 = inv2 * (X 1 1 - X 2 2) ∧ c 2 = inv2 * (X 0 1 - X 2 3) ∧
        c 3 = inv2 * (X 0 2 + X 1 3) ∧ c 4 = X 0 3 ∧ c 5 = inv2 * (X 1 0 - X 3 2) ∧
        c 6 = X 1 2 ∧ c 7 = inv2 * (X 2 0 + X 3 1) ∧ c 8 = X 2 1 ∧ c 9 = X 3 0 :=
      ⟨![inv2 * (X 0 0 - X 3 3), inv2 * (X 1 1 - X 2 2), inv2 * (X 0 1 - X 2 3),
        inv2 * (X 0 2 + X 1 3), X 0 3, inv2 * (X 1 0 - X 3 2), X 1 2, inv2 * (X 2 0 + X 3 1),
        X 2 1, X 3 0], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨cb, hcb⟩ : ∃ c : Fin 5 → R, c 0 = inv2 * (X 0 0 + X 3 3) ∧
        c 1 = inv2 * (X 0 1 + X 2 3) ∧ c 2 = inv2 * (X 0 2 - X 1 3) ∧
        c 3 = inv2 * (X 1 0 + X 3 2) ∧ c 4 = inv2 * (X 2 0 - X 3 1) :=
      ⟨![inv2 * (X 0 0 + X 3 3), inv2 * (X 0 1 + X 2 3), inv2 * (X 0 2 - X 1 3),
        inv2 * (X 1 0 + X 3 2), inv2 * (X 2 0 - X 3 1)], rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨sp4OfCoords r ca, m5OfCoords r cb, hsp_in ca, hm5_in cb, ?_, ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, mat4Add, hsp, hm5, hca, hcb,
          hA]
      · linear_combination (-X 0 0) * h2'
      · linear_combination (-X 0 1) * h2'
      · linear_combination (-X 0 2) * h2'
      · ring1
      · linear_combination (-X 1 0) * h2'
      · linear_combination (-X 1 1) * h2' + inv2 * ht
      · ring1
      · linear_combination (-X 1 3) * h2'
      · linear_combination (-X 2 0) * h2'
      · ring1
      · linear_combination (-X 2 2) * h2' + inv2 * ht
      · linear_combination (-X 2 3) * h2'
      · ring1
      · linear_combination (-X 3 1) * h2'
      · linear_combination (-X 3 2) * h2'
      · linear_combination (-X 3 3) * h2'
    · intro A' B' hA' hB' hXe
      have key : ∀ a b : R, a + a = b → a = inv2 * b := fun a b h => by
        linear_combination (-a) * h2' + inv2 * h
      have key2 : ∀ a b : R, a + a = -b → a = -(inv2 * b) := fun a b h => by
        linear_combination (-a) * h2' + inv2 * h
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hspE A' hA'
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hm5E B' hB'
      subst hXe
      refine ⟨?_, ?_⟩
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.reduceFinMk, mat4Add, hsp, hca, hA, e1, e2, e3, e4, e5, e6,
            f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
        · apply key; ring1
        · apply key; ring1
        · apply key; ring1
        · ring1
        · apply key; ring1
        · apply key; ring1
        · ring1
        · apply key; ring1
        · apply key; ring1
        · ring1
        · apply key2; ring1
        · apply key2; ring1
        · ring1
        · apply key; ring1
        · apply key2; ring1
        · apply key2; ring1
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.reduceFinMk, mat4Add, hm5, hcb, hA, e1, e3, e4, e5, e6,
            f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
        · apply key; ring1
        · apply key; ring1
        · apply key; ring1
        · apply key; ring1
        · apply key2; ring1
        · apply key2; ring1
        · apply key; ring1
        · apply key2; ring1
        · apply key; ring1
        · apply key2; ring1
        · apply key; ring1
        · apply key; ring1
  -- (2b) invariants of the Levi subalgebra 𝔩'
  · intro B hB
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hm5E B hB
    constructor
    · intro H
      have kP := H _ hLP
      have p01 := congrFun (congrFun kP 0) 1
      have p02 := congrFun (congrFun kP 0) 2
      have p10 := congrFun (congrFun kP 1) 0
      have p20 := congrFun (congrFun kP 2) 0
      simp only [Fin.reduceFinMk, mat4Bracket, mat4Sub, mat4Mul, sum4, mat4Zero, hS, hαP, hA, hM,
          hZ]
        at p01 p02 p10 p20
      have b1 : B 0 1 = 0 := by linear_combination p01
      have b2 : B 0 2 = 0 := by linear_combination p02
      have b3 : B 1 0 = 0 := by linear_combination -p10
      have b4 : B 2 0 = 0 := by linear_combination -p20
      have g13 : B 1 3 = -0 := by rw [f4, b2]
      have g23 : B 2 3 = 0 := by rw [f7, b1]
      have g31 : B 3 1 = -0 := by rw [f9, b4]
      have g32 : B 3 2 = 0 := by rw [f10, b3]
      refine ⟨B 0 0, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j
      exacts [rfl, b1, b2, f1, b3, f2, f3, g13, b4, f5, f6, g23, f8, g31, g32, f11]
    · rintro ⟨c, hc⟩ X hXl
      subst hc
      obtain ⟨hXsp, z01, z02, z03, z10, z20, z30⟩ := hXl
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hspE X hXsp
      have y01 : X 0 1 = 0 := z01
      have y02 : X 0 2 = 0 := z02
      have y03 : X 0 3 = 0 := z03
      have y10 : X 1 0 = 0 := z10
      have y20 : X 2 0 = 0 := z20
      have y30 : X 3 0 = 0 := z30
      have hm5c : ∀ c : R,
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 0 0 = c ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 0 1 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 0 2 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 0 3 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 1 0 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 1 1 = -c ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 1 2 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 1 3 = -0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 2 0 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 2 1 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 2 2 = -c ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 2 3 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 3 0 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 3 1 = -0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 3 2 = 0 ∧
          m5OfCoords r (fun i => if i.val = 0 then c else r.zero) 3 3 = c :=
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hDe := hm5c c
      generalize m5OfCoords r (fun i => if i.val = 0 then c else r.zero) = D at hDe ⊢
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, mat4Bracket, mat4Sub, mat4Mul, sum4, mat4Zero, hS, hDe, e1,
            e2, e3, e4, e5, e6,
          y01, y02, y03, y10, y20, y30, hA, hM, hZ] <;> ring
  -- (2c) no invariants of the Levi subalgebra 𝔩
  · intro B hB H
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hm5E B hB
    obtain ⟨Xe, y00, y01, y02, y03, y10, y11, y12, y13, y20, y21, y22, y23, y30, y31, y32, y33⟩ :
        ∃ Y : Mat4 R, Y 0 0 = 0 ∧ Y 0 1 = 1 ∧ Y 0 2 = 0 ∧ Y 0 3 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0 ∧
          Y 1 2 = 0 ∧ Y 1 3 = 0 ∧ Y 2 0 = 0 ∧ Y 2 1 = 0 ∧ Y 2 2 = 0 ∧ Y 2 3 = -1 ∧
          Y 3 0 = 0 ∧ Y 3 1 = 0 ∧ Y 3 2 = 0 ∧ Y 3 3 = 0 :=
      ⟨fun i j => if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 2 ∧ j.val = 3 then -1 else 0,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hspXe : InSp4 r Xe := by
      unfold InSp4
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, hJ, y00, y01, y02, y03,
            y10, y11, y12, y13,
          y20, y21, y22, y23, y30, y31, y32, y33, hA, hM, hN] <;> ring
    have hLXe : InLevi r Xe := by
      unfold InLevi
      exact ⟨hspXe, y02, y03, y12, y20, y21, y30⟩
    have kα := H _ hLL
    have kP := H _ hLαP
    have kE := H _ hLXe
    have a02 := congrFun (congrFun kα 0) 2
    have a20 := congrFun (congrFun kα 2) 0
    have p01 := congrFun (congrFun kP 0) 1
    have p10 := congrFun (congrFun kP 1) 0
    have q01 := congrFun (congrFun kE 0) 1
    simp only [Fin.reduceFinMk, mat4Bracket, mat4Sub, mat4Mul, sum4, mat4Zero, hS, hαL, hαP,
      y00, y01, y02, y03, y11, y21, y31, hA, hM, hZ] at a02 a20 p01 p10 q01
    have z00 : B 0 0 = 0 := by linear_combination (-inv2) * q01 + inv2 * f2 - B 0 0 * h2'
    have z01 : B 0 1 = 0 := by linear_combination p01
    have z02 : B 0 2 = 0 := by linear_combination inv2 * a02 - B 0 2 * h2'
    have z10 : B 1 0 = 0 := by linear_combination -p10
    have z20 : B 2 0 = 0 := by linear_combination (-inv2) * a20 - B 2 0 * h2'
    have z11 : B 1 1 = 0 := by rw [f2, z00, neg_zero]
    have z13 : B 1 3 = 0 := by rw [f4, z02, neg_zero]
    have z22 : B 2 2 = 0 := by rw [f6, z00, neg_zero]
    have z23 : B 2 3 = 0 := by rw [f7, z01]
    have z31 : B 3 1 = 0 := by rw [f9, z20, neg_zero]
    have z32 : B 3 2 = 0 := by rw [f10, z10]
    have z33 : B 3 3 = 0 := by rw [f11, z00]
    funext i j
    fin_cases i <;> fin_cases j
    exacts [z00, z01, z02, f1, z10, z11, f3, z13, z20, f5, z22, z23, f8, z31, z32, z33]
  -- (3) the double cover
  · intro v w h
    refine ⟨h, ?_, ?_, ?_, ?_, ?_, hAsym v w, ?_⟩
    · funext i j
      have key : mat4Mul r (rankOneMat r v w) (rankOneMat r v w) i j =
          v i * sum4 r (fun k => r.mul (J4 r j k) (w k)) * sympPair r v w := by
        simp only [Fin.reduceFinMk, mat4Mul, sum4, rankOneMat, sympPair, hJ, hA, hM]; ring
      rw [key, h]
      exact mul_zero _
    · unfold InSp4
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, coverProjSp4, mat4Smul,
            mat4Add, rankOneMat,
          hJ, hA, hM, hN] <;> ring
    · unfold InM5 InSl4
      refine ⟨?_, ?_⟩
      · have key : mat4Trace r (coverProjM5 r inv2 v w) = inv2 * ((1 + 1) * sympPair r v w) := by
          simp only [Fin.reduceFinMk, mat4Trace, sum4, coverProjM5, mat4Smul, mat4Sub, hS,
              rankOneMat, sympPair, hJ,
            hA, hM]; ring
        rw [key, h, hZ]
        ring
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, coverProjM5, mat4Smul, mat4Sub,
              hS, rankOneMat, hJ,
            hA, hM] <;> ring
    · funext i j
      simp only [mat4Add, coverProjSp4, coverProjM5, mat4Smul, mat4Sub, hS, hA, hM]
      linear_combination (-rankOneMat r v w i j) * h2'
    · funext i j
      have key : mat4Mul r (coverProjSp4 r inv2 v w) (coverProjSp4 r inv2 v w) i j =
          inv2 * inv2 * (v i * sum4 r (fun k => r.mul (J4 r j k) (w k)) -
            w i * sum4 r (fun k => r.mul (J4 r j k) (v k))) * sympPair r v w := by
        simp only [Fin.reduceFinMk, mat4Mul, sum4, coverProjSp4, mat4Smul, mat4Add, rankOneMat,
            sympPair, hJ,
          hA, hM]; ring
      rw [key, h]
      exact mul_zero _
    · funext i j
      simp only [coverProjM5, mat4Smul, mat4Sub, hS, mat4Neg, hN, hM]; ring
  -- (3') explicit witness of the double cover
  · intro h10
    obtain ⟨v0, hv⟩ : ∃ v : Fin 4 → R, v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 :=
      ⟨fun i => if i.val = 0 then 1 else 0, rfl, rfl, rfl, rfl⟩
    obtain ⟨w0, hw⟩ : ∃ w : Fin 4 → R, w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 0 ∧ w 3 = 0 :=
      ⟨fun i => if i.val = 1 then 1 else 0, rfl, rfl, rfl, rfl⟩
    refine ⟨v0, w0, ?_, ?_, ?_, ?_, hAsym v0 w0⟩
    · simp only [Fin.reduceFinMk, sympPair, sum4, hJ, hv, hw, hA, hM, hZ]; ring
    · intro hc
      have k := congrFun (congrFun hc 0) 2
      simp only [Fin.reduceFinMk, coverProjSp4, mat4Smul, mat4Add, rankOneMat, sum4, mat4Zero,
          hJ, hv, hw, hA, hM,
        hZ] at k
      apply h10
      show (1 : R) = 0
      linear_combination -h2' - (1 + 1) * k
    · intro hc
      have k := congrFun (congrFun hc 0) 2
      simp only [Fin.reduceFinMk, coverProjM5, mat4Smul, mat4Sub, hS, rankOneMat, sum4, mat4Zero,
          hJ, hv, hw, hA,
        hM, hZ] at k
      apply h10
      show (1 : R) = 0
      linear_combination -h2' - (1 + 1) * k
    · intro hc
      have k := congrFun (congrFun hc 0) 2
      simp only [Fin.reduceFinMk, rankOneMat, sum4, hJ, hv, hw, hA, hM] at k
      apply h10
      show (1 : R) = 0
      linear_combination -k
  -- (4a) conjugates of t α'
  · intro t g gInv hg Xt
    obtain ⟨hg1, hg2, hg3⟩ := hg
    have hGH : Matrix.of g * Matrix.of gInv = 1 := by rw [← bMul, hg1, bId]
    have hHG : Matrix.of gInv * Matrix.of g = 1 := by rw [← bMul, hg2, bId]
    have hsym : (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r) * Matrix.of g = Matrix.of (J4 r) := by
      rw [← bTr, ← bMul, ← bMul, hg3]
    have GtJ : (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r) = Matrix.of (J4 r) * Matrix.of gInv := by
      calc (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r)
          = (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r) * (Matrix.of g * Matrix.of gInv) := by
            rw [hGH, Matrix.mul_one]
        _ = (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r) * Matrix.of g * Matrix.of gInv :=
            (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.of (J4 r) * Matrix.of gInv := by rw [hsym]
    have HtJ : (Matrix.transpose (Matrix.of gInv)) * Matrix.of (J4 r) = Matrix.of (J4 r) * Matrix.of g := by
      calc (Matrix.transpose (Matrix.of gInv)) * Matrix.of (J4 r)
          = (Matrix.transpose (Matrix.of gInv)) * ((Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r) * Matrix.of g) := by
            rw [hsym]
        _ = (Matrix.transpose (Matrix.of g * Matrix.of gInv)) * Matrix.of (J4 r) * Matrix.of g := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = Matrix.of (J4 r) * Matrix.of g := by
            rw [hGH, Matrix.transpose_one, Matrix.one_mul]
    have hαJ : (Matrix.transpose (Matrix.of (alphaPrime r))) * Matrix.of (J4 r) =
        -(Matrix.of (J4 r) * Matrix.of (alphaPrime r)) := by
      have hs : mat4Mul r (mat4Trans (alphaPrime r)) (J4 r) =
          mat4Neg r (mat4Mul r (J4 r) (alphaPrime r)) := hspαP
      rw [← bTr, ← bMul, ← bMul, ← bNeg, hs]
    have hα3m : mat4Mul r (mat4Mul r (alphaPrime r) (alphaPrime r)) (alphaPrime r) =
        alphaPrime r := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, mat4Mul, sum4, hαP, hA,
          hM] <;> ring
    have hαtrm : mat4Trace r (mat4Mul r (alphaPrime r) (alphaPrime r)) = 1 + 1 := by
      simp only [Fin.reduceFinMk, mat4Trace, sum4, mat4Mul, hαP, hA, hM]; ring
    have hα3 : Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r) =
        Matrix.of (alphaPrime r) := by
      rw [← bMul, ← bMul, hα3m]
    have hαtr : Matrix.trace (Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r)) = 1 + 1 := by
      rw [← bMul, ← bTrace]
      exact hαtrm
    have HG' : ∀ M : Matrix (Fin 4) (Fin 4) R, Matrix.of gInv * (Matrix.of g * M) = M := by
      intro M
      rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
    have hα3' : ∀ M : Matrix (Fin 4) (Fin 4) R,
        Matrix.of (alphaPrime r) * (Matrix.of (alphaPrime r) * (Matrix.of (alphaPrime r) * M)) =
          Matrix.of (alphaPrime r) * M := by
      intro M
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hα3]
    have hXP : Matrix.of Xt =
        t • (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv)) := by
      show Matrix.of (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) = _
      rw [bMul, bMul, bSmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hPPP : Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv) *
        (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv)) *
        (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv)) =
          Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv) := by
      simp only [Matrix.mul_assoc, HG', hα3']
    have hPP : Matrix.trace (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv) *
        (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv))) = 1 + 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, HG', Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc, hHG, Matrix.mul_one, hαtr]
    have hPJ : (Matrix.transpose (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv))) * Matrix.of (J4 r) =
        -(Matrix.of (J4 r) * (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv))) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc (Matrix.transpose (Matrix.of gInv)) * (Matrix.transpose (Matrix.of (alphaPrime r))) * (Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r)
          = (Matrix.transpose (Matrix.of gInv)) * (Matrix.transpose (Matrix.of (alphaPrime r))) *
              ((Matrix.transpose (Matrix.of g)) * Matrix.of (J4 r)) := Matrix.mul_assoc _ _ _
        _ = (Matrix.transpose (Matrix.of gInv)) * ((Matrix.transpose (Matrix.of (alphaPrime r))) * Matrix.of (J4 r)) *
              Matrix.of gInv := by
            rw [GtJ]
            simp only [Matrix.mul_assoc]
        _ = -((Matrix.transpose (Matrix.of gInv)) * Matrix.of (J4 r) * Matrix.of (alphaPrime r) *
              Matrix.of gInv) := by
            rw [hαJ]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Matrix.of (J4 r) * Matrix.of g * Matrix.of (alphaPrime r) * Matrix.of gInv) := by
            rw [HtJ]
        _ = -(Matrix.of (J4 r) * (Matrix.of g * (Matrix.of (alphaPrime r) * Matrix.of gInv))) := by
            simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · show mat4Mul r (mat4Trans Xt) (J4 r) = mat4Neg r (mat4Mul r (J4 r) Xt)
      apply Matrix.of.injective
      rw [bMul, bNeg, bMul, bTr, hXP, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        hPJ, smul_neg]
    · show mat4Mul r (mat4Mul r Xt Xt) Xt = mat4Smul r (r.mul t t) Xt
      apply Matrix.of.injective
      rw [bMul, bMul, bSmul, hXP, hM]
      simp only [Matrix.smul_mul, Matrix.mul_smul, mul_smul, hPPP]
    · show mat4Trace r (mat4Mul r Xt Xt) = r.mul r.two (r.mul t t)
      rw [bTrace, bMul, hXP, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, hPP]
      show t * (t * (1 + 1)) = (1 + 1) * (t * t)
      ring
  -- (4b) the traceless square of t α' is nonzero
  · intro t ht Xt hc
    have hO : r.one = 1 := rfl
    have hId1 : mat4Id r 1 1 = 1 := rfl
    have k := congrFun (congrFun hc 1) 1
    simp only [Fin.reduceFinMk, Xt, mat4Sub, mat4Smul, mat4Mul, mat4Trace, sum4, mat4Zero,
        CommRingData.two, hId1,
      hαP, hS, hA, hM, hO, hZ] at k
    apply ht
    show t * t = 0
    linear_combination (-inv2) * k - (t * t) * h2'
  -- (4c, 4d) dual numbers
  · refine ⟨?_, ?_⟩
    · have dext : ∀ x y : DualNum R, x.re = y.re → x.du = y.du → x = y := by
        intro x y h1 h2
        cases x
        cases y
        exact congrArg₂ DualNum.mk h1 h2
      refine ⟨{
          zero := ⟨r.zero, r.zero⟩, one := ⟨r.one, r.zero⟩,
          add := fun x y => ⟨r.add x.re y.re, r.add x.du y.du⟩,
          neg := fun x => ⟨r.neg x.re, r.neg x.du⟩,
          mul := fun x y => ⟨r.mul x.re y.re, r.add (r.mul x.re y.du) (r.mul x.du y.re)⟩,
          add_assoc := fun a b c => dext _ _
            (by show a.re + b.re + c.re = a.re + (b.re + c.re); ring)
            (by show a.du + b.du + c.du = a.du + (b.du + c.du); ring),
          add_comm := fun a b => dext _ _
            (by show a.re + b.re = b.re + a.re; ring)
            (by show a.du + b.du = b.du + a.du; ring),
          zero_add := fun a => dext _ _
            (by show 0 + a.re = a.re; ring)
            (by show 0 + a.du = a.du; ring),
          add_left_neg := fun a => dext _ _
            (by show -a.re + a.re = 0; ring)
            (by show -a.du + a.du = 0; ring),
          mul_assoc := fun a b c => dext _ _
            (by show a.re * b.re * c.re = a.re * (b.re * c.re); ring)
            (by
              show a.re * b.re * c.du + (a.re * b.du + a.du * b.re) * c.re =
                a.re * (b.re * c.du + b.du * c.re) + a.du * (b.re * c.re)
              ring),
          mul_comm := fun a b => dext _ _
            (by show a.re * b.re = b.re * a.re; ring)
            (by show a.re * b.du + a.du * b.re = b.re * a.du + b.du * a.re; ring),
          one_mul := fun a => dext _ _
            (by show 1 * a.re = a.re; ring)
            (by show 1 * a.du + 0 * a.re = a.du; ring),
          left_distrib := fun a b c => dext _ _
            (by show a.re * (b.re + c.re) = a.re * b.re + a.re * c.re; ring)
            (by
              show a.re * (b.du + c.du) + a.du * (b.re + c.re) =
                a.re * b.du + a.du * b.re + (a.re * c.du + a.du * c.re)
              ring) }, ?_⟩
      unfold IsDualRing
      exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    · intro dr hdr h10
      obtain ⟨hz, _, _, _, hmul⟩ := hdr
      obtain ⟨ε, hεε, hεne⟩ : ∃ e : DualNum R, dr.mul e e = dr.zero ∧ e ≠ dr.zero := by
        refine ⟨⟨r.zero, r.one⟩, ?_, ?_⟩
        · rw [hmul, hz]
          exact congrArg₂ DualNum.mk (show (0 : R) * 0 = 0 by ring)
            (show (0 : R) * 1 + 1 * 0 = 0 by ring)
        · intro he
          exact h10 ((congrArg DualNum.du he).trans (congrArg DualNum.du hz))
      let _ : CommRing (DualNum R) := @CommRing.ofMinimalAxioms (DualNum R) ⟨dr.add⟩ ⟨dr.mul⟩
        ⟨dr.neg⟩ ⟨dr.zero⟩ ⟨dr.one⟩ dr.add_assoc dr.zero_add dr.add_left_neg dr.mul_assoc
        dr.mul_comm dr.one_mul dr.left_distrib
      have dA : ∀ a b : DualNum R, dr.add a b = a + b := fun _ _ => rfl
      have dM : ∀ a b : DualNum R, dr.mul a b = a * b := fun _ _ => rfl
      have dN : ∀ a : DualNum R, dr.neg a = -a := fun _ => rfl
      have dZ : dr.zero = 0 := rfl
      have hεε' : ε * ε = 0 := hεε
      have hεne' : ε ≠ 0 := hεne
      have dJ : J4 dr 0 0 = 0 ∧ J4 dr 0 1 = 0 ∧ J4 dr 0 2 = 0 ∧ J4 dr 0 3 = 1 ∧
          J4 dr 1 0 = 0 ∧ J4 dr 1 1 = 0 ∧ J4 dr 1 2 = 1 ∧ J4 dr 1 3 = 0 ∧
          J4 dr 2 0 = 0 ∧ J4 dr 2 1 = -1 ∧ J4 dr 2 2 = 0 ∧ J4 dr 2 3 = 0 ∧
          J4 dr 3 0 = -1 ∧ J4 dr 3 1 = 0 ∧ J4 dr 3 2 = 0 ∧ J4 dr 3 3 = 0 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨X, hX⟩ : ∃ Y : Mat4 (DualNum R), Y 0 0 = 0 ∧ Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 0 3 = 1 ∧
          Y 1 0 = ε ∧ Y 1 1 = 0 ∧ Y 1 2 = 0 ∧ Y 1 3 = 0 ∧ Y 2 0 = 0 ∧ Y 2 1 = 0 ∧ Y 2 2 = 0 ∧
          Y 2 3 = 0 ∧ Y 3 0 = 0 ∧ Y 3 1 = 0 ∧ Y 3 2 = -ε ∧ Y 3 3 = 0 :=
        ⟨fun i j => if i.val = 0 ∧ j.val = 3 then 1 else if i.val = 1 ∧ j.val = 0 then ε
          else if i.val = 3 ∧ j.val = 2 then -ε else 0,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold InSp4
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, mat4Neg, dJ, hX, dA, dM,
              dN] <;> ring
      · funext i j
        fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Zero, hX,
            dA, dM, dZ]
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · linear_combination (-1 : DualNum R) * hεε'
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
        · ring1
      · simp only [Fin.reduceFinMk, mat4Trace, sum4, mat4Mul, hX, dA, dM, dZ]; ring
      · unfold InM5 InSl4
        refine ⟨?_, ?_⟩
        · simp only [Fin.reduceFinMk, mat4Trace, sum4, mat4Mul, hX, dA, dM, dZ]; ring
        · funext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Trans, dJ, hX, dA, dM] <;> ring
      · intro hc
        have k := congrFun (congrFun hc 1) 3
        simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Zero, hX, dA, dM, dZ] at k
        exact hεne' (by linear_combination k)
      · funext i j
        fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, mat4Mul, sum4, mat4Zero, hX,
            dA, dM, dZ] <;>
          ring
