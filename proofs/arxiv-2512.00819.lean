import OMAStatements.S_arxiv_2512_00819
import Mathlib

/-!
Both sides are diagonal. The integer power of omega is the diagonal matrix of the integer
powers of its entries: omega is the image of the unit diagonalWeights under the diagonal
ring hom, and the entries of a power of diagonalWeights are computed through the
evaluation maps. Comparing entries then reduces to (q^b)^a = q^(a*b).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ q qHalf _ _ m n _ _
  have hpow : ∀ a b : ℤ, (qHalf ^ b) ^ a = qHalf ^ (a * b) := by
    intro a b
    rw [← zpow_mul, mul_comm]
  have key : ∀ z : ℤ, ((OMA.S_arxiv_2512_00819.omega qHalf n ^ z :
      (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      Matrix.diagonal fun i => (((qHalf ^ (z * OMA.S_arxiv_2512_00819.twiceWeight n i) : Fˣ)) : F) := by
    intro z
    have h1 : ∀ i, (((OMA.S_arxiv_2512_00819.diagonalWeights qHalf n) ^ z :
        (Fin (n + 1) → F)ˣ) : Fin (n + 1) → F) i =
        (((qHalf ^ OMA.S_arxiv_2512_00819.twiceWeight n i) ^ z : Fˣ) : F) := by
      intro i
      have e : Units.map (Pi.evalMonoidHom (fun _ : Fin (n + 1) => F) i)
          (OMA.S_arxiv_2512_00819.diagonalWeights qHalf n) =
          qHalf ^ OMA.S_arxiv_2512_00819.twiceWeight n i := Units.ext rfl
      have h := congrArg Units.val (map_zpow (Units.map (Pi.evalMonoidHom (fun _ : Fin (n + 1) => F) i))
        (OMA.S_arxiv_2512_00819.diagonalWeights qHalf n) z)
      rw [e] at h
      exact h
    rw [OMA.S_arxiv_2512_00819.omega, ← map_zpow]
    show Matrix.diagonal (((OMA.S_arxiv_2512_00819.diagonalWeights qHalf n) ^ z :
        (Fin (n + 1) → F)ˣ) : Fin (n + 1) → F) = _
    congr 1
    funext i
    rw [h1 i, hpow]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [OMA.S_arxiv_2512_00819.rHat, Matrix.diagonal_apply, Matrix.blockDiagonal_apply, key,
    Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
