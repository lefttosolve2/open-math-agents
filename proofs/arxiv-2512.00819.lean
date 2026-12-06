import OMAStatements.S_arxiv_2512_00819

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ q qHalf _ _ m n _ _
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [OMA.S_arxiv_2512_00819.rHat, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
  have homega : ∀ (i : Fin (m + 1)),
      (↑(OMA.S_arxiv_2512_00819.omega qHalf n ^ OMA.S_arxiv_2512_00819.twiceWeight m i) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      Matrix.diagonal fun j =>
        (↑(qHalf ^ (OMA.S_arxiv_2512_00819.twiceWeight m i *
          OMA.S_arxiv_2512_00819.twiceWeight n j)) : F) := by
    intro i
    rw [OMA.S_arxiv_2512_00819.omega, ← map_zpow, Units.coe_map]
    change Matrix.diagonalRingHom (Fin (n + 1)) F _ = _
    rw [Matrix.diagonalRingHom_apply]
    ext a b
    simp only [Matrix.diagonal_apply]
    split_ifs with hab
    · have hunit : Units.map (Pi.evalRingHom (fun _ : Fin (n + 1) => F) a).toMonoidHom
          (OMA.S_arxiv_2512_00819.diagonalWeights qHalf n) =
          qHalf ^ OMA.S_arxiv_2512_00819.twiceWeight n a := by
        ext
        rfl
      have hval : (↑(OMA.S_arxiv_2512_00819.diagonalWeights qHalf n ^
          OMA.S_arxiv_2512_00819.twiceWeight m i) : Fin (n + 1) → F) a =
          (↑(qHalf ^ (OMA.S_arxiv_2512_00819.twiceWeight m i *
            OMA.S_arxiv_2512_00819.twiceWeight n a)) : F) := by
        change (↑(Units.map (Pi.evalRingHom (fun _ : Fin (n + 1) => F) a).toMonoidHom
          (OMA.S_arxiv_2512_00819.diagonalWeights qHalf n ^
            OMA.S_arxiv_2512_00819.twiceWeight m i)) : F) = _
        rw [map_zpow, hunit, ← zpow_mul, mul_comm]
      subst hab
      exact hval
    · rfl
  rw [homega i₁, Matrix.diagonal_apply]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
