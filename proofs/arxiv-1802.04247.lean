import OMAStatements.S_arxiv_1802_04247

open OMA.S_arxiv_1802_04247

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04247.main := by
  intro R _ _ _ _ n hn f hdet
  by_contra! h
  let φ := IsLocalRing.residue R
  have hpoly (i : Fin n) : MvPolynomial.map φ (f i) = 0 := by
    apply MvPolynomial.funext
    intro x
    simpa using h x i
  let ψ := MvPolynomial.map (σ := Fin n) φ
  have hzero : ψ.mapMatrix (jacobian f) = 0 := by
    apply Matrix.ext
    intro i j
    change ψ (MvPolynomial.pderiv j (f i)) = 0
    rw [← MvPolynomial.pderiv_map, hpoly]
    simp
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he := (ψ.map_det (jacobian f)).symm
  rw [hzero, hdet, map_one, Matrix.det_zero] at he
  exact zero_ne_one he
