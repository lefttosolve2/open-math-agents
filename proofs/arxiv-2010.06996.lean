import OMAStatements.S_arxiv_2010_06996

theorem OMA.X_arxiv_2010_06996.c2 {G : Type*} [CommGroup G] (x y z : G) :
    x / y = x * z / (z * y) := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

theorem OMA.X_arxiv_2010_06996.cm1 {G : Type*} [CommGroup G] (x y : G) : x / y = y⁻¹ * x := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_inv]
  abel

theorem OMA.X_arxiv_2010_06996.cm2 {G : Type*} [CommGroup G] (x y z : G) :
    x / y = z⁻¹ * y⁻¹ / (x⁻¹ * z⁻¹) := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_inv]
  abel

theorem OMA.X_arxiv_2010_06996.cm3 {G : Type*} [CommGroup G] (x y u v : G) :
    x / y = u ^ (-1 : ℤ) * (v ^ (-1 : ℤ) * y ^ (-1 : ℤ)) /
      (u ^ (-1 : ℤ) * (v ^ (-1 : ℤ) * x ^ (-1 : ℤ))) := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_zpow]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996.main := by
  intro n i C r q a hCi hr hC hr1 hq
  funext j
  simp only [OMA.S_arxiv_2010_06996.rootMonomial]
  congr 1
  have hcases : C j = 2 ∨ C j = 0 ∨ C j = -1 ∨ C j = -2 ∨ C j = -3 := by
    by_cases hj : j = i
    · subst hj; exact Or.inl hCi
    · rcases hC j hj with h | h | h | h <;> simp [h]
  rcases hcases with h | h | h | h | h
  · simp only [OMA.S_arxiv_2010_06996.cartanDrinfeld, h, if_true]
    rw [show -(r * 2) = -r - r by ring, show r * 2 = r + r by ring, show -r + r = 0 by ring,
      sub_self]
    exact OMA.X_arxiv_2010_06996.c2 _ _ _
  · simp only [OMA.S_arxiv_2010_06996.cartanDrinfeld, h]
    norm_num
  · simp only [OMA.S_arxiv_2010_06996.cartanDrinfeld, h]
    norm_num
    exact OMA.X_arxiv_2010_06996.cm1 _ _
  · have r1 := hr1 j (Or.inl h)
    subst r1
    simp only [OMA.S_arxiv_2010_06996.cartanDrinfeld, h]
    norm_num
    exact OMA.X_arxiv_2010_06996.cm2 _ _ _
  · have r1 := hr1 j (Or.inr h)
    subst r1
    simp only [OMA.S_arxiv_2010_06996.cartanDrinfeld, h]
    norm_num
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_zpow, ofMul_inv]
    abel
