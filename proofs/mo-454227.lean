import OMAStatements.S_mo_454227

namespace D8Quadrature
lemma obstruction (x y a b : ℚ) (h0 : a+b=2) (h1 : a*x+b*y=0)
    (h2 : a*x^2+b*y^2=2/3) (h3 : a*x^3+b*y^3=0) : False := by
  have hs : x+y=0 := by
    linear_combination (3/2:ℚ)*h3-(3/2:ℚ)*(x+y)*h2+(3/2:ℚ)*x*y*h1
  have hy : y= -x := by linarith
  rw [hy] at h2
  have hx : x^2=1/3 := by
    linear_combination (1/2:ℚ)*h2-(1/2:ℚ)*x^2*h0
  have hq : (3*x)^2=3 := by nlinarith [hx]
  have hsq : IsSquare (3 : ℚ) := ⟨3*x,by nlinarith [hq]⟩
  have hn : IsSquare (3 : ℕ) := Rat.isSquare_natCast_iff.mp hsq
  exact (show ¬ IsSquare (3 : ℕ) from Nat.prime_three.not_isSquare) hn

lemma whole : ¬ (∀ n : ℕ,2 ≤ n → ∃ nodes weights : Fin (2*(n/2)) → ℚ,
    ∀ k : ℕ,k ≤ n → (∑ i : Fin (2*(n/2)),weights i*(nodes i)^k)=
      if Even k then (2:ℚ)/(k+1) else 0) := by
  intro h
  obtain ⟨nodes,weights,hm⟩ := h 3 (by decide)
  have hm' : ∀ k : ℕ,k ≤ 3 → (∑ i : Fin 2,weights i*(nodes i)^k)=
      if Even k then (2:ℚ)/(k+1) else 0 := hm
  have h0 := hm' 0 (by decide)
  have h1 := hm' 1 (by decide)
  have h2 := hm' 2 (by decide)
  have h3 := hm' 3 (by decide)
  norm_num [Fin.sum_univ_two] at h0 h1 h2 h3
  exact obstruction (nodes 0) (nodes 1) (weights 0) (weights 1) h0 h1 h2 h3
end D8Quadrature
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := D8Quadrature.whole
