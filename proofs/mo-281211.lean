import OMAStatements.S_mo_281211
import Mathlib
open OMA.S_mo_281211 MvPolynomial
private lemma w (n : ℕ) : weights (fun i => i.val) n = Finset.range (3*n+1) := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    ext j
    simp only [weights, ih, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · omega
    · intro hj
      refine ⟨min j (3*n), by omega, ⟨j-min j (3*n), by omega⟩, ?_⟩
      simp

theorem OMA.solution : type_of% @OMA.S_mo_281211.main := by
  let F : R := X 0 ^ 2 * X 3 - X 1 ^ 3
  refine ⟨3,F,fun x _ => x^3,fun i => i.val,by decide,?_,?_,?_,?_,rfl,?_,?_,?_⟩
  · exact (((isHomogeneous_X ℂ (0 : Fin 4)).pow 2).mul (isHomogeneous_X ℂ 3)).sub ((isHomogeneous_X ℂ 1).pow 3)
  · aesop
  · refine ⟨![0,1,0,0],rfl,?_⟩; norm_num [F]
  · refine ⟨![0,0,1,0],?_,?_,?_⟩
    · simp
    · aesop
    · aesop
  · intro t; simp [F, pt]
  · intro n; simp [w]
  · intro c hc
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    norm_num [Fin.sum_univ_four,pt] at h0 h1 h2 h3
    funext i; fin_cases i <;> simp
    · omega
    · grind
    · grind
    · grind
