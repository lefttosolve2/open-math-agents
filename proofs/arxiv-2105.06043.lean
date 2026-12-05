import OMAStatements.S_arxiv_2105_06043

open Finset

namespace OMA.P_arxiv_2105_06043

variable {S Λ : Type*} [Fintype S] [DecidableEq S] [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq S] in
lemma sum_w (ν : S → ℝ) (hsum : ∑ s, ν s = 1) : ∑ ζ : Λ → S, ∏ x, ν (ζ x) = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Λ => (univ : Finset S)) (fun _ s => ν s)).symm
  simpa [hsum] using this

lemma condExp_eq (ν : S → ℝ) (hsum : ∑ s, ν s = 1) (A : Finset Λ) (f : (Λ → S) → ℝ)
    (η : Λ → S) : OMA.S_arxiv_2105_06043.condExp ν A f η =
      ∑ ζ : Λ → S, f (A.piecewise η ζ) * ∏ x, ν (ζ x) := by
  unfold OMA.S_arxiv_2105_06043.condExp
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x)) (g := fun ζ => A.piecewise η ζ)
    (by intro ζ _; simp only [mem_filter, mem_univ, true_and]; intro x hx; simp [hx])]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  simp only [mem_filter, mem_univ, true_and] at hξ
  have hset : univ.filter (fun ζ : Λ → S => A.piecewise η ζ = ξ) =
      Fintype.piFinset (fun x => if x ∈ A then (univ : Finset S) else {ξ x}) := by
    ext ζ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx, hξ x hx]
    · simp [hx, eq_comm]
  have hfx : ∀ ζ ∈ univ.filter (fun ζ : Λ → S => A.piecewise η ζ = ξ),
      f (A.piecewise η ζ) * ∏ x, ν (ζ x) = f ξ * ∏ x, ν (ζ x) := by
    intro ζ hζ
    simp only [mem_filter, mem_univ, true_and] at hζ
    rw [hζ]
  rw [Finset.sum_congr rfl hfx, ← Finset.mul_sum, hset,
    ← Finset.prod_univ_sum (fun x => if x ∈ A then (univ : Finset S) else {ξ x}) (fun _ s => ν s)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun x => x ∈ A)]
  have h1 : ∏ x ∈ univ.filter (fun x => x ∈ A),
      ∑ s ∈ (if x ∈ A then (univ : Finset S) else {ξ x}), ν s = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    simp [hx, hsum]
  rw [h1, one_mul]
  have hc : univ.filter (fun x => x ∉ A) = Aᶜ := by ext x; simp
  rw [hc]
  refine Finset.prod_congr rfl fun x hx => ?_
  simp only [mem_compl] at hx
  simp [hx]

end OMA.P_arxiv_2105_06043

open OMA.P_arxiv_2105_06043 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν _ hsum A B f
  funext η
  simp_rw [condExp_eq ν hsum]
  set w : (Λ → S) → ℝ := fun ζ => ∏ x, ν (ζ x) with hw
  have hwB : ∀ ζ ζ' : Λ → S, w (B.piecewise ζ ζ') * w (B.piecewise ζ' ζ) = w ζ * w ζ' := by
    intro ζ ζ'
    simp only [hw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B <;> simp [Finset.piecewise, hx, mul_comm]
  have hpw : ∀ ζ ζ' : Λ → S, B.piecewise (A.piecewise η ζ) ζ' =
      (A ∩ B).piecewise η (B.piecewise ζ ζ') := by
    intro ζ ζ'
    funext x
    by_cases hb : x ∈ B <;> by_cases ha : x ∈ A <;> simp [Finset.piecewise, ha, hb]
  let F : (Λ → S) → ℝ := fun a => f ((A ∩ B).piecewise η a)
  let e : (Λ → S) × (Λ → S) ≃ (Λ → S) × (Λ → S) :=
    Function.Involutive.toPerm (fun p => (B.piecewise p.1 p.2, B.piecewise p.2 p.1)) (by
      intro p
      ext x <;> by_cases hx : x ∈ B <;> simp [Finset.piecewise, hx])
  have key : ∑ p : (Λ → S) × (Λ → S), F (e p).1 * (w (e p).1 * w (e p).2) =
      ∑ p : (Λ → S) × (Λ → S), F p.1 * (w p.1 * w p.2) :=
    Equiv.sum_comp e (fun p => F p.1 * (w p.1 * w p.2))
  have lhs : ∑ ζ : Λ → S, (∑ ζ' : Λ → S, f (B.piecewise (A.piecewise η ζ) ζ') * w ζ') * w ζ =
      ∑ p : (Λ → S) × (Λ → S), F (e p).1 * (w (e p).1 * w (e p).2) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ' _ => ?_
    show _ = F (B.piecewise ζ ζ') * (w (B.piecewise ζ ζ') * w (B.piecewise ζ' ζ))
    simp only [F]
    rw [hwB, hpw]
    ring
  have rhs : ∑ p : (Λ → S) × (Λ → S), F p.1 * (w p.1 * w p.2) =
      ∑ a : Λ → S, F a * w a := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hw1 : ∑ y, w y = 1 := sum_w ν hsum
    simp only
    rw [← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
  exact lhs.trans (key.trans rhs)
