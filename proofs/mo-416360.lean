import OMAStatements.S_mo_416360

open OMA.S_mo_416360 Set
namespace OMA.X_mo_416360
private def level {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (r : ℝ) :=
  {z : Point n | ‖MvPolynomial.eval z p‖ < r}
private theorem levels {n : ℕ} {I : Type*} [Finite I] (p : I → MvPolynomial (Fin n) ℂ)
    (r : I → ℝ) : RungeStein (⋂ i, level (p i) (r i)) := by
  refine ⟨isOpen_iInter_of_finite (fun i => isOpen_lt (p i).continuous_eval.norm continuous_const),?_⟩
  intro A hA hc z hz
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have he := hz 0 (-1) (by simp)
    norm_num at he
  · apply Set.mem_iInter.mpr
    intro i
    obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn hne (p i).continuous_eval.norm.continuousOn
    exact (hz (p i) _ (fun x hx => hm hx)).trans_lt (Set.mem_iInter.mp (hA hy) i)
end OMA.X_mo_416360
open OMA.X_mo_416360
theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  classical
  intro n K hK
  constructor
  · intro h V hV hKV
    obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_lt
    let B := Metric.closedBall (0 : Point n) R \ V
    have hB : IsCompact B := (isCompact_closedBall _ _).diff hV
    have sep (y : B) : ∃ (p : MvPolynomial (Fin n) ℂ) (t : ℝ),
        (∀ k ∈ K, ‖MvPolynomial.eval k p‖ < t) ∧ t < ‖MvPolynomial.eval y.val p‖ := by
      have hy : y.val ∉ hull K := by rw [h]; exact fun hy => y.property.2 (hKV hy)
      change ¬ ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
        (∀ k ∈ K, ‖MvPolynomial.eval k p‖ ≤ r) → ‖MvPolynomial.eval y.val p‖ ≤ r at hy
      push_neg at hy
      obtain ⟨p,r,hkr,hr⟩ := hy
      obtain ⟨t,ht,ht'⟩ := exists_between hr
      exact ⟨p,t,fun k hk => (hkr k hk).trans_lt ht, ht'⟩
    choose p t hKt ht using sep
    let O (y : B) := {z : Point n | t y < ‖MvPolynomial.eval z (p y)‖}
    have hO (y : B) : IsOpen (O y) := isOpen_lt continuous_const (p y).continuous_eval.norm
    have cv : B ⊆ ⋃ y, O y := fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩,ht _⟩
    obtain ⟨s,hs⟩ := hB.elim_finite_subcover O hO cv
    let q : Fin n ⊕ ↥s → MvPolynomial (Fin n) ℂ := Sum.elim MvPolynomial.X (fun y => p y.val)
    let u : Fin n ⊕ ↥s → ℝ := Sum.elim (fun _ => R) (fun y => t y.val)
    refine ⟨⋂ i, level (q i) (u i), levels _ _, ?_, ?_⟩
    · intro z hz
      apply Set.mem_iInter.mpr
      rintro (i | y)
      · change ‖MvPolynomial.eval z (MvPolynomial.X i)‖ < R
        simpa using (pi_norm_lt_iff hR).mp (hbound z hz) i
      · exact hKt _ _ hz
    · intro z hz
      by_contra hV'
      have hn : ‖z‖ < R := (pi_norm_lt_iff hR).mpr fun i => by
        have hi := Set.mem_iInter.mp hz (.inl i)
        simpa [q,u,level] using hi
      have hzB : z ∈ B := ⟨by simpa [Metric.mem_closedBall] using hn.le,hV'⟩
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs hzB)
      obtain ⟨hys,ho⟩ := Set.mem_iUnion.mp hy
      have hlt : ‖MvPolynomial.eval z (p y)‖ < t y := Set.mem_iInter.mp hz (.inr ⟨y,hys⟩)
      exact (not_lt_of_ge hlt.le) ho
  · intro hn
    apply Set.Subset.antisymm _ (fun x hx p r h => h x hx)
    intro x hx
    by_contra h
    obtain ⟨U,hU,hKU,hsub⟩ := hn ({x}ᶜ) isClosed_singleton.isOpen_compl
      (fun y hy he => h ((Set.mem_singleton_iff.mp he) ▸ hy))
    exact hsub (hU.2 K hKU hK hx) rfl
