import OMAStatements.S_mo_132762
import Mathlib
open MvPolynomial
private lemma lineval {ι : Type} (f : MvPolynomial ι ℂ) (g : ι → Polynomial ℂ) (t : ℂ) :
    Polynomial.eval t (eval₂Hom Polynomial.C g f) = eval (fun i => Polynomial.eval t (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all
private lemma dense {ι : Type} (f : MvPolynomial ι ℂ) (g : ι → MvPolynomial ι ℂ) (a : ℂ) (h : ∀ x : ι → ℂ, (∀ i, x i ≠ 0) → eval (fun i => eval x (g i)) f = a) (x : ι → ℂ) : eval (fun i => eval x (g i)) f = a := by
  have E (y : ι → ℂ) : eval y (bind₁ g f) = eval (fun i => eval y (g i)) f := aeval_bind₁ y g f
  have H : bind₁ g f = C a := by
    apply funext_set (fun _ => ({0} : Set ℂ)ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl)
    intro y hy
    rw [E, eval_C]; exact h y (fun i => hy i (Set.mem_univ i))
  rw [← E, H, eval_C]
private lemma evcon {ι : Type} (f : MvPolynomial ι ℂ) {x y : ι → ℂ} (h : ∀ i, x i = y i) : eval x f = eval y f := congrArg (fun z => eval z f) (funext h)
theorem OMA.solution : type_of% @OMA.S_mo_132762.main := by
  classical
  intro n hn o
  constructor
  · intro H
    obtain ⟨f,hf⟩ := H ℂ ⊥ Ideal.isPrime_bot
    simp only [Ideal.mem_bot] at hf
    have up (S T : Set (Fin n)) (hs : o S) (hst : S ⊆ T) : o T := by
      let g (i : Fin n) : MvPolynomial (Fin n) ℂ := if i ∈ S then 0 else X i
      have eq0 := dense f g 0 (by
        intro y hy
        apply (hf _).2
        convert hs using 2
        ext i
        by_cases hi : i ∈ S <;> simp [g,hi,hy]) (fun i => if i ∈ T then 0 else 1)
      have ht := (hf _).1 eq0
      convert ht using 2
      ext i
      by_cases hi : i ∈ S
      · by_cases hj : i ∈ T
        · simp [g, hi, hj]
        · exact False.elim (hj (hst hi))
      · by_cases hj : i ∈ T <;> simp_all [g]
    by_cases he : o ∅
    · exact Or.inl (fun T => up ∅ T he (Set.empty_subset _))
    right
    refine ⟨{i | o {i}}, fun T => ⟨?_, ?_⟩⟩
    · intro ht
      by_contra hnT
      let g (i : Fin n) : MvPolynomial (Fin n) ℂ := if i ∈ T then X i else 1
      let a := eval (fun _ : Fin n => (1:ℂ)) f
      have ha : a ≠ 0 := by
        intro hh
        have := (hf _).1 hh
        simpa [he] using this
      have constant (y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0) : eval (fun i => eval y (g i)) f = a := by
        let v (i : Fin n) : ℂ := eval y (g i)
        have hv (i) : v i ≠ 0 := by by_cases hi : i ∈ T <;> simp [v,g,hi,hy]
        have step (s : Finset (Fin n)) : eval (fun i => if i ∈ s then v i else 1) f = a := by
          induction s using Finset.induction_on with
          | empty => simp [a]
          | @insert j s hj ih =>
            by_cases jT : j ∈ T
            · let l (i : Fin n) : Polynomial ℂ := if i = j then Polynomial.X else Polynomial.C (if i ∈ s then v i else 1)
              let p := eval₂Hom Polynomial.C l f
              have hp (t : ℂ) : ¬ p.IsRoot t := by
                intro hr
                have hh := (hf _).1 ((lineval f l t).symm.trans hr)
                by_cases ht0 : t = 0
                · have eqs : {i | Polynomial.eval t (l i) = 0} = {j} := by ext i; by_cases hij : i = j <;> by_cases hi : i ∈ s <;> simp [l,hij,hi,ht0,hv]
                  rw [eqs] at hh
                  exact hnT ⟨j,hh,jT⟩
                · have eqs : {i | Polynomial.eval t (l i) = 0} = ∅ := by ext i; by_cases hij : i = j <;> by_cases hi : i ∈ s <;> simp [l,hij,hi,ht0,hv]
                  rw [eqs] at hh
                  exact he hh
              have hd : p.degree = 0 := by by_contra h; obtain ⟨t,ht'⟩ := IsAlgClosed.exists_root p h; exact hp t ht'
              have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
              have eqv : Polynomial.eval (v j) p = Polynomial.eval 1 p := by rw [hc]; simp
              change Polynomial.eval _ (eval₂Hom _ _ _) = Polynomial.eval _ (eval₂Hom _ _ _) at eqv
              rw [lineval,lineval] at eqv
              refine Eq.trans (evcon f ?_) (eqv.trans ((evcon f ?_).trans ih))
              · intro i; by_cases hij : i = j <;> simp [l,hij]
              · intro i; by_cases hij : i = j <;> simp [l,hij,hj]
            · refine (evcon f ?_).trans ih
              intro i; by_cases hij : i = j <;> simp [hij,hj,v,g,jT]
        simpa [v] using step Finset.univ
      have hh := dense f g a constant (fun _ => 0)
      apply ha
      rw [← hh]
      apply (hf _).2
      convert ht using 2
      ext i; by_cases hi : i ∈ T <;> simp [g,hi]
    · rintro ⟨i,hi,hit⟩
      exact up {i} T hi (Set.singleton_subset_iff.mpr hit)
  · rintro (h|⟨S,h⟩) B _ p hp
    · exact ⟨0,fun x => by simp [h]⟩
    · refine ⟨∏ i ∈ S.toFinset, X i, fun x => ?_⟩
      simp [h, Ideal.IsPrime.prod_mem_iff, Set.Nonempty, Set.mem_inter_iff]