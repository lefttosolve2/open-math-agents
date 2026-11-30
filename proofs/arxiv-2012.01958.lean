import OMAStatements.S_arxiv_2012_01958

-- Proof (Doğa Özden and Claude) of Theorem 3.1 of arXiv:2012.01958, following the paper:
-- the diagonal action scales the monomial `x^s` by `e^{Σ w_i s_i}`, so a polynomial is invariant
-- iff every monomial in its support is; an invariant monomial of degree `t·d` splits off an
-- invariant monomial of degree `d` by the Erdős–Ginzburg–Ziv theorem, and induction on `t` ends.

namespace OMA.P2012_01958

open OMA.S_arxiv_2012_01958 MvPolynomial Finset

variable {k : Type} [Field k] {n : ℕ}

theorem diagAct_monomial (e : k) (w : Fin (n + 1) → ℕ) (u : Fin (n + 1) →₀ ℕ) (a : k) :
    diagAct e w (monomial u a) = monomial u (a * e ^ (∑ i, w i * u i)) := by
  have hm : ∀ (c : k), monomial u c = C c * ∏ i, X i ^ u i := by
    intro c
    rw [monomial_eq, Finsupp.prod_fintype]
    intro i; simp
  rw [hm, hm, diagAct, map_mul, aeval_C, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [map_prod, map_pow, aeval_X, mul_pow]
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => (pow_mul _ _ _).symm

theorem coeff_diagAct (e : k) (w : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) k)
    (s : Fin (n + 1) →₀ ℕ) :
    coeff s (diagAct e w p) = coeff s p * e ^ (∑ i, w i * s i) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [diagAct_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]

theorem main_proof (k : Type) [Field k] (n d : ℕ) (e : k) (α : Fin (n + 1) → ℕ)
    (hn : 2 ≤ n) (hnd : n < d) (he : IsPrimitiveRoot e d) :
    {p : MvPolynomial (Fin (n + 1)) k | diagAct e α p = p ∧ diagAct e (fun _ => 1) p = p} =
      (Algebra.adjoin k
        {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
          m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} :
        Set (MvPolynomial (Fin (n + 1)) k)) := by
  classical
  set G := {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
    m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} with hG
  have hd : 0 < d := by omega
  -- an invariant monomial of degree `d` is a generator
  have hgen : ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ Algebra.adjoin k G := by
    intro s hs hα
    apply Algebra.subset_adjoin
    refine ⟨s, rfl, hs, ?_⟩
    rw [diagAct_monomial, (he.pow_eq_one_iff_dvd _).2 hα, one_mul]
  -- every invariant monomial of degree `t·d` lies in the subalgebra (Erdős–Ginzburg–Ziv)
  have key : ∀ t : ℕ, ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = t * d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ Algebra.adjoin k G := by
    intro t
    induction t with
    | zero =>
      intro s hs _
      have h0 : ∀ i, s i = 0 := by simpa using hs
      have : s = 0 := by
        ext i
        simp [h0 i]
      subst this
      simpa using (Algebra.adjoin k G).one_mem
    | succ t ih =>
      intro s hs hα
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht; exact hgen s (by simpa using hs) hα
      -- the multiset in which `α_i` is repeated `s_i` times
      let S : Finset (Σ _ : Fin (n + 1), ℕ) := univ.sigma fun i => range (s i)
      have hS : #S = (t + 1) * d := by simp [S, hs]
      obtain ⟨T, hTS, hT, hdvd⟩ := Int.erdos_ginzburg_ziv (n := d) (s := S)
        (fun x => (α x.1 : ℤ)) (by
          rw [hS]; have : 2 * d ≤ (t + 1) * d := Nat.mul_le_mul_right d (by omega); omega)
      let b : Fin (n + 1) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun i => #(T.filter fun x => x.1 = i)
      have hb : ∀ i, b i = #(T.filter fun x => x.1 = i) := fun i => rfl
      have hbs : b ≤ s := by
        intro i
        rw [hb]
        calc #(T.filter fun x => x.1 = i) ≤ #(range (s i)) := by
              apply card_le_card_of_injOn (fun x => x.2)
              · intro x hx
                have hx' := mem_filter.1 hx
                have := hTS hx'.1
                simp only [S, mem_sigma, mem_univ, true_and] at this
                simpa [hx'.2] using this
              · intro x hx y hy hxy
                have hx' := (mem_filter.1 hx).2
                have hy' := (mem_filter.1 hy).2
                exact Sigma.ext (hx'.trans hy'.symm) (heq_of_eq hxy)
          _ = s i := card_range _
      have hbsum : ∑ i, b i = d := by
        rw [← hT, card_eq_sum_card_fiberwise (f := fun x => x.1) (t := univ)
          (fun _ _ => mem_univ _)]
        exact sum_congr rfl fun i _ => hb i
      have hbα : ∑ x ∈ T, α x.1 = ∑ i, α i * b i := by
        rw [← sum_fiberwise_of_maps_to (s := T) (t := univ)
          (g := fun x : (Σ _ : Fin (n + 1), ℕ) => x.1) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl (g := fun _ => α i) (fun x hx => congrArg α (mem_filter.1 hx).2),
          sum_const, smul_eq_mul, hb, mul_comm]
      have hbd : d ∣ ∑ i, α i * b i := by
        rw [← hbα]
        exact_mod_cast hdvd
      have hsplit : ∀ i, s i = b i + (s - b) i := fun i => by
        rw [Finsupp.tsub_apply]; have := hbs i; omega
      have hrest : ∑ i, (s - b) i = t * d := by
        have : ∑ i, s i = ∑ i, b i + ∑ i, (s - b) i := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => hsplit i
        rw [hs, hbsum] at this
        nlinarith
      have hrestα : d ∣ ∑ i, α i * (s - b) i := by
        have : ∑ i, α i * s i = ∑ i, α i * b i + ∑ i, α i * (s - b) i := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [hsplit i, mul_add]
        rw [this] at hα
        exact (Nat.dvd_add_right hbd).1 hα
      have hs' : s = b + (s - b) := by
        ext i; exact hsplit i
      rw [hs', ← one_mul (1 : k), ← monomial_mul]
      exact Subalgebra.mul_mem _ (hgen b hbsum hbd) (ih _ hrest hrestα)
  ext p
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun s hs => ?_
    have hc : coeff s p ≠ 0 := mem_support_iff.1 hs
    have e1 : e ^ (∑ i, α i * s i) = 1 := by
      have := coeff_diagAct e α p s
      rw [h1] at this
      exact (mul_eq_left₀ hc).1 this.symm
    have e2 : e ^ (∑ i, 1 * s i) = 1 := by
      have := coeff_diagAct e (fun _ => 1) p s
      rw [h2] at this
      exact (mul_eq_left₀ hc).1 this.symm
    rw [he.pow_eq_one_iff_dvd] at e1 e2
    simp only [one_mul] at e2
    obtain ⟨t, ht⟩ := e2
    have hm := key t s (by rw [ht]; ring) e1
    have : monomial s (coeff s p) = coeff s p • monomial s (1 : k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Subalgebra.smul_mem _ hm _
  · intro hp
    have hle : Algebra.adjoin k G ≤
        AlgHom.equalizer (diagAct e α) (AlgHom.id k _) ⊓
          AlgHom.equalizer (diagAct e (fun _ => 1)) (AlgHom.id k _) := by
      rw [Algebra.adjoin_le_iff]
      rintro m ⟨s, rfl, hs, hfix⟩
      refine ⟨hfix, ?_⟩
      show diagAct e (fun _ => 1) (monomial s 1) = monomial s 1
      rw [diagAct_monomial]
      simp [hs, he.pow_eq_one]
    have := hle hp
    exact ⟨this.1, this.2⟩

end OMA.P2012_01958

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main :=
  fun k _ n d e α hn hnd he _ _ _ => OMA.P2012_01958.main_proof k n d e α hn hnd he
