import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1

-- Step Erdos101.erdos_101.R6.H2.R2.H1.R1.H2: sampling bound for evaluation functionals.
-- If at least eta |Q|^k of the k-tuples of sample points (k = (d+1)^2) lie on the zero set of some
-- nonzero polynomial of degree at most d, then one nonzero polynomial of degree at most d vanishes at
-- f q for at least (eta / k) |Q| of the points q of Q.
--
-- Proof. Suppose every nonzero polynomial of degree <= d vanishes at fewer than c = (eta / k) |Q|
-- of the points. For a tuple s and a step i let K_i(s) be the polynomials of degree <= d vanishing at
-- the first i sample points. Call s stuck at i when K_i(s) is nonzero and every member of K_i(s)
-- vanishes at the i-th sample point.
--   * A bad tuple is stuck at some step: otherwise each step i supplies a polynomial vanishing at the
--     earlier points but not at the i-th one; these k polynomials together with the common vanishing
--     polynomial are triangular, hence linearly independent (tri_linInd), but at most (d+1)^2 = k
--     polynomials of degree <= d in two variables are independent (card_le_of_linInd).
--   * Fix the coordinates other than i. If some tuple with these coordinates is stuck at i, pick a
--     nonzero polynomial of K_i; every stuck tuple with the same other coordinates has its i-th point
--     on the zero set of that polynomial, so there are fewer than c of them (fiber_bound).
-- Summing over the |Q|^(k-1) choices of the other coordinates and the k steps, fewer than
-- k * c * |Q|^(k-1) = eta |Q|^k tuples are bad, against the hypothesis.

namespace OMAW1Samp

open MvPolynomial
open scoped Classical

lemma card_le_of_linInd {ι : Type} [Fintype ι] (d : ℕ) (v : ι → MvPolynomial (Fin 2) ℝ)
    (hv : LinearIndependent ℝ v) (hd : ∀ i, (v i).totalDegree ≤ d) :
    Fintype.card ι ≤ (d + 1) ^ 2 := by
  let e : Fin (d + 1) × Fin (d + 1) → (Fin 2 →₀ ℕ) :=
    fun ab => Finsupp.single 0 (ab.1 : ℕ) + Finsupp.single 1 (ab.2 : ℕ)
  let Φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (Fin (d + 1) × Fin (d + 1) → ℝ) :=
    LinearMap.pi (fun ab => MvPolynomial.lcoeff ℝ (e ab))
  have hspan : Submodule.span ℝ (Set.range v) ≤ restrictTotalDegree (Fin 2) ℝ d := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr (hd i)
  have hdisj : Disjoint (Submodule.span ℝ (Set.range v)) (LinearMap.ker Φ) := by
    rw [Submodule.disjoint_def]
    intro P hP hker
    have hPd : P.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp (hspan hP)
    have hcoef : ∀ ab, coeff (e ab) P = 0 := by
      intro ab
      have h := congrFun (LinearMap.mem_ker.mp hker) ab
      simpa [Φ, MvPolynomial.lcoeff] using h
    ext n
    rw [coeff_zero]
    by_contra hne
    have hmem : n ∈ P.support := mem_support_iff.mpr hne
    have hle := le_totalDegree hmem
    have hsum : (n.sum fun _ e => e) = n 0 + n 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [hsum] at hle
    have hn : n = e (⟨n 0, by omega⟩, ⟨n 1, by omega⟩) := by
      ext j
      fin_cases j <;> simp [e]
    have h0 : coeff n P = 0 := by
      rw [hn]
      exact hcoef _
    exact hne h0
  have hli := hv.map hdisj
  have hc := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hc
  calc Fintype.card ι ≤ (d + 1) * (d + 1) := hc
    _ = (d + 1) ^ 2 := by ring

lemma tri_linInd {k : ℕ} (x : Fin k → (Fin 2 → ℝ)) (P : Fin k → MvPolynomial (Fin 2) ℝ)
    (Pstar : MvPolynomial (Fin 2) ℝ) (hstar : Pstar ≠ 0)
    (hs : ∀ i, eval (x i) Pstar = 0)
    (hlow : ∀ i j : Fin k, i < j → eval (x i) (P j) = 0)
    (hdiag : ∀ i, eval (x i) (P i) ≠ 0) :
    LinearIndependent ℝ (fun o : Option (Fin k) => o.elim Pstar P) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  have hg' : g none • Pstar + ∑ i, g (some i) • P i = 0 := hg
  have hev : ∀ i : Fin k, ∑ j, g (some j) * eval (x i) (P j) = 0 := by
    intro i
    have h := congrArg (eval (x i)) hg'
    rw [map_add, smul_eval, hs i, mul_zero, zero_add, map_sum, map_zero] at h
    calc ∑ j, g (some j) * eval (x i) (P j) = ∑ j, eval (x i) (g (some j) • P j) :=
          Finset.sum_congr rfl (fun j _ => (smul_eval _ _ _).symm)
      _ = 0 := h
  have key : ∀ n : ℕ, ∀ i : Fin k, (i : ℕ) < n → g (some i) = 0 := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      by_cases hlt : (i : ℕ) < n
      · exact ih i hlt
      · have h := hev i
        rw [Finset.sum_eq_single i] at h
        · exact (mul_eq_zero.mp h).resolve_right (hdiag i)
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with hj | hj
          · rw [ih j (by have := Fin.lt_def.mp hj; omega), zero_mul]
          · rw [hlow i j hj, mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ i) h'
  have hsome : ∀ i : Fin k, g (some i) = 0 := fun i => key ((i : ℕ) + 1) i (Nat.lt_succ_self _)
  have hnone : g none = 0 := by
    have h0 : ∑ i, g (some i) • P i = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hsome i, zero_smul])
    rw [h0, add_zero] at hg'
    exact (smul_eq_zero.mp hg').resolve_right hstar
  intro o
  cases o with
  | none => exact hnone
  | some i => exact hsome i

lemma fiber_bound {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {k : ℕ} (i : Fin k)
    (B : Finset (Fin k → α)) (c : ℝ) (hc : 0 < c)
    (h : ∀ s0 ∈ B, ((B.filter (fun s => ∀ j, j ≠ i → s j = s0 j)).card : ℝ) < c) :
    (B.card : ℝ) < c * (Fintype.card ({j : Fin k // j ≠ i} → α) : ℝ) := by
  let r : (Fin k → α) → ({j : Fin k // j ≠ i} → α) := fun s j => s j.1
  have hsum : B.card = ∑ b ∈ (Finset.univ : Finset ({j : Fin k // j ≠ i} → α)),
      (B.filter (fun s => r s = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun s _ => Finset.mem_univ _)
  rw [hsum, Nat.cast_sum]
  have hlt : ∀ b ∈ (Finset.univ : Finset ({j : Fin k // j ≠ i} → α)),
      ((B.filter (fun s => r s = b)).card : ℝ) < c := by
    intro b _
    by_cases hne : (B.filter (fun s => r s = b)).Nonempty
    · obtain ⟨s0, hs0⟩ := hne
      rw [Finset.mem_filter] at hs0
      have hsub : B.filter (fun s => r s = b) ⊆ B.filter (fun s => ∀ j, j ≠ i → s j = s0 j) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨hs.1, fun j hj => ?_⟩
        exact congrFun (hs.2.trans hs0.2.symm) ⟨j, hj⟩
      have hle : ((B.filter (fun s => r s = b)).card : ℝ) ≤
          ((B.filter (fun s => ∀ j, j ≠ i → s j = s0 j)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact lt_of_le_of_lt hle (h s0 hs0.1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      exact hc
  calc ∑ b ∈ (Finset.univ : Finset ({j : Fin k // j ≠ i} → α)),
        ((B.filter (fun s => r s = b)).card : ℝ)
      < ∑ _b ∈ (Finset.univ : Finset ({j : Fin k // j ≠ i} → α)), c :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
    _ = c * (Fintype.card ({j : Fin k // j ≠ i} → α) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma card_split {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (i : Fin k) :
    Fintype.card ({j : Fin k // j ≠ i} → α) * Fintype.card α = Fintype.card α ^ k := by
  have h := Fintype.card_congr (Equiv.funSplitAt i α)
  have h1 : Fintype.card (Fin k → α) = Fintype.card α ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.card_prod] at h
  rw [mul_comm, ← h, h1]

theorem samp (d k : ℕ) (hk : k = (d + 1) ^ 2) (η : ℝ) (hη : 0 < η)
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hyp : η * (Q.card : ℝ) ^ k ≤
      ((Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)).card : ℝ)) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (η / (k : ℝ)) * (Q.card : ℝ) ≤
        ((Q.filter (fun q => eval (fun j => f q j) P = 0)).card : ℝ) := by
  by_contra hcon
  have hsmall : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ d →
      ((Q.filter (fun q => eval (fun j => f q j) P = 0)).card : ℝ) <
        (η / (k : ℝ)) * (Q.card : ℝ) :=
    fun P h1 h2 => not_le.mp (fun h => hcon ⟨P, h1, h2, h⟩)
  have kpos : 0 < k := by rw [hk]; positivity
  have kpos' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast kpos
  have hc0 : 0 < (η / (k : ℝ)) * (Q.card : ℝ) :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (hsmall 1 one_ne_zero (by rw [totalDegree_one]; exact Nat.zero_le _))
  have hQpos : 0 < Q.card := by
    rcases Nat.eq_zero_or_pos Q.card with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hc0
      exact absurd hc0 (lt_irrefl _)
    · exact h
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQpos
  have : Nonempty ↥Q := ⟨⟨q0, hq0⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, kpos⟩⟩
  -- the steps at which the kernel does not shrink
  let B : Fin k → Finset (Fin k → ↥Q) := fun i => Finset.univ.filter (fun s =>
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (∀ j, j < i → eval (fun t => f (s j) t) P = 0) ∧
      ∀ P' : MvPolynomial (Fin 2) ℝ, P'.totalDegree ≤ d →
        (∀ j, j < i → eval (fun t => f (s j) t) P' = 0) → eval (fun t => f (s i) t) P' = 0)
  have hcover : (Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)) ⊆ Finset.univ.biUnion B := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨-, Pst, hPst, hPstd, hPstv⟩ := hs
    by_contra hnot
    have hnotB : ∀ i, s ∉ B i := fun i hi => hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hex : ∀ i : Fin k, ∃ P' : MvPolynomial (Fin 2) ℝ, P'.totalDegree ≤ d ∧
        (∀ j, j < i → eval (fun t => f (s j) t) P' = 0) ∧ eval (fun t => f (s i) t) P' ≠ 0 := by
      intro i
      by_contra hno
      apply hnotB i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Pst, hPst, hPstd, fun j _ => hPstv j, fun P' hd hv => ?_⟩
      by_contra hne
      exact hno ⟨P', hd, hv, hne⟩
    choose P' hP'd hP'low hP'diag using hex
    have hli := tri_linInd (fun i t => f (s i) t) P' Pst hPst hPstv
      (fun i j hij => hP'low j i hij) hP'diag
    have hcard := card_le_of_linInd d _ hli (by
      intro o
      cases o with
      | none => exact hPstd
      | some i => exact hP'd i)
    rw [Fintype.card_option, Fintype.card_fin, ← hk] at hcard
    omega
  have hBi : ∀ i : Fin k, ((B i).card : ℝ) <
      (η / (k : ℝ)) * (Q.card : ℝ) * (Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℝ) := by
    intro i
    apply fiber_bound i (B i) _ hc0
    intro s0 hs0
    rw [Finset.mem_filter] at hs0
    obtain ⟨-, P0, hP0, hP0d, hvan0, -⟩ := hs0
    have hle : ((B i).filter (fun s => ∀ j, j ≠ i → s j = s0 j)).card ≤
        (Q.filter (fun q => eval (fun j => f q j) P0 = 0)).card := by
      apply Finset.card_le_card_of_injOn (fun s => ((s i : ↥Q) : EuclideanSpace ℝ (Fin 2)))
      · intro s hs
        have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
        obtain ⟨hsB, hagree⟩ := hs'
        obtain ⟨-, P, -, -, -, hall⟩ := Finset.mem_filter.mp hsB
        have hz : eval (fun t => f (s i) t) P0 = 0 :=
          hall P0 hP0d (fun j hj => by rw [hagree j (ne_of_lt hj)]; exact hvan0 j hj)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(s i).2, hz⟩)
      · intro s hs s' hs' heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).2
        funext j
        by_cases hj : j = i
        · rw [hj]
          exact Subtype.ext heq
        · rw [h1 j hj, h2 j hj]
    have hle' : (((B i).filter (fun s => ∀ j, j ≠ i → s j = s0 j)).card : ℝ) ≤
        ((Q.filter (fun q => eval (fun j => f q j) P0 = 0)).card : ℝ) := by
      exact_mod_cast hle
    exact lt_of_le_of_lt hle' (hsmall P0 hP0 hP0d)
  have hbad_le : ((Finset.univ.filter (fun s : Fin k → ↥Q =>
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ i, eval (fun j => f (s i) j) P = 0)).card : ℝ) ≤ ∑ i : Fin k, ((B i).card : ℝ) := by
    have h1 := Finset.card_le_card hcover
    have h2 : (Finset.univ.biUnion B).card ≤ ∑ i : Fin k, (B i).card := Finset.card_biUnion_le
    exact_mod_cast h1.trans h2
  have hsumlt : ∑ i : Fin k, ((B i).card : ℝ) < ∑ i : Fin k,
      (η / (k : ℝ)) * (Q.card : ℝ) * (Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hBi i)
  have hterm : ∀ i : Fin k,
      (η / (k : ℝ)) * (Q.card : ℝ) * (Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℝ) =
        η / (k : ℝ) * (Q.card : ℝ) ^ k := by
    intro i
    have h := card_split (α := ↥Q) i
    rw [Fintype.card_coe] at h
    have h' : (Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℝ) * (Q.card : ℝ) = (Q.card : ℝ) ^ k := by
      exact_mod_cast h
    rw [← h']
    ring
  have heq : ∑ i : Fin k,
      (η / (k : ℝ)) * (Q.card : ℝ) * (Fintype.card ({j : Fin k // j ≠ i} → ↥Q) : ℝ) =
        η * (Q.card : ℝ) ^ k := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith [hyp, hbad_le, hsumlt, heq]

end OMAW1Samp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1.H2 := by
  intro d η hη Q f k hyp
  exact OMAW1Samp.samp d k rfl η hη Q f hyp
