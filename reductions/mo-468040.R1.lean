import OMAStatements.S_mo_468040

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

-- Reduction mo-468040.R1 (variant): Alon-Tarsi number of the balanced complete multipartite graph.
-- Proved here: (a) uniform coefficient nonzero implies AT = m + 1 (homogeneity gives the lower bound);
-- (b) k = 2, all even n (sign-uniform expansion plus a circulant orientation);
-- (c) n = 2, all k (Hefetz): coefficient formula of the Combinatorial Nullstellensatz, derived from
-- Mathlib's combinatorial_nullstellensatz_exists_eval_nonzero, on the common grid {0, ..., k-1}.
-- Remaining open core, split by the number of parts: H1 = tripartite k = 3, n >= 4 even;
-- H2 = k >= 4, n >= 4 even. Each asks for the coefficient of prod_v x_v^((k-1)n/2) to be nonzero.

namespace OMA.R_mo_468040_R1
open MvPolynomial OMA.S_mo_468040



theorem gp_homog {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    ∃ N, (graphPolynomial G).IsHomogeneous N := by
  classical
  unfold graphPolynomial
  exact ⟨_, IsHomogeneous.prod _ _ (fun _ => 1) (fun p _ =>
    (isHomogeneous_X ℤ p.1).sub (isHomogeneous_X ℤ p.2))⟩

theorem sum_eq_of_homog {V : Type*} [Fintype V] {f : MvPolynomial V ℤ} {N : ℕ}
    (hf : f.IsHomogeneous N) {d : V →₀ ℕ} (hd : f.coeff d ≠ 0) : ∑ v, d v = N := by
  have := hf hd
  rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

theorem at_of_coeff {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V)
    (m : ℕ) (h : (graphPolynomial G).coeff (Finsupp.equivFunOnFinite.symm fun _ => m) ≠ 0) :
    alonTarsi G = m + 1 := by
  obtain ⟨N, hN⟩ := gp_homog G
  have hu := sum_eq_of_homog hN h
  unfold alonTarsi
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨_, (mem_support_iff).2 h, fun v => ?_⟩
    simp
  · apply le_csInf
    · exact ⟨m + 1, _, (mem_support_iff).2 h, fun v => by simp⟩
    · rintro m' ⟨d, hd, hlt⟩
      by_contra hc
      have hd' := sum_eq_of_homog hN ((mem_support_iff).1 hd)
      have : ∑ v, d v < ∑ v, (Finsupp.equivFunOnFinite.symm fun _ : V => m) v :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => by
          have := hlt v; simp; omega)
      omega


theorem sgn_add {V : Type*} (Bs : Finset V) (d1 d2 : V →₀ ℕ) :
    (-1 : ℤ) ^ (∑ v ∈ Bs, (d1 + d2) v) =
      (-1 : ℤ) ^ (∑ v ∈ Bs, d1 v) * (-1 : ℤ) ^ (∑ v ∈ Bs, d2 v) := by
  rw [← pow_add, ← Finset.sum_add_distrib]; rfl

theorem good_mul {V : Type*} (Bs : Finset V) {f g : MvPolynomial V ℤ}
    (hf : ∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * f.coeff d)
    (hg : ∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * g.coeff d) (d1 d2 : V →₀ ℕ) :
    (∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * (f * g).coeff d) ∧
    ((-1 : ℤ) ^ (∑ v ∈ Bs, d1 v) * f.coeff d1) * ((-1 : ℤ) ^ (∑ v ∈ Bs, d2 v) * g.coeff d2)
      ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, (d1 + d2) v) * (f * g).coeff (d1 + d2) := by
  classical
  have key : ∀ d, (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * (f * g).coeff d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ((-1 : ℤ) ^ (∑ v ∈ Bs, p.1 v) * f.coeff p.1) *
        ((-1 : ℤ) ^ (∑ v ∈ Bs, p.2 v) * g.coeff p.2) := by
    intro d
    rw [coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, sgn_add]; ring
  refine ⟨fun d => ?_, ?_⟩
  · rw [key]; exact Finset.sum_nonneg (fun p _ => mul_nonneg (hf _) (hg _))
  · rw [key (d1 + d2)]
    have hmem : (d1, d2) ∈ Finset.HasAntidiagonal.antidiagonal (d1 + d2) := by simp
    have hs := Finset.single_le_sum (f := fun p : (V →₀ ℕ) × (V →₀ ℕ) =>
      ((-1 : ℤ) ^ (∑ v ∈ Bs, p.1 v) * f.coeff p.1) *
        ((-1 : ℤ) ^ (∑ v ∈ Bs, p.2 v) * g.coeff p.2))
      (fun p _ => mul_nonneg (hf _) (hg _)) hmem
    exact hs

theorem good_prod {V ι : Type*} [DecidableEq ι] (Bs : Finset V) (F : ι → MvPolynomial V ℤ)
    (c : ι → V) (s : Finset ι)
    (hF : ∀ i ∈ s, (∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * (F i).coeff d) ∧
      1 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, (Finsupp.single (c i) 1) v) *
        (F i).coeff (Finsupp.single (c i) 1)) :
    (∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * (∏ i ∈ s, F i).coeff d) ∧
      1 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, (∑ i ∈ s, Finsupp.single (c i) 1) v) *
        (∏ i ∈ s, F i).coeff (∑ i ∈ s, Finsupp.single (c i) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun d => ?_, ?_⟩
    · rw [Finset.prod_empty, coeff_one]
      split_ifs with h
      · subst h; simp
      · simp
    · simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    obtain ⟨h1, h2⟩ := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    obtain ⟨g1, g2⟩ := good_mul Bs h1 ih1 (Finsupp.single (c a) 1) (∑ i ∈ s, Finsupp.single (c i) 1)
    refine ⟨g1, le_trans ?_ g2⟩
    nlinarith


theorem sum_lex {k n : ℕ} (g : (Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n) → ℕ) :
    ∑ p, g p = ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ j : Fin n, g (toLex (a, i), toLex (b, j)) := by
  rw [Fintype.sum_prod_type]
  rw [← (Equiv.sum_comp toLex _ : _ = ∑ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [← (Equiv.sum_comp toLex _ : _ = ∑ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.sum_prod_type]

theorem adj_iff {k n : ℕ} (a b : Fin k) (i j : Fin n) :
    (toLex (a, i) < toLex (b, j) ∧ (completeMultipartite k n).Adj (toLex (a, i)) (toLex (b, j)))
      ↔ a < b := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.toLex_lt_toLex, ofLex_toLex]
  constructor
  · rintro ⟨h1 | ⟨h2, _⟩, _, h3⟩
    · exact h1
    · exact absurd h2 (by tauto)
  · intro h
    refine ⟨Or.inl h, ?_, Or.inl (ne_of_lt h)⟩
    intro he; simp at he; omega

theorem count_lt (n : ℕ) (hn : 0 < n) (i : Fin n) :
    ∑ j : Fin n, (if (i + j).val < n / 2 then 1 else 0) = n / 2 := by
  have : NeZero n := ⟨by omega⟩
  have := Equiv.sum_comp (Equiv.addLeft i) (fun x : Fin n => if x.val < n / 2 then 1 else 0)
  simp only [Equiv.coe_addLeft] at this
  refine Eq.trans this ?_
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < n / 2 then 1 else 0)]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [show (Finset.range n).filter (· < n / 2) = Finset.range (n / 2) by
    ext x; simp; omega]
  simp

theorem count_ge (n : ℕ) (hn0 : 0 < n) (hn : Even n) (j : Fin n) :
    ∑ i : Fin n, (if (i + j).val < n / 2 then 0 else 1) = n / 2 := by
  have : NeZero n := ⟨by omega⟩
  have := Equiv.sum_comp (Equiv.addRight j) (fun x : Fin n => if x.val < n / 2 then 0 else 1)
  simp only [Equiv.coe_addRight] at this
  refine Eq.trans this ?_
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < n / 2 then 0 else 1)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  rw [show (Finset.range n).filter (fun x => ¬ x < n / 2) = Finset.Ico (n / 2) n by
    ext x; simp; omega]
  simp; obtain ⟨r, hr⟩ := hn; omega


theorem sum_single_one {V : Type*} [DecidableEq V] (Bs : Finset V) (x : V) :
    ∑ v ∈ Bs, (Finsupp.single x 1 : V →₀ ℕ) v = if x ∈ Bs then 1 else 0 := by
  simp [Finsupp.single_apply]

theorem edge_good {V : Type*} [DecidableEq V] (Bs : Finset V) (a b : V) (ha : a ∉ Bs)
    (hb : b ∈ Bs) (hab : a ≠ b) (c : V) (hc : c = a ∨ c = b) :
    (∀ d, 0 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, d v) * (X a - X b : MvPolynomial V ℤ).coeff d) ∧
      1 ≤ (-1 : ℤ) ^ (∑ v ∈ Bs, (Finsupp.single c 1) v) *
        (X a - X b : MvPolynomial V ℤ).coeff (Finsupp.single c 1) := by
  have hs : (Finsupp.single a 1 : V →₀ ℕ) ≠ Finsupp.single b 1 := by
    intro h; exact hab (Finsupp.single_left_injective one_ne_zero h)
  refine ⟨fun d => ?_, ?_⟩
  · rw [coeff_sub, coeff_X, coeff_X]
    by_cases h1 : Finsupp.single a 1 = d
    · subst h1; simp [Ne.symm hs, sum_single_one, ha]
    · by_cases h2 : Finsupp.single b 1 = d
      · subst h2; rw [if_neg h1, if_pos rfl, sum_single_one, if_pos hb]; simp
      · rw [if_neg h1, if_neg h2]; simp
  · rcases hc with rfl | rfl
    · rw [coeff_sub, coeff_X, coeff_X, if_pos rfl, if_neg (Ne.symm hs), sum_single_one,
        if_neg ha]; simp
    · rw [coeff_sub, coeff_X, coeff_X, if_neg hs, if_pos rfl, sum_single_one, if_pos hb]; simp

theorem ite_lex0 {n : ℕ} (P : Prop) [Decidable P] (x y z : Fin n) :
    ((if P then toLex ((0 : Fin 2), x) else toLex ((1 : Fin 2), y)) = toLex ((0 : Fin 2), z)) ↔
      (P ∧ x = z) := by
  split_ifs with h <;> simp [h]

theorem ite_lex1 {n : ℕ} (P : Prop) [Decidable P] (x y z : Fin n) :
    ((if P then toLex ((0 : Fin 2), x) else toLex ((1 : Fin 2), y)) = toLex ((1 : Fin 2), z)) ↔
      (¬ P ∧ y = z) := by
  split_ifs with h <;> simp [h]

theorem mem_E_iff {k n : ℕ} (x y : Fin k ×ₗ Fin n) :
    (x < y ∧ (completeMultipartite k n).Adj x y) ↔ (ofLex x).1 < (ofLex y).1 := by
  have := adj_iff (ofLex x).1 (ofLex y).1 (ofLex x).2 (ofLex y).2
  simpa using this

theorem coeff_two (n : ℕ) (hn : 0 < n) (he : Even n) :
    (graphPolynomial (completeMultipartite 2 n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => n / 2) ≠ 0 := by
  classical
  set Bs : Finset (Fin 2 ×ₗ Fin n) := Finset.univ.filter (fun v => (ofLex v).1 = 1) with hBs
  set c : (Fin 2 ×ₗ Fin n) × (Fin 2 ×ₗ Fin n) → Fin 2 ×ₗ Fin n := fun p =>
    if ((ofLex p.1).2 + (ofLex p.2).2).val < n / 2 then p.1 else p.2 with hc
  have hE : ∀ p ∈ (Finset.univ : Finset ((Fin 2 ×ₗ Fin n) × (Fin 2 ×ₗ Fin n))).filter
      (fun p => p.1 < p.2 ∧ (completeMultipartite 2 n).Adj p.1 p.2),
      (ofLex p.1).1 = 0 ∧ (ofLex p.2).1 = 1 := by
    intro p hp
    rw [Finset.mem_filter, mem_E_iff] at hp
    have := hp.2
    omega
  have key := good_prod Bs (fun p => (X p.1 - X p.2 : MvPolynomial _ ℤ)) c
    ((Finset.univ : Finset ((Fin 2 ×ₗ Fin n) × (Fin 2 ×ₗ Fin n))).filter
      (fun p => p.1 < p.2 ∧ (completeMultipartite 2 n).Adj p.1 p.2)) (fun p hp => by
        obtain ⟨h1, h2⟩ := hE p hp
        apply edge_good
        · simp [hBs, h1]
        · simp [hBs, h2]
        · intro h; rw [h] at h1; omega
        · simp only [hc]; split_ifs <;> simp)
  have hD : (∑ p ∈ (Finset.univ : Finset ((Fin 2 ×ₗ Fin n) × (Fin 2 ×ₗ Fin n))).filter
      (fun p => p.1 < p.2 ∧ (completeMultipartite 2 n).Adj p.1 p.2),
      Finsupp.single (c p) 1) = Finsupp.equivFunOnFinite.symm fun _ => n / 2 := by
    ext v
    rw [Finsupp.finsetSum_apply, Finset.sum_filter]
    simp only [Finsupp.single_apply]
    rw [sum_lex]
    obtain ⟨⟨a0, i0⟩, rfl⟩ : ∃ w, toLex w = v := ⟨ofLex v, rfl⟩
    have hc' : ∀ (a : Fin 2) (i : Fin n) (b : Fin 2) (j : Fin n),
        c (toLex (a, i), toLex (b, j)) =
          if (i + j).val < n / 2 then toLex (a, i) else toLex (b, j) := fun _ _ _ _ => rfl
    simp only [adj_iff, hc', Fin.sum_univ_two]
    have l10 : ¬ ((1 : Fin 2) < 0) := by decide
    have l01 : (0 : Fin 2) < 1 := by decide
    simp only [l10, l01, lt_self_iff_false, if_true, if_false, Finset.sum_const_zero, add_zero,
      zero_add]
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    fin_cases a0
    · simp only [Fin.zero_eta, ite_lex0]
      simp only [and_comm (b := _ = i0), ite_and]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact count_lt n hn i0
    · simp only [Fin.mk_one, ite_lex1]
      simp only [and_comm (b := _ = i0), ite_and]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_not]
      exact count_ge n hn he i0
  intro h0
  have := key.2
  rw [hD] at this
  unfold graphPolynomial at h0
  have h0' : coeff (Finsupp.equivFunOnFinite.symm fun _ => n / 2)
      (∏ p ∈ (Finset.univ : Finset ((Fin 2 ×ₗ Fin n) × (Fin 2 ×ₗ Fin n))).filter
      (fun p => p.1 < p.2 ∧ (completeMultipartite 2 n).Adj p.1 p.2),
        (X p.1 - X p.2 : MvPolynomial _ ℤ)) = 0 := by convert h0
  rw [h0', mul_zero] at this
  omega


theorem Lpoly_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (S : σ → Finset ℚ) (t : σ →₀ ℕ)
    (y : σ → ℚ) (hy : ∀ i, y i ∈ S i) (ht : ∀ i, t i + 1 = (S i).card) :
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).coeff t = 1 ∧
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).totalDegree ≤ t.degree := by
  have hm : MonomialOrder.degLex.Monic
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) :=
    MonomialOrder.Monic.prod (fun i _ => MonomialOrder.Monic.prod
      (fun s _ => MonomialOrder.monic_X_sub_C _ i s))
  have hd : MonomialOrder.degLex.degree
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = t := by
    rw [MonomialOrder.degree_prod_of_regular]
    · simp only [fun i => MonomialOrder.degree_prod_of_regular (m := MonomialOrder.degLex)
        (P := fun s => (X i - C s : MvPolynomial σ ℚ)) (s := (S i).erase (y i))
        (fun s _ => by rw [(MonomialOrder.monic_X_sub_C _ i s).leadingCoeff_eq_one];
                       exact isRegular_one),
        MonomialOrder.degree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (hy _)]
      ext j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp; have := ht j; omega
      · intro b _ hb; simp [hb]
      · simp
    · intro i _
      rw [(MonomialOrder.Monic.prod (fun s _ => MonomialOrder.monic_X_sub_C _ i s)
        : MonomialOrder.degLex.Monic (∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ))).leadingCoeff_eq_one]
      exact isRegular_one
  refine ⟨?_, ?_⟩
  · have := hm.coeff_degree; rwa [hd] at this
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => totalDegree_finsetProd _ _)).trans ?_
    have h1 : ∀ i (s : ℚ), (X i - C s : MvPolynomial σ ℚ).totalDegree ≤ 1 := by
      intro i s
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_C]; simp
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun s _ => h1 i s))).trans ?_
    rw [Finsupp.degree_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    simp [Finset.card_erase_of_mem (hy i)]
    have := ht i; omega

theorem Lpoly_eval {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y z : σ → ℚ)
    (hz : ∀ i, z i ∈ S i) (hyz : z ≠ y) :
    eval z (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
    exact Function.ne_iff.1 hyz
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, hz i⟩)
  simp

theorem Lpoly_eval_self {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    eval y (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) =
      ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  simp [map_prod]

theorem Lpoly_eval_self_ne {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; intro i _
  rw [Finset.prod_ne_zero_iff]; intro s hs
  exact sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hs))

theorem cn_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (f : MvPolynomial σ ℚ)
    (S : σ → Finset ℚ) (t : σ →₀ ℕ) (ht : ∀ i, t i + 1 = (S i).card)
    (hdeg : f.totalDegree ≤ t.degree) :
    f.coeff t = ∑ y ∈ Fintype.piFinset S,
      eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  classical
  set g := f - ∑ y ∈ Fintype.piFinset S,
    C (eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s)) *
      ∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ) with hg
  have hgdeg : g.totalDegree ≤ t.degree := by
    refine (totalDegree_sub _ _).trans (max_le hdeg ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun y hy => ?_))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).2
  have hgev : ∀ z : σ → ℚ, (∀ i, z i ∈ S i) → eval z g = 0 := by
    intro z hz
    rw [hg, map_sub, map_sum, Finset.sum_eq_single z]
    · rw [map_mul, eval_C, Lpoly_eval_self, div_mul_cancel₀ _ (Lpoly_eval_self_ne S z), sub_self]
    · intro y _ hyz
      rw [map_mul, Lpoly_eval S y z hz (Ne.symm hyz), mul_zero]
    · intro h; exact absurd (Fintype.mem_piFinset.2 hz) h
  have hg0 : g.coeff t = 0 := by
    by_contra hne
    have hle : t.degree ≤ g.totalDegree := by
      have := le_totalDegree (mem_support_iff.2 hne)
      rwa [Finsupp.degree_apply]
    obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero g t hne
      (le_antisymm hgdeg hle) S (fun i => by have := ht i; omega)
    exact hev (hgev s hs)
  rw [hg, coeff_sub, coeff_sum] at hg0
  rw [sub_eq_zero] at hg0
  rw [hg0]
  apply Finset.sum_congr rfl
  intro y hy
  rw [coeff_C_mul, (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).1, mul_one]


theorem prod_lex {k n : ℕ} {M : Type*} [CommMonoid M] (g : (Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n) → M) :
    ∏ p, g p = ∏ a : Fin k, ∏ i : Fin n, ∏ b : Fin k, ∏ j : Fin n, g (toLex (a, i), toLex (b, j)) := by
  rw [Fintype.prod_prod_type]
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]

theorem prod_lex1 {k n : ℕ} {M : Type*} [CommMonoid M] (g : (Fin k ×ₗ Fin n) → M) :
    ∏ p, g p = ∏ a : Fin k, ∏ i : Fin n, g (toLex (a, i)) := by
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]

theorem card_lt_pairs (k : ℕ) :
    2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0) ≤ k * (k - 1) := by
  have h1 : (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0) =
      ∑ a : Fin k, ∑ b : Fin k, if b < a then 1 else 0 := Finset.sum_comm
  have h2 : ∀ a : Fin k, (∑ b : Fin k, if a < b then 1 else 0) +
      (∑ b : Fin k, if b < a then 1 else 0) ≤ k - 1 := by
    intro a
    rw [← Finset.sum_add_distrib]
    have : ∀ b : Fin k, (if a < b then 1 else 0) + (if b < a then 1 else 0) =
        if b = a then 0 else 1 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne', not_lt.2 h.le]
      · subst h; simp
      · simp [h, h.ne, not_lt.2 h.le]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.univ.filter fun b : Fin k => ¬ b = a) = Finset.univ.erase a := by
      ext b; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  calc 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0)
      = ∑ a : Fin k, ((∑ b : Fin k, if a < b then 1 else 0) +
          (∑ b : Fin k, if b < a then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← h1]; ring
    _ ≤ ∑ _a : Fin k, (k - 1) := Finset.sum_le_sum (fun a _ => h2 a)
    _ = k * (k - 1) := by simp

open Classical in
theorem card_E (k : ℕ) :
    ((Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2)).card
      ≤ 2 * k * (k - 1) := by
  classical
  rw [Finset.card_filter]
  have := sum_lex (k := k) (n := 2) (fun p => if (p.1 < p.2 ∧
    (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2) then 1 else 0)
  simp only at this
  rw [this]
  simp only [adj_iff]
  have e : ∀ a : Fin k, (∑ i : Fin 2, ∑ b : Fin k, ∑ j : Fin 2, if a < b then 1 else 0) =
      4 * ∑ b : Fin k, if a < b then 1 else 0 := by
    intro a; simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _; ring
  rw [Finset.sum_congr rfl (fun a _ => e a), ← Finset.mul_sum]
  have h := card_lt_pairs k
  nlinarith


open Classical in
theorem pigeon (k : ℕ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hy : ∀ v, y v ∈ (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)))
    (hne : ∀ p ∈ (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2),
      y p.1 - y p.2 ≠ 0) :
    ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0)) := by
  have hd : ∀ a b : Fin k, a ≠ b → ∀ i j : Fin 2, y (toLex (a, i)) ≠ y (toLex (b, j)) := by
    intro a b hab i j
    rcases lt_or_gt_of_ne hab with h | h
    · have := hne (toLex (a, i), toLex (b, j)) (by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (adj_iff a b i j).2 h⟩)
      exact sub_ne_zero.1 this
    · have := hne (toLex (b, j), toLex (a, i)) (by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (adj_iff b a j i).2 h⟩)
      exact Ne.symm (sub_ne_zero.1 this)
  set col : Fin k → ℚ := fun a => y (toLex (a, 0)) with hcol
  have hinj : Function.Injective col := by
    intro a b h
    by_contra hab
    exact hd a b hab 0 0 h
  have himg : (Finset.univ : Finset (Fin k)).image col =
      (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      exact hy _
    · rw [Finset.card_image_of_injective _ hinj]
      exact Finset.card_image_le
  intro a
  have := hy (toLex (a, 1))
  rw [← himg] at this
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 this
  by_cases hab : b = a
  · subst hab; exact hb.symm
  · exact absurd hb (hd b a hab 0 1)

open Classical in
theorem ev_nonneg (k : ℕ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hm : ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0))) :
    0 ≤ ∏ p ∈ (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2),
      (y p.1 - y p.2) := by
  rw [Finset.prod_filter, prod_lex]
  simp only [adj_iff]
  apply Finset.prod_nonneg
  intro a _
  rw [Fin.prod_univ_two]
  simp only [hm]
  exact mul_self_nonneg _

theorem den_nonneg (k : ℕ) (T : Finset ℚ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hm : ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0))) :
    0 ≤ ∏ v, ∏ s ∈ T.erase (y v), (y v - s) := by
  rw [prod_lex1]
  apply Finset.prod_nonneg
  intro a _
  rw [Fin.prod_univ_two]
  simp only [hm]
  exact mul_self_nonneg _

open Classical in
theorem h1_proof (k : ℕ) (hk : 3 ≤ k) :
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k 2)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => k - 1) ≠ 0 := by
  set t : (Fin k ×ₗ Fin 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k - 1 with ht
  set T : Finset ℚ := (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)) with hT
  have hTc : T.card = k := by
    rw [hT, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]
    simp
  set E := (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2) with hE
  set f : MvPolynomial (Fin k ×ₗ Fin 2) ℚ := ∏ p ∈ E, (X p.1 - X p.2) with hf
  have hmap : MvPolynomial.map (Int.castRingHom ℚ)
      (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k 2)) = f := by
    unfold OMA.S_mo_468040.graphPolynomial
    rw [map_prod]
    simp only [map_sub, map_X]
    rfl
  have hdeg : f.totalDegree ≤ t.degree := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h1 : ∀ p : (Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2),
        (X p.1 - X p.2 : MvPolynomial (Fin k ×ₗ Fin 2) ℚ).totalDegree ≤ 1 := by
      intro p
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]; simp
    refine (Finset.sum_le_sum (fun p _ => h1 p)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finsupp.degree_eq_sum]
    simp only [ht, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_const, Finset.card_univ]
    have := card_E k
    simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    refine this.trans (le_of_eq (by ring))
  have hcn := cn_coeff f (fun _ => T) t (fun v => by simp [ht, hTc]; omega) hdeg
  intro h0
  have hz : f.coeff t = 0 := by
    rw [← hmap, coeff_map, h0, map_zero]
  rw [hcn] at hz
  revert hz
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    have hev : eval y f = ∏ p ∈ E, (y p.1 - y p.2) := by
      rw [hf, map_prod]; simp only [map_sub, eval_X]
    rw [hev]
    by_cases hz : ∏ p ∈ E, (y p.1 - y p.2) = 0
    · rw [hz, zero_div]
    · have hm := pigeon k y hy (fun p hp => (Finset.prod_ne_zero_iff.1 hz) p hp)
      exact div_nonneg (ev_nonneg k y hm) (den_nonneg k T y hm)
  · refine ⟨fun v => (((ofLex v).1 : ℕ) : ℚ), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro v; simp [hT]
    · have hm : ∀ a : Fin k, (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) (toLex (a, 1)) =
          (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) (toLex (a, 0)) := fun a => rfl
      have hev : eval (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) f =
          ∏ p ∈ E, ((((ofLex p.1).1 : ℕ) : ℚ) - (((ofLex p.2).1 : ℕ) : ℚ)) := by
        rw [hf, map_prod]; simp only [map_sub, eval_X]
      have hne : ∏ p ∈ E, ((((ofLex p.1).1 : ℕ) : ℚ) - (((ofLex p.2).1 : ℕ) : ℚ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        rw [hE, Finset.mem_filter, mem_E_iff] at hp
        have := hp.2
        intro h
        rw [sub_eq_zero] at h
        have : ((ofLex p.1).1 : ℕ) = ((ofLex p.2).1 : ℕ) := by exact_mod_cast h
        omega
      rw [hev]
      apply div_pos
      · have h1 := ev_nonneg k (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) hm
        rw [← hE] at h1
        exact lt_of_le_of_ne h1 (Ne.symm hne)
      · exact lt_of_le_of_ne (den_nonneg k T _ hm) (Ne.symm (Lpoly_eval_self_ne _ _))


def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite 3 n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (3 - 1) * n / 2) ≠ 0

def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 4 ≤ n → Even n →
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_468040.main := by
  intro h1 h2 k n hk hn he
  have : Nonempty (Fin k ×ₗ Fin n) := ⟨toLex (⟨0, by omega⟩, ⟨0, hn⟩)⟩
  apply at_of_coeff
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    have h := coeff_two n hn he
    rwa [show (2 - 1) * n / 2 = n / 2 by omega]
  · rcases Nat.lt_or_ge n 4 with hn4 | hn4
    · obtain rfl : n = 2 := by obtain ⟨r, hr⟩ := he; omega
      have h := h1_proof k hk3
      rwa [show (k - 1) * 2 / 2 = k - 1 by omega]
    · rcases Nat.lt_or_ge k 4 with hk4 | hk4
      · obtain rfl : k = 3 := by omega
        exact h1 n hn4 he
      · exact h2 k n hk4 hn4 he

end OMA.R_mo_468040_R1

example : OMA.R_mo_468040_R1.H1 → OMA.R_mo_468040_R1.H2 → type_of% @_root_.OMA.S_mo_468040.main :=
  OMA.R_mo_468040_R1.main
