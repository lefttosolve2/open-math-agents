import OMAStatements.S_mo_263964

open BigOperators

namespace OMA.Mo263964Disproof

open OMA.S_mo_263964

/-- Exponential-polynomial basis sequence `b λ k n = n.choose k * k! * λ^(n - k)` (for `n ≥ k`,
and `0` for `n < k`), corresponding to `x^k e^{λ x}` in `ℂ[[x]]`. -/
private def b (lam : ℂ) (k : ℕ) : ℕ → ℂ :=
  fun n => if n < k then 0 else (n.choose k : ℂ) * (k.factorial : ℂ) * lam ^ (n - k)

private lemma b_zero_apply (lam : ℂ) (k : ℕ) :
    b lam k 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [b]
  | succ k => simp [b]

private lemma b_zero_k (k n : ℕ) :
    b 0 k n = if n = k then (k.factorial : ℂ) else 0 := by
  unfold b
  by_cases hlt : n < k
  · have hne : n ≠ k := ne_of_lt hlt
    simp [hlt, hne]
  · by_cases heq : n = k
    · subst heq; simp
    · have hgt : 0 < n - k := by omega
      simp [hlt, heq, zero_pow (ne_of_gt hgt)]

/-- Left shift operator `(shift f) n = f (n + 1)`. -/
private def shift : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shifted difference operator `diffOp lam = shift - lam • id`. -/
private def diffOp (lam : ℂ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
  shift - lam • LinearMap.id

private lemma diffOp_b_zero (lam mu : ℂ) :
    diffOp lam (b mu 0) = (mu - lam) • b mu 0 := by
  funext n
  simp only [diffOp, shift, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b,
    Nat.not_lt_zero, ite_false, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
    one_mul, Nat.sub_zero, pow_succ]
  ring

private lemma diffOp_b_succ (lam mu : ℂ) (k : ℕ) :
    diffOp lam (b mu (k + 1)) =
      (mu - lam) • b mu (k + 1) + ((k + 1 : ℕ) : ℂ) • b mu k := by
  funext n
  simp only [diffOp, shift, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold b
  by_cases h1 : n < k
  · have h2 : n + 1 < k + 1 := by omega
    have h3 : n < k + 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : n = k
    · subst h2
      simp only [lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, Nat.choose_self, Nat.sub_self,
        pow_zero, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · have hlt1 : ¬ (n + 1 < k + 1) := by omega
      have hlt2 : ¬ (n < k + 1) := by omega
      simp only [h1, hlt1, hlt2, ite_false]
      have hpow : mu ^ (n + 1 - (k + 1)) = mu * mu ^ (n - (k + 1)) := by
        have hexp : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ']
      have hsub_eq : n + 1 - (k + 1) = n - k := by omega
      have hpascal : ((n + 1).choose (k + 1) : ℂ) = (n.choose k : ℂ) + (n.choose (k + 1) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ k
      rw [hpascal, hsub_eq]
      rw [show mu ^ (n - k) = mu * mu ^ (n - (k + 1)) by rw [← hsub_eq, hpow]]
      rw [hfac]
      ring

private lemma diffOp_b_same_zero (lam : ℂ) : diffOp lam (b lam 0) = 0 := by
  rw [diffOp_b_zero, sub_self, zero_smul]

private lemma diffOp_b_same_succ (lam : ℂ) (k : ℕ) :
    diffOp lam (b lam (k + 1)) = ((k + 1 : ℕ) : ℂ) • b lam k := by
  rw [diffOp_b_succ, sub_self, zero_smul, zero_add]

private lemma nat_hmul_choose (n k l j : ℕ) (hkl : k + l ≤ n) (hj : j ≤ n - k - l) :
    n.choose (j + k) * ((j + k).choose k * k.factorial) *
        ((n - (j + k)).choose l * l.factorial) =
      n.choose (k + l) * (k + l).factorial * (n - k - l).choose j := by
  set m := n - k - l
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j + k ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ j + k by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show l ≤ n - (j + k) by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial hkl
  have h5 := Nat.choose_mul_factorial_mul_factorial hj
  have hs1 : j + k - k = j := by omega
  have hs2 : n - (j + k) - l = m - j := by omega
  have hs3 : n - (k + l) = m := by omega
  rw [hs1] at h2
  rw [hs2] at h3
  rw [hs3] at h4
  have hpos : 0 < (j + k).factorial * (n - (j + k)).factorial * j.factorial *
      (m - j).factorial * m.factorial := by
    positivity [Nat.factorial_pos]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    n.choose (j + k) * ((j + k).choose k * k.factorial) * ((n - (j + k)).choose l * l.factorial) *
        ((j + k).factorial * (n - (j + k)).factorial * j.factorial * (m - j).factorial * m.factorial)
        = (n.choose (j + k) * (j + k).factorial * (n - (j + k)).factorial) *
          ((j + k).choose k * k.factorial * j.factorial) *
          ((n - (j + k)).choose l * l.factorial * (m - j).factorial) * m.factorial := by ring
    _ = n.factorial * (j + k).factorial * (n - (j + k)).factorial * m.factorial := by
        rw [h1, h2, h3]
    _ = (n.choose (k + l) * (k + l).factorial * m.factorial) *
        ((j + k).factorial * (n - (j + k)).factorial) *
        (m.choose j * j.factorial * (m - j).factorial) := by
        rw [h4, h5]; ring
    _ = n.choose (k + l) * (k + l).factorial * m.choose j *
        ((j + k).factorial * (n - (j + k)).factorial * j.factorial * (m - j).factorial * m.factorial) := by
        ring

private lemma hmul_b (lam mu : ℂ) (k l : ℕ) :
    hmul (b lam k) (b mu l) = b (lam + mu) (k + l) := by
  funext n
  unfold hmul b
  by_cases hlt : n < k + l
  · rw [if_pos hlt]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hik : i < k
    · simp [hik]
    · have hnil : n - i < l := by omega
      simp [hik, hnil]
  · rw [if_neg hlt]
    have hkl : k + l ≤ n := not_lt.mp hlt
    set m := n - k - l
    have hm_eq : n - (k + l) = m := by omega
    rw [hm_eq, add_pow, Finset.mul_sum]
    have hsub_sum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) *
          (if i < k then 0 else (i.choose k : ℂ) * (k.factorial : ℂ) * lam ^ (i - k)) *
          (if n - i < l then 0 else ((n - i).choose l : ℂ) * (l.factorial : ℂ) * mu ^ (n - i - l)) =
        ∑ i ∈ Finset.Icc k (k + m),
          (n.choose i : ℂ) *
            (if i < k then 0 else (i.choose k : ℂ) * (k.factorial : ℂ) * lam ^ (i - k)) *
            (if n - i < l then 0 else ((n - i).choose l : ℂ) * (l.factorial : ℂ) * mu ^ (n - i - l)) := by
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hi; omega)) (fun i hi hnot => ?_)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases hnot with h1 | h2
      · simp [h1]
      · have hnil : n - i < l := by omega
        simp [hnil]
    rw [hsub_sum]
    refine Finset.sum_nbij' (fun i => i - k) (fun j => j + k)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun i hi => by have := Finset.mem_Icc.mp hi; omega)
      (fun j _ => by omega)
      (fun i hi => ?_)
    have hi_bounds := Finset.mem_Icc.mp hi
    set j := i - k
    have hij : j + k = i := by omega
    have hj_le : j ≤ m := by omega
    have h1 : ¬ i < k := by omega
    have h2 : ¬ n - i < l := by omega
    have h3 : n - i - l = m - j := by omega
    rw [if_neg h1, if_neg h2, h3]
    have hnat := nat_hmul_choose n k l j hkl hj_le
    rw [hij] at hnat
    have hcast : (n.choose i : ℂ) * ((i.choose k : ℂ) * (k.factorial : ℂ)) *
        (((n - i).choose l : ℂ) * (l.factorial : ℂ)) =
        (n.choose (k + l) : ℂ) * ((k + l).factorial : ℂ) * (m.choose j : ℂ) := by
      exact_mod_cast hnat
    calc
      (n.choose i : ℂ) * ((i.choose k : ℂ) * (k.factorial : ℂ) * lam ^ j) *
          (((n - i).choose l : ℂ) * (l.factorial : ℂ) * mu ^ (m - j))
          = ((n.choose i : ℂ) * ((i.choose k : ℂ) * (k.factorial : ℂ)) *
              (((n - i).choose l : ℂ) * (l.factorial : ℂ))) * (lam ^ j * mu ^ (m - j)) := by ring
      _ = ((n.choose (k + l) : ℂ) * ((k + l).factorial : ℂ) * (m.choose j : ℂ)) *
            (lam ^ j * mu ^ (m - j)) := by rw [hcast]
      _ = (n.choose (k + l) : ℂ) * ((k + l).factorial : ℂ) *
            (lam ^ j * mu ^ (m - j) * (m.choose j : ℂ)) := by ring

/-- Linear independence of the exponential-polynomial family `{b λ k}` over `ℂ`. -/
private lemma b_linearIndependent : LinearIndependent ℂ (fun p : ℂ × ℕ => b p.1 p.2) := by
  classical
  -- Induct on D(L, K) = ∑ λ ∈ L, K λ where all terms have λ ∈ L and k < K λ
  have hmain : ∀ (D : ℕ) (L : Finset ℂ) (K : ℂ → ℕ) (c : ℂ → ℕ → ℂ),
      (∑ lam ∈ L, K lam) = D →
      (∑ lam ∈ L, ∑ k ∈ Finset.range (K lam), c lam k • b lam k) = 0 →
      ∀ lam ∈ L, ∀ k < K lam, c lam k = 0 := by
    intro D
    induction D with
    | zero =>
      intro L K c hD _ lam hlam k hk
      have hK0 : K lam = 0 := by
        have hle : K lam ≤ ∑ μ ∈ L, K μ :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hlam
        omega
      omega
    | succ D ih =>
      intro L K c hD hsum
      -- If some lam ∈ L has K lam = 0, remove it and recurse (wait: same D, so filter K lam > 0 first!)
      let L' := L.filter (fun lam => 0 < K lam)
      have hD' : (∑ lam ∈ L', K lam) = D + 1 := by
        rw [← hD]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun lam hlam hnot => ?_
        simp only [L', Finset.mem_filter, hlam, true_and, not_lt, Nat.le_zero] at hnot
        exact hnot
      have hsum' : (∑ lam ∈ L', ∑ k ∈ Finset.range (K lam), c lam k • b lam k) = 0 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun lam hlam hnot => ?_
        simp only [L', Finset.mem_filter, hlam, true_and, not_lt, Nat.le_zero] at hnot
        simp [hnot]
      have hL'_ne : L'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hD'
      obtain ⟨lam0, hlam0⟩ := hL'_ne
      have hK0_pos : 0 < K lam0 := (Finset.mem_filter.mp hlam0).2
      -- Apply diffOp lam0 to hsum'
      let K' : ℂ → ℕ := fun lam => if lam = lam0 then K lam - 1 else K lam
      let c' : ℂ → ℕ → ℂ := fun lam k =>
        (lam - lam0) * c lam k + if k + 1 < K lam then ((k + 1 : ℕ) : ℂ) * c lam (k + 1) else 0
      have hD_new : (∑ lam ∈ L', K' lam) = D := by
        have hsplit : ∑ lam ∈ L', K lam = K lam0 + ∑ lam ∈ L'.erase lam0, K lam :=
          (Finset.add_sum_erase L' K hlam0).symm
        have hsplit' : ∑ lam ∈ L', K' lam = K' lam0 + ∑ lam ∈ L'.erase lam0, K' lam :=
          (Finset.add_sum_erase L' K' hlam0).symm
        have herase : ∑ lam ∈ L'.erase lam0, K' lam = ∑ lam ∈ L'.erase lam0, K lam := by
          refine Finset.sum_congr rfl fun lam hlam => ?_
          simp [K', (Finset.mem_erase.mp hlam).1]
        have hK0' : K' lam0 = K lam0 - 1 := by simp [K']
        omega
      have hdiff_sum : (∑ lam ∈ L', ∑ k ∈ Finset.range (K' lam), c' lam k • b lam k) = 0 := by
        have h0 : diffOp lam0 (∑ lam ∈ L', ∑ k ∈ Finset.range (K lam), c lam k • b lam k) = 0 := by
          rw [hsum', map_zero]
        rw [← h0, map_sum]
        refine Finset.sum_congr rfl fun lam hlam => ?_
        rw [map_sum]
        have hKpos : 0 < K lam := (Finset.mem_filter.mp hlam).2
        obtain ⟨m, hm⟩ : ∃ m, K lam = m + 1 := ⟨K lam - 1, by omega⟩
        -- Compute diffOp lam0 (∑ k < m+1, c lam k • b lam k)
        have hcalc : ∀ r : ℕ,
            (∑ k ∈ Finset.range (r + 1), diffOp lam0 (c lam k • b lam k)) =
              (lam - lam0) • (c lam r • b lam r) +
              ∑ k ∈ Finset.range r,
                (((lam - lam0) * c lam k + ((k + 1 : ℕ) : ℂ) * c lam (k + 1)) • b lam k) := by
          intro r
          induction r with
          | zero =>
            rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
              add_zero, map_smul, diffOp_b_zero, smul_comm]
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr, map_smul, diffOp_b_succ, smul_add,
              Finset.sum_range_succ]
            have h1 : c lam (r + 1) • (lam - lam0) • b lam (r + 1) =
                (lam - lam0) • c lam (r + 1) • b lam (r + 1) := smul_comm _ _ _
            have h2 : (lam - lam0) • c lam r • b lam r +
                c lam (r + 1) • ((r + 1 : ℕ) : ℂ) • b lam r =
                ((lam - lam0) * c lam r + ((r + 1 : ℕ) : ℂ) * c lam (r + 1)) • b lam r := by
              rw [smul_smul, smul_smul, ← add_smul, mul_comm (c lam (r + 1))]
            rw [h1]
            linear_combination (norm := abel) h2
        rw [hm, hcalc m]
        by_cases hlam_eq : lam = lam0
        · subst hlam_eq
          have hK'eq : K' lam = m := by simp [K', hm]
          rw [hK'eq, sub_self, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkl : k + 1 < K lam := by rw [hm]; have := Finset.mem_range.mp hk; omega
          simp [c', hkl]
        · have hK'eq : K' lam = m + 1 := by simp [K', hlam_eq, hm]
          rw [hK'eq, Finset.sum_range_succ, add_comm]
          congr 1
          · have hnot : ¬ (m + 1 < K lam) := by omega
            simp only [c', if_neg hnot, add_zero, smul_smul]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkl : k + 1 < K lam := by rw [hm]; have := Finset.mem_range.mp hk; omega
            simp [c', hkl]
      have hc'_zero := ih L' K' c' hD_new hdiff_sum
      -- Step 1: prove c lam k = 0 for all lam ∈ L' \ {lam0} and all k < K lam
      have hother : ∀ lam ∈ L', lam ≠ lam0 → ∀ k < K lam, c lam k = 0 := by
        intro lam hlam hlam_ne
        have hne_sub : lam - lam0 ≠ 0 := sub_ne_zero.mpr hlam_ne
        have hdown : ∀ j : ℕ, j < K lam → c lam (K lam - 1 - j) = 0 := by
          intro j
          induction j with
          | zero =>
            intro hj
            have hk' : K lam - 1 < K' lam := by simp [K', hlam_ne]; omega
            have hc0 := hc'_zero lam hlam (K lam - 1) hk'
            have hnot : ¬ (K lam - 1 + 1 < K lam) := by omega
            simp only [c', if_neg hnot, add_zero, Nat.sub_zero] at hc0 ⊢
            exact (mul_eq_zero.mp hc0).resolve_left hne_sub
          | succ j ihj =>
            intro hj
            have hk' : K lam - 1 - (j + 1) < K' lam := by simp [K', hlam_ne]; omega
            have hc0 := hc'_zero lam hlam (K lam - 1 - (j + 1)) hk'
            have hnext : K lam - 1 - (j + 1) + 1 = K lam - 1 - j := by omega
            simp only [c', hnext, ihj (by omega), mul_zero, ite_self, add_zero] at hc0
            exact (mul_eq_zero.mp hc0).resolve_left hne_sub
        intro k hk
        have h := hdown (K lam - 1 - k) (by omega)
        have heq : K lam - 1 - (K lam - 1 - k) = k := by omega
        rwa [heq] at h
      -- Step 2: for lam0, all k ≥ 1 have c lam0 k = 0
      have hlam0_succ : ∀ k, 1 ≤ k → k < K lam0 → c lam0 k = 0 := by
        intro k hk1 hk
        have hk' : k - 1 < K' lam0 := by simp [K']; omega
        have hc0 := hc'_zero lam0 hlam0 (k - 1) hk'
        have hkeq : k - 1 + 1 = k := by omega
        simp only [c', sub_self, zero_mul, zero_add, hkeq, if_pos hk] at hc0
        have hne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp hc0).resolve_left hne
      -- Step 3: deduce c lam0 0 = 0 by evaluating hsum' at n = 0
      have hlam0_zero : c lam0 0 = 0 := by
        have heval := congr_fun hsum' 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hreduce : (∑ lam ∈ L', ∑ k ∈ Finset.range (K lam), c lam k * b lam k 0) =
            c lam0 0 := by
          rw [Finset.sum_eq_single lam0]
          · rw [Finset.sum_eq_single 0]
            · rw [b_zero_apply, if_pos rfl, mul_one]
            · intro k hk hk0
              rw [hlam0_succ k (by omega) (Finset.mem_range.mp hk), zero_mul]
            · intro hnot
              exact absurd (Finset.mem_range.mpr hK0_pos) hnot
          · intro lam hlam hne
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [hother lam hlam hne k (Finset.mem_range.mp hk), zero_mul]
          · intro hnot; exact absurd hlam0 hnot
        rw [hreduce] at heval
        exact heval
      -- Combine Steps 1-3 for all lam ∈ L, k < K lam
      intro lam hlam k hk
      have hlam' : lam ∈ L' := Finset.mem_filter.mpr ⟨hlam, by omega⟩
      by_cases hlam_eq : lam = lam0
      · subst hlam_eq
        by_cases hk0 : k = 0
        · subst hk0; exact hlam0_zero
        · exact hlam0_succ k (by omega) hk
      · exact hother lam hlam' hlam_eq k hk
  -- Deduce LinearIndependent ℂ (fun p : ℂ × ℕ => b p.1 p.2) from hmain
  rw [linearIndependent_iff']
  intro s g hg p hp
  let L : Finset ℂ := s.image Prod.fst
  let K : ℂ → ℕ := fun lam => (s.filter (fun q => q.1 = lam)).sup (fun q => q.2 + 1)
  let c : ℂ → ℕ → ℂ := fun lam k => if (lam, k) ∈ s then g (lam, k) else 0
  have hsum_eq : ∑ lam ∈ L, ∑ k ∈ Finset.range (K lam), c lam k • b lam k =
      ∑ q ∈ s, g q • b q.1 q.2 := by
    let T : Finset (ℂ × ℕ) := L.biUnion fun lam => (Finset.range (K lam)).map
      ⟨fun k => (lam, k), fun _ _ h => (Prod.mk.inj h).2⟩
    have h1 : ∑ lam ∈ L, ∑ k ∈ Finset.range (K lam), c lam k • b lam k =
        ∑ q ∈ T, c q.1 q.2 • b q.1 q.2 := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.sum_map]
        rfl
      · intro l1 _ l2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2
        obtain ⟨_, _, rfl⟩ := hq1
        obtain ⟨_, _, h2⟩ := hq2
        exact hne (Prod.mk.inj h2).1.symm
    have hsub : s ⊆ T := by
      intro q hq
      simp only [T, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      refine ⟨q.1, Finset.mem_image.mpr ⟨q, hq, rfl⟩, q.2, ?_, Prod.eta q⟩
      have hle : q.2 + 1 ≤ K q.1 :=
        Finset.le_sup (f := fun r : ℂ × ℕ => r.2 + 1) (Finset.mem_filter.mpr ⟨hq, rfl⟩)
      omega
    rw [h1]
    symm
    refine Finset.sum_subset hsub ?_ |> Eq.trans (Finset.sum_congr rfl fun q hq => by simp [c, hq])
    intro q _ hq
    simp [c, hq]
  have hc0 := hmain (∑ lam ∈ L, K lam) L K c rfl (hsum_eq.trans hg) p.1
    (Finset.mem_image.mpr ⟨p, hp, rfl⟩) p.2 (by
      have hle : p.2 + 1 ≤ K p.1 :=
        Finset.le_sup (f := fun q : ℂ × ℕ => q.2 + 1)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      omega)
  simpa [c, hp] using hc0

/-- Span of `{b λ k}` over `ℂ`. -/
private abbrev expSpan : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range fun p : ℂ × ℕ => b p.1 p.2)

private lemma b_mem_expSpan (lam : ℂ) (k : ℕ) : b lam k ∈ expSpan :=
  Submodule.subset_span ⟨(lam, k), rfl⟩

private lemma diffOp_surj_on_expSpan (lam : ℂ) {g : ℕ → ℂ} (hg : g ∈ expSpan) :
    ∃ h ∈ expSpan, diffOp lam h = g := by
  refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
    (fun x y _ _ ⟨hx, hxM, hxE⟩ ⟨hy, hyM, hyE⟩ =>
      ⟨hx + hy, Submodule.add_mem _ hxM hyM, by rw [map_add, hxE, hyE]⟩)
    (fun a x _ ⟨hx, hxM, hxE⟩ =>
      ⟨a • hx, Submodule.smul_mem _ a hxM, by rw [map_smul, hxE]⟩) hg
  rintro _ ⟨⟨mu, k⟩, rfl⟩
  by_cases hmu : mu = lam
  · subst hmu
    refine ⟨(((k + 1 : ℕ) : ℂ)⁻¹) • b mu (k + 1),
      Submodule.smul_mem _ _ (b_mem_expSpan mu (k + 1)), ?_⟩
    rw [map_smul, diffOp_b_same_succ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul]
  · have hne : mu - lam ≠ 0 := sub_ne_zero.mpr hmu
    induction k with
    | zero =>
      refine ⟨(mu - lam)⁻¹ • b mu 0, Submodule.smul_mem _ _ (b_mem_expSpan mu 0), ?_⟩
      rw [map_smul, diffOp_b_zero, smul_smul, inv_mul_cancel₀ hne, one_smul]
    | succ k ihk =>
      obtain ⟨hprev, hhprev_mem, hhprev_eq⟩ := ihk
      let h := (mu - lam)⁻¹ • (b mu (k + 1) - ((k + 1 : ℕ) : ℂ) • hprev)
      refine ⟨h, Submodule.smul_mem _ _ (Submodule.sub_mem _ (b_mem_expSpan mu (k + 1))
        (Submodule.smul_mem _ _ hhprev_mem)), ?_⟩
      simp only [h, map_smul, map_sub, diffOp_b_succ, hhprev_eq, add_sub_cancel_right, smul_smul,
        inv_mul_cancel₀ hne, one_smul]

private lemma ker_diffOp_subset_expSpan (lam : ℂ) {f : ℕ → ℂ} (hf : diffOp lam f = 0) :
    f ∈ expSpan := by
  have hrec : ∀ n, f (n + 1) = lam * f n := fun n => by
    have := congr_fun hf n
    simp only [diffOp, shift, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hfn : f = f 0 • b lam 0 := by
    funext n
    induction n with
    | zero => simp [b]
    | succ n ihn =>
      rw [hrec n, ihn]
      simp [b, pow_succ]
      ring
  rw [hfn]
  exact Submodule.smul_mem _ _ (b_mem_expSpan lam 0)

/-- Every polynomial `P(shift)` annihilating `f` forces `f ∈ expSpan`. -/
private lemma linRec_mem_expSpan {f : ℕ → ℂ} (hf : LinRec f) : f ∈ expSpan := by
  obtain ⟨r, c, hc⟩ := hf
  let P : Polynomial ℂ := Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hP_monic : P.Monic := by
    have hdeg_sum : (∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree < r ∨ r = 0 := by
      by_cases hr : r = 0
      · exact Or.inr hr
      · left
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hr, fun i _ => ?_⟩
        dsimp only [Function.comp_apply]
        calc
          (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree
              ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 + (i : ℕ) := by simp
          _ < r := by omega
    by_cases hr : r = 0
    · subst hr; simp [P]
    · have hlt : (∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ r : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        rcases hdeg_sum with h | h
        · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr h)
        · exact absurd h hr
      exact (Polynomial.monic_X_pow r).sub_of_left hlt
  have hP_ann : Polynomial.aeval shift P f = 0 := by
    have hpow : ∀ (k : ℕ) (g : ℕ → ℂ) (n : ℕ), (shift ^ k) g n = g (n + k) := by
      intro k
      induction k with
      | zero => intro g n; rfl
      | succ k ih =>
        intro g n
        rw [pow_succ, Module.End.mul_apply, ih]
        simp [shift, add_assoc]
    funext n
    simp only [P, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpow]
    rw [hc n, sub_self]
  -- Induct on degree of any monic polynomial Q with aeval shift Q f = 0
  have hind : ∀ (d : ℕ) (Q : Polynomial ℂ) (g : ℕ → ℂ),
      Q.Monic → Q.natDegree = d → Polynomial.aeval shift Q g = 0 → g ∈ expSpan := by
    intro d
    induction d with
    | zero =>
      intro Q g hQm hQd hQg
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm hQd
      rw [hQ1, map_one, Module.End.one_apply] at hQg
      rw [hQg]
      exact Submodule.zero_mem _
    | succ d ihd =>
      intro Q g hQm hQd hQg
      have hdeg_pos : 0 < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
        exact WithBot.coe_pos.mpr (Nat.succ_pos d)
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root Q (ne_of_gt hdeg_pos)
      obtain ⟨Q', hQQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hlam
      have hQ'_monic : Q'.Monic := by
        have h1 : (Polynomial.X - Polynomial.C lam).Monic := Polynomial.monic_X_sub_C lam
        rw [hQQ'] at hQm
        exact h1.of_mul_monic_left hQm
      have hQ'_deg : Q'.natDegree = d := by
        have h1 : (Polynomial.X - Polynomial.C lam).natDegree = 1 := Polynomial.natDegree_X_sub_C lam
        have hne1 : Polynomial.X - Polynomial.C lam ≠ 0 := Polynomial.X_sub_C_ne_zero lam
        rw [hQQ', Polynomial.natDegree_mul hne1 hQ'_monic.ne_zero, h1] at hQd
        omega
      have hdiff_eq : Polynomial.aeval shift (Polynomial.X - Polynomial.C lam) = diffOp lam := by
        ext f n
        simp [diffOp, shift]
      have hQ'ann : Polynomial.aeval shift Q' (diffOp lam g) = 0 := by
        rw [← hdiff_eq, ← Module.End.mul_apply, ← map_mul, mul_comm, ← hQQ', hQg]
      have hdg_mem : diffOp lam g ∈ expSpan := ihd Q' (diffOp lam g) hQ'_monic hQ'_deg hQ'ann
      obtain ⟨h, hh_mem, hh_eq⟩ := diffOp_surj_on_expSpan lam hdg_mem
      have hsub_ker : diffOp lam (g - h) = 0 := by
        rw [map_sub, hh_eq, sub_self]
      have hsub_mem : g - h ∈ expSpan := ker_diffOp_subset_expSpan lam hsub_ker
      have hg_eq : g = (g - h) + h := by abel
      rw [hg_eq]
      exact Submodule.add_mem _ hsub_mem hh_mem
  exact hind P.natDegree P f hP_monic rfl hP_ann

/-- Key derivation `derivMap` on `expSpan`: sends `b λ k` to `λ` if `k = 0`, else `0`. -/
private noncomputable def derivMap : expSpan →ₗ[ℂ] ℂ :=
  (Module.Basis.span b_linearIndependent).constr ℂ (fun p : ℂ × ℕ => if p.2 = 0 then p.1 else 0)

private lemma derivMap_b (lam : ℂ) (k : ℕ) :
    derivMap ⟨b lam k, b_mem_expSpan lam k⟩ = if k = 0 then lam else 0 := by
  have h : (⟨b lam k, b_mem_expSpan lam k⟩ : expSpan) =
      Module.Basis.span b_linearIndependent (lam, k) := by
    apply Subtype.ext
    simp [Module.Basis.span_apply]
  rw [h, derivMap, Module.Basis.constr_basis]

private lemma hmul_mem_expSpan {f g : ℕ → ℂ} (hf : f ∈ expSpan) (hg : g ∈ expSpan) :
    hmul f g ∈ expSpan := by
  have hmul_add_left : ∀ x y z : ℕ → ℂ, hmul (x + y) z = hmul x z + hmul y z := by
    intro x y z; funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_smul_left : ∀ (a : ℂ) (x z : ℕ → ℂ), hmul (a • x) z = a • hmul x z := by
    intro a x z; funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_zero_left : ∀ z : ℕ → ℂ, hmul 0 z = 0 := by
    intro z; funext n; simp [hmul]
  have hmul_add_right : ∀ x y z : ℕ → ℂ, hmul x (y + z) = hmul x y + hmul x z := by
    intro x y z; funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_smul_right : ∀ (a : ℂ) (x z : ℕ → ℂ), hmul x (a • z) = a • hmul x z := by
    intro a x z; funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_zero_right : ∀ x : ℕ → ℂ, hmul x 0 = 0 := by
    intro x; funext n; simp [hmul]
  refine Submodule.span_induction ?_ (by rw [hmul_zero_left]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [hmul_add_left]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [hmul_smul_left]; exact Submodule.smul_mem _ a hx) hf
  rintro _ ⟨⟨lam, k⟩, rfl⟩
  refine Submodule.span_induction ?_ (by rw [hmul_zero_right]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [hmul_add_right]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [hmul_smul_right]; exact Submodule.smul_mem _ a hx) hg
  rintro _ ⟨⟨mu, l⟩, rfl⟩
  rw [hmul_b]
  exact b_mem_expSpan (lam + mu) (k + l)

private lemma derivMap_hmul {f g : ℕ → ℂ} (hf : f ∈ expSpan) (hg : g ∈ expSpan) :
    derivMap ⟨hmul f g, hmul_mem_expSpan hf hg⟩ =
      derivMap ⟨f, hf⟩ * g 0 + f 0 * derivMap ⟨g, hg⟩ := by
  have hmul_add_left : ∀ x y z : ℕ → ℂ, hmul (x + y) z = hmul x z + hmul y z := by
    intro x y z; funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_smul_left : ∀ (a : ℂ) (x z : ℕ → ℂ), hmul (a • x) z = a • hmul x z := by
    intro a x z; funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_zero_left : ∀ z : ℕ → ℂ, hmul 0 z = 0 := by
    intro z; funext n; simp [hmul]
  have hmul_add_right : ∀ x y z : ℕ → ℂ, hmul x (y + z) = hmul x y + hmul x z := by
    intro x y z; funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_smul_right : ∀ (a : ℂ) (x z : ℕ → ℂ), hmul x (a • z) = a • hmul x z := by
    intro a x z; funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_zero_right : ∀ x : ℕ → ℂ, hmul x 0 = 0 := by
    intro x; funext n; simp [hmul]
  refine Submodule.span_induction (p := fun x hx =>
      derivMap ⟨hmul x g, hmul_mem_expSpan hx hg⟩ =
        derivMap ⟨x, hx⟩ * g 0 + x 0 * derivMap ⟨g, hg⟩)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨lam, k⟩, rfl⟩
    refine Submodule.span_induction (p := fun y hy =>
        derivMap ⟨hmul (b lam k) y, hmul_mem_expSpan (b_mem_expSpan lam k) hy⟩ =
          derivMap ⟨b lam k, b_mem_expSpan lam k⟩ * y 0 + (b lam k 0) * derivMap ⟨y, hy⟩)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨mu, l⟩, rfl⟩
      have heq : (⟨hmul (b lam k) (b mu l), hmul_mem_expSpan (b_mem_expSpan lam k) (b_mem_expSpan mu l)⟩ : expSpan) =
          ⟨b (lam + mu) (k + l), b_mem_expSpan (lam + mu) (k + l)⟩ := Subtype.ext (hmul_b lam mu k l)
      dsimp only
      rw [heq, derivMap_b, derivMap_b, derivMap_b, b_zero_apply, b_zero_apply]
      cases k <;> cases l <;> simp
    · simp only [hmul_zero_right, Pi.zero_apply, mul_zero]
      have h0 : (⟨(0 : ℕ → ℂ), Submodule.zero_mem _⟩ : expSpan) = 0 := rfl
      rw [h0, map_zero, mul_zero, zero_add]
    · intro x y hx hy ihx ihy
      have h1 : (⟨hmul (b lam k) (x + y), hmul_mem_expSpan (b_mem_expSpan lam k) (Submodule.add_mem _ hx hy)⟩ : expSpan) =
          ⟨hmul (b lam k) x, hmul_mem_expSpan (b_mem_expSpan lam k) hx⟩ +
          ⟨hmul (b lam k) y, hmul_mem_expSpan (b_mem_expSpan lam k) hy⟩ := Subtype.ext (hmul_add_right _ _ _)
      have h2 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : expSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h1, map_add, ihx, ihy, h2, map_add, Pi.add_apply]; ring
    · intro a x hx ihx
      have h1 : (⟨hmul (b lam k) (a • x), hmul_mem_expSpan (b_mem_expSpan lam k) (Submodule.smul_mem _ a hx)⟩ : expSpan) =
          a • ⟨hmul (b lam k) x, hmul_mem_expSpan (b_mem_expSpan lam k) hx⟩ := Subtype.ext (hmul_smul_right _ _ _)
      have h2 : (⟨a • x, Submodule.smul_mem _ a hx⟩ : expSpan) = a • ⟨x, hx⟩ := rfl
      rw [h1, map_smul, ihx, h2, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  · simp only [hmul_zero_left, Pi.zero_apply, zero_mul]
    have h0 : (⟨(0 : ℕ → ℂ), Submodule.zero_mem _⟩ : expSpan) = 0 := rfl
    rw [h0, map_zero, zero_mul, zero_add]
  · intro x y hx hy ihx ihy
    have h1 : (⟨hmul (x + y) g, hmul_mem_expSpan (Submodule.add_mem _ hx hy) hg⟩ : expSpan) =
        ⟨hmul x g, hmul_mem_expSpan hx hg⟩ + ⟨hmul y g, hmul_mem_expSpan hy hg⟩ :=
      Subtype.ext (hmul_add_left _ _ _)
    have h2 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : expSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h1, map_add, ihx, ihy, h2, map_add, Pi.add_apply]; ring
  · intro a x hx ihx
    have h1 : (⟨hmul (a • x) g, hmul_mem_expSpan (Submodule.smul_mem _ a hx) hg⟩ : expSpan) =
        a • ⟨hmul x g, hmul_mem_expSpan hx hg⟩ := Subtype.ext (hmul_smul_left _ _ _)
    have h2 : (⟨a • x, Submodule.smul_mem _ a hx⟩ : expSpan) = a • ⟨x, hx⟩ := rfl
    rw [h1, map_smul, ihx, h2, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma npow_subset_expSpan (j : ℕ) : npow ℂ j ≤ expSpan := by
  induction j with
  | zero =>
    unfold npow
    rw [Submodule.span_le]
    intro f hf
    exact linRec_mem_expSpan hf
  | succ j ih =>
    unfold npow
    rw [Submodule.span_le]
    rintro x ⟨g, h, hg_rec, _, hh_mem, rfl⟩
    exact hmul_mem_expSpan (linRec_mem_expSpan hg_rec) (ih hh_mem)

private lemma npow_one_zero (f : ℕ → ℂ) (hf : f ∈ npow ℂ 1) : f 0 = 0 := by
  unfold npow at hf
  refine Submodule.span_induction ?_ rfl
    (fun x y _ _ hx hy => by simp [hx, hy])
    (fun a x _ hx => by simp [hx]) hf
  rintro x ⟨g, h, _, hg0, _, rfl⟩
  simp [hmul, hg0]

private lemma derivMap_eq_zero_of_mem_npow_two {f : ℕ → ℂ} (hf : f ∈ npow ℂ 2) :
    derivMap ⟨f, npow_subset_expSpan 2 hf⟩ = 0 := by
  unfold npow at hf
  refine Submodule.span_induction (p := fun x hx =>
      derivMap ⟨x, npow_subset_expSpan 2 hx⟩ = 0) ?_ ?_ ?_ ?_ hf
  · rintro x ⟨g, h, hg_rec, hg0, hh1, rfl⟩
    have hh0 : h 0 = 0 := npow_one_zero h hh1
    have hgm : g ∈ expSpan := linRec_mem_expSpan hg_rec
    have hhm : h ∈ expSpan := npow_subset_expSpan 1 hh1
    rw [derivMap_hmul hgm hhm, hg0, hh0, mul_zero, zero_mul, add_zero]
  · change derivMap 0 = 0; exact map_zero _
  · intro x y hx hy ihx ihy
    have hadd : (⟨x + y, npow_subset_expSpan 2 (Submodule.add_mem _ hx hy)⟩ : expSpan) =
        ⟨x, npow_subset_expSpan 2 hx⟩ + ⟨y, npow_subset_expSpan 2 hy⟩ := rfl
    rw [hadd, map_add, ihx, ihy, add_zero]
  · intro a x hx ihx
    have hsmul : (⟨a • x, npow_subset_expSpan 2 (Submodule.smul_mem _ a hx)⟩ : expSpan) =
        a • ⟨x, npow_subset_expSpan 2 hx⟩ := rfl
    rw [hsmul, map_smul, ihx, smul_zero]

/-- Any sequence vanishing on `0, ..., i - 1` lies in `mpow ℂ i`. -/
private lemma mem_mpow_of_vanish : ∀ (i : ℕ) (f : ℕ → ℂ),
    (∀ n < i, f n = 0) → f ∈ mpow ℂ i := by
  intro i
  induction i with
  | zero =>
    intro f _; trivial
  | succ i ih =>
    intro f hf
    let e0 : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    let g : ℕ → ℂ := fun n => f (n + 1) / ((n + 1 : ℕ) : ℂ)
    have hprod : f = hmul e0 g := by
      funext n
      cases n with
      | zero =>
        simp [hmul, e0, hf 0 (Nat.succ_pos i)]
      | succ n =>
        unfold hmul
        rw [Finset.sum_eq_single 1]
        · have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          simp only [e0, ite_true, mul_one, Nat.choose_one_right, Nat.add_sub_cancel, g]
          exact (mul_div_cancel₀ _ hne).symm
        · intro k _ hk1
          simp [e0, hk1]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hg_mem : g ∈ mpow ℂ i := ih g fun n hn => by
      simp [g, hf (n + 1) (by omega)]
    unfold mpow
    exact Submodule.subset_span ⟨e0, g, by simp [e0], hg_mem, hprod⟩

end OMA.Mo263964Disproof

open OMA.S_mo_263964 OMA.Mo263964Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := by
  intro hmain
  obtain ⟨_, h2⟩ := hmain ℂ
  obtain ⟨i, hi⟩ := h2 2
  -- Witness f_i n = if n < i then 0 else 1 = b 1 0 - ∑ k < i, (k!)⁻¹ • b 0 k
  let f : ℕ → ℂ := b 1 0 - ∑ k ∈ Finset.range i, ((k.factorial : ℂ)⁻¹) • b 0 k
  have hf_val : ∀ n : ℕ, f n = if n < i then 0 else 1 := by
    intro n
    simp only [f, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b_zero_k]
    have hb1 : b 1 0 n = 1 := by simp [b]
    rw [hb1]
    by_cases hn : n < i
    · rw [if_pos hn]
      rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), sub_self]
      · intro k _ hkn
        rw [if_neg (Ne.symm hkn), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn]
      have hzero : ∑ k ∈ Finset.range i, (k.factorial : ℂ)⁻¹ * (if n = k then (k.factorial : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k < i := Finset.mem_range.mp hk
        have hne : n ≠ k := by omega
        rw [if_neg hne, mul_zero]
      rw [hzero, sub_zero]
  have hf_rec : LinRec f := by
    refine ⟨i + 1, fun j => if (j : ℕ) = i then 1 else 0, fun n => ?_⟩
    rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_self i⟩]
    · simp only [ite_true, one_mul, hf_val]
      have h1 : ¬ (n + (i + 1) < i) := by omega
      have h2 : ¬ (n + i < i) := by omega
      rw [if_neg h1, if_neg h2]
    · intro j _ hj
      have hne : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hf_mpow : f ∈ mpow ℂ i := mem_mpow_of_vanish i f fun n hn => by rw [hf_val, if_pos hn]
  have hf_npow2 : f ∈ npow ℂ 2 := hi f hf_rec hf_mpow
  have hderiv_zero : derivMap ⟨f, npow_subset_expSpan 2 hf_npow2⟩ = 0 :=
    derivMap_eq_zero_of_mem_npow_two hf_npow2
  have hderiv_one : derivMap ⟨f, npow_subset_expSpan 2 hf_npow2⟩ = 1 := by
    have hsum_mem : (∑ k ∈ Finset.range i, ((k.factorial : ℂ)⁻¹) • b 0 k) ∈ expSpan :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b_mem_expSpan 0 k)
    have hf_sub : (⟨f, npow_subset_expSpan 2 hf_npow2⟩ : expSpan) =
        ⟨b 1 0, b_mem_expSpan 1 0⟩ - ⟨∑ k ∈ Finset.range i, ((k.factorial : ℂ)⁻¹) • b 0 k, hsum_mem⟩ :=
      rfl
    have hsum_eq : (⟨∑ k ∈ Finset.range i, ((k.factorial : ℂ)⁻¹) • b 0 k, hsum_mem⟩ : expSpan) =
        ∑ k ∈ Finset.range i, ((k.factorial : ℂ)⁻¹) • (⟨b 0 k, b_mem_expSpan 0 k⟩ : expSpan) := by
      apply Subtype.ext
      simp
    rw [hf_sub, map_sub, derivMap_b, if_pos rfl, hsum_eq, map_sum]
    have h0 : ∑ k ∈ Finset.range i, derivMap (((k.factorial : ℂ)⁻¹) • (⟨b 0 k, b_mem_expSpan 0 k⟩ : expSpan)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, derivMap_b]
      cases k <;> simp
    rw [h0, sub_zero]
  rw [hderiv_one] at hderiv_zero
  exact one_ne_zero hderiv_zero

