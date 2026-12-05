import OMAStatements.S_arxiv_2408_06530

namespace OMA.S_arxiv_2408_06530

private def monomialSet {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (m : ℕ) : Set R :=
  { x | ∃ a : Fin h → ℕ, (∑ i : Fin h, a i) = m ∧ x = ∏ i : Fin h, g i ^ a i }

private lemma span_mul_span_le {R : Type} [CommRing R] (S T : Set R) (K : Ideal R)
    (h : ∀ u ∈ S, ∀ v ∈ T, u * v ∈ K) : Ideal.span S * Ideal.span T ≤ K := by
  refine Ideal.mul_le.mpr fun r hr s hs => ?_
  induction hr using Submodule.span_induction generalizing s with
  | mem u hu =>
    induction hs using Submodule.span_induction with
    | mem v hv => exact h u hu v hv
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact K.add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm u a, mul_assoc]
      exact K.mul_mem_left a hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact K.add_mem (hx s hs) (hy s hs)
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_assoc]
    exact K.mul_mem_left a (hx s hs)

private lemma ideal_pow_le_span_monomials {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) :
    ∀ m : ℕ, (Ideal.span (Set.range g)) ^ m ≤ Ideal.span (monomialSet g m) := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨fun _ => 0, by simp, by simp⟩) isUnit_one
  | succ m ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih le_rfl) ?_
    refine span_mul_span_le _ _ _ fun u hu v hv => ?_
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨j, rfl⟩
    let a' : Fin h → ℕ := Function.update a j (a j + 1)
    have ha'j : a' j = a j + 1 := Function.update_self j (a j + 1) a
    have hsum : (∑ i : Fin h, a' i) = m + 1 := by
      rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ j), ha'j]
      have her : ∑ i ∈ Finset.univ.erase j, a' i = ∑ i ∈ Finset.univ.erase j, a i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [her]
      have ha' := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
      omega
    have hprod : (∏ i : Fin h, g i ^ a i) * g j = ∏ i : Fin h, g i ^ a' i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => g i ^ a i) (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => g i ^ a' i) (Finset.mem_univ j)]
      rw [ha'j, pow_succ]
      have her : ∏ i ∈ Finset.univ.erase j, g i ^ a' i =
          ∏ i ∈ Finset.univ.erase j, g i ^ a i :=
        Finset.prod_congr rfl fun i hi => by
          dsimp only [a']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [her]
      ring
    exact Ideal.subset_span ⟨a', hsum, hprod⟩

private lemma prod_pow_mem_ideal_pow {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R)
    (b : Fin h → ℕ) (s : Finset (Fin h)) :
    ∏ i ∈ s, g i ^ b i ∈ (Ideal.span (Set.range g)) ^ (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    have hgj : g j ^ b j ∈ (Ideal.span (Set.range g)) ^ b j :=
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) (b j)
    exact Ideal.mul_mem_mul hgj ih

end OMA.S_arxiv_2408_06530

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ
  dsimp only
  set I : Ideal R := Ideal.span (Set.range g)
  set q : ℕ := p ^ e
  constructor
  · refine le_trans (OMA.S_arxiv_2408_06530.ideal_pow_le_span_monomials g _) ?_
    refine Ideal.span_le.mpr fun x hx => ?_
    rcases hx with ⟨a, ha, rfl⟩
    have hq_pos : 0 < q := pow_pos hp.pos e
    let b : Fin h → ℕ := fun i => a i / q
    let r : Fin h → ℕ := fun i => a i % q
    have hr_le : ∑ i : Fin h, r i ≤ h * (q - 1) := by
      calc ∑ i : Fin h, r i
          ≤ ∑ _i : Fin h, (q - 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hlt : a i % q < q := Nat.mod_lt (a i) hq_pos
            dsimp only [r]
            omega
        _ = h * (q - 1) := by simp
    have hsum_split : ∑ i : Fin h, a i = q * (∑ i : Fin h, b i) + ∑ i : Fin h, r i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Nat.div_add_mod (a i) q).symm
    have hqb : ℓ + 1 ≤ ∑ i : Fin h, b i := by
      have h1 : ℓ * q + h * (q - 1) + 1 = q * (∑ i : Fin h, b i) + ∑ i : Fin h, r i :=
        ha.symm.trans hsum_split
      have h2 : ℓ * q + 1 ≤ q * (∑ i : Fin h, b i) := by omega
      nlinarith
    let y : R := ∏ i : Fin h, g i ^ b i
    have hy : y ∈ I ^ (ℓ + 1) :=
      Ideal.pow_le_pow_right hqb
        (OMA.S_arxiv_2408_06530.prod_pow_mem_ideal_pow g b Finset.univ)
    have hyq : y ^ q ∈ OMA.S_arxiv_2408_06530.frobeniusPower (I ^ (ℓ + 1)) q :=
      Ideal.subset_span ⟨y, hy, rfl⟩
    have hfac : (∏ i : Fin h, g i ^ a i) = (∏ i : Fin h, g i ^ r i) * y ^ q := by
      dsimp only [y]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      dsimp only [b, r]
      rw [Nat.mul_comm (a i / q) q, Nat.add_comm]
      exact (Nat.div_add_mod (a i) q).symm
    rw [hfac]
    exact Ideal.mul_mem_left _ _ hyq
  · refine Ideal.span_le.mpr fun y hy => ?_
    rcases hy with ⟨x, hx, rfl⟩
    have hpow : x ^ q ∈ (I ^ (ℓ + 1)) ^ q := Ideal.pow_mem_pow hx q
    rwa [← pow_mul] at hpow
