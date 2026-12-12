import OMAStatements.S_arxiv_2008_08183

namespace Proof_S_arxiv_2008_08183

open OMA.S_arxiv_2008_08183
open Finset BigOperators
open scoped Classical InnerProductSpace

noncomputable section


def q5 {n k : ℕ} (u v : V n k) : ℝ :=
  if Disjoint u.val v.val then 1 else 0

def q4 (n k : ℕ) : EuclideanSpace ℝ (V n k) →ₗ[ℝ] EuclideanSpace ℝ (V n k) where
  toFun f := WithLp.toLp 2 (fun u => ∑ v, q5 u v * f v)
  map_add' f g := by
    ext u
    simp [mul_add, sum_add_distrib]
  map_smul' c f := by
    ext u
    simp [mul_left_comm _ c, mul_sum]

lemma q18 {n k : ℕ} (f : EuclideanSpace ℝ (V n k)) (u : V n k) :
    q4 n k f u = ∑ v, q5 u v * f v := rfl

lemma q10 {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℝ ι) :
    ⟪f, g⟫_ℝ = ∑ v, f v * g v := by
  simp [PiLp.inner_apply, mul_comm]

lemma q51 {n k : ℕ} (u v : V n k) : q5 u v = q5 v u := by
  simp [q5, disjoint_comm]

lemma q20 (n k : ℕ) : (q4 n k).IsSymmetric := by
  intro f g
  simp only [q10, q18, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [q51 v u]
  ring

def q8 {n k : ℕ} (t : Finset (Fin n)) : EuclideanSpace ℝ (V n k) :=
  WithLp.toLp 2 (fun v => if t ⊆ v.val then 1 else 0)

lemma q29 {n k : ℕ} (t : Finset (Fin n)) (v : V n k) :
    q8 t v = if t ⊆ v.val then 1 else 0 := rfl

lemma q26 (n k : ℕ) (s : Finset (Fin n)) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    #((univ : Finset (V n k)).filter (fun v => v.val ⊆ s ∧ P v.val)) =
    #((s.powersetCard k).filter P) := by
  refine card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard] at hv ⊢
    exact ⟨⟨hv.1, v.property⟩, hv.2⟩
  · intro v _ w _ h
    exact Subtype.ext h
  · intro v hv
    simp only [mem_filter, mem_powersetCard] at hv
    exact ⟨⟨v, hv.1.2⟩, by simp [hv.1.1, hv.2], rfl⟩

lemma q40 {n k : ℕ} (u : V n k) :
    #((univ : Finset (V n k)).filter (fun v => Disjoint u.val v.val)) = (n-k).choose k := by
  simpa [Finset.subset_compl_iff_disjoint_right, disjoint_comm, card_powersetCard, card_compl,
    u.property] using q26 n k u.valᶜ (fun _ => True)

lemma q56 {n k : ℕ} (u : V n k) :
    ∑ v, q5 u v = ((n-k).choose k : ℝ) := by
  rw [← q40 u]
  simp [q5]

lemma q66 {n : ℕ} (t u : Finset (Fin n)) :
    (∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card * (if s ⊆ u then 1 else 0)) =
      if Disjoint t u then 1 else 0 := by
  have hf : t.powerset.filter (· ⊆ u) = (t ∩ u).powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_inter_iff]
  have hh := @Finset.sum_powerset_neg_one_pow_card (Fin n) _ (t ∩ u)
  simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter, hf]
  by_cases h : Disjoint t u
  · have hi := Finset.disjoint_iff_inter_eq_empty.mp h
    simp [hi, h]
  · have hi := fun hh => h (Finset.disjoint_iff_inter_eq_empty.mpr hh)
    rw [if_neg h]
    have hz : (∑ m ∈ (t ∩ u).powerset, (-1 : ℤ) ^ m.card) = 0 := by rwa [if_neg hi] at hh
    exact_mod_cast hz

lemma q55 {n k : ℕ} (t : Finset (Fin n)) (ht : t.card ≤ k) :
    q4 n k (q8 t) =
      (((n-k-t.card).choose (k-t.card) : ℝ)) •
        ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card • q8 s := by
  ext u
  simp only [q18, q29, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [q66]
  by_cases hd : Disjoint t u.val
  · simp only [hd, if_true, mul_one]
    have hs : t ⊆ u.valᶜ := by
      simpa [Finset.subset_compl_iff_disjoint_right, disjoint_comm] using hd
    have hcard :
        #(univ.filter (fun v : V n k => Disjoint u.val v.val ∧ t ⊆ v.val)) =
          (n-k-t.card).choose (k-t.card) := by
      have hfilter :
          (univ.filter (fun v : V n k => Disjoint u.val v.val ∧ t ⊆ v.val)) =
          (univ.filter (fun v : V n k => v.val ⊆ u.valᶜ ∧ t ⊆ v.val)) := by
        ext v
        simp [Finset.subset_compl_iff_disjoint_right, disjoint_comm]
      rw [hfilter, q26 n k u.valᶜ (fun v => t ⊆ v),
        card_filter_powersetCard_subset t _ k hs ht, card_compl, u.property, Fintype.card_fin]
    simp_rw [q5, ite_mul, one_mul, zero_mul, ← ite_and, ← sum_filter]
    simpa [hcard]
  · simp only [hd, if_false, mul_zero]
    apply sum_eq_zero
    intro v _
    by_cases hv : Disjoint u.val v.val
    · have hn : ¬t ⊆ v.val := fun h => hd ((hv.symm).mono_left h)
      simp [q5, hv, hn]
    · simp [q5, hv]

lemma q68 {n k : ℕ} (u v : V n k) :
    q8 u.val v = if u = v then 1 else 0 := by
  rw [q29]
  congr 1
  apply propext
  constructor
  · intro h
    exact Subtype.ext (eq_of_subset_of_card_le h (by rw [u.property, v.property]))
  · rintro rfl
    exact Subset.rfl

lemma q30 {n k : ℕ} (u : V n k) (f : EuclideanSpace ℝ (V n k)) :
    ⟪f, q8 u.val⟫_ℝ = f u := by
  simp [q10, q68]

lemma q50 {n k : ℕ} (f : EuclideanSpace ℝ (V n k)) :
    ⟪f, q8 (∅ : Finset (Fin n))⟫_ℝ = ∑ v, f v := by
  simp [q10, q29]

lemma q53 {n k : ℕ} (f : EuclideanSpace ℝ (V n k)) (t : Finset (Fin n)) :
    ⟪f, ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card • q8 s⟫_ℝ =
      ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card * ⟪f, q8 s⟫_ℝ := by
  rw [inner_sum]
  simp [real_inner_smul_right]

lemma q23 {n k : ℕ} {c : ℝ} {f : EuclideanSpace ℝ (V n k)}
    (hf : q4 n k f = c • f) (hnz : f ≠ 0) :
    ∃ j ≤ k, c = (-1 : ℝ)^j * ((n-k-j).choose (k-j) : ℝ) ∧
      (j = 0 → (∑ v, f v) ≠ 0) := by
  have hex : ∃ j : ℕ, ∃ t : Finset (Fin n), t.card = j ∧ ⟪f, q8 t⟫_ℝ ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra! h
      apply hnz
      ext i
      simp [h i]
    exact ⟨k, u.val, u.property, by rwa [q30]⟩
  let j := Nat.find hex
  obtain ⟨t, ht, hft⟩ := Nat.find_spec hex
  have hj : j ≤ k := by
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra! h
      apply hnz
      ext i
      simp [h i]
    exact Nat.find_min' hex ⟨u.val, u.property, by rwa [q30]⟩
  refine ⟨j, hj, ?_, ?_⟩
  · have h := q20 n k f (q8 t)
    rw [hf, real_inner_smul_left, q55 t (ht.trans_le hj),
      real_inner_smul_right, q53] at h
    have hs : (∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card * ⟪f, q8 s⟫_ℝ) =
        (-1 : ℝ) ^ t.card * ⟪f, q8 t⟫_ℝ := by
      apply sum_eq_single t
      · intro s hs hne
        have hl : s.card < j := by
          rw [← show t.card = j from ht]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)
        have hz : ⟪f, q8 s⟫_ℝ = 0 := by
          by_contra hh
          exact Nat.find_min hex hl ⟨s, rfl, hh⟩
        rw [hz, mul_zero]
      · simp
    rw [hs, ht, ← mul_assoc] at h
    exact (mul_right_cancel₀ hft h).trans (mul_comm _ _)
  · intro h0
    have het : t = ∅ := card_eq_zero.mp (ht.trans h0)
    rwa [het, q50] at hft

def ones (ι : Type*) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => 1)

lemma q33 (n k : ℕ) :
    q4 n k (ones (V n k)) = ((n-k).choose k : ℝ) • ones (V n k) := by
  ext v
  simp [q18, ones, q56]

lemma q47 {n k j : ℕ} (hn : 2*k ≤ n) (hj : j ≤ k) (hj' : 0 < j) :
    (n-k-j).choose (k-j) ≤ (n-k-1).choose (k-1) := by
  rw [← Nat.choose_symm (show k-j ≤ n-k-j by omega),
    ← Nat.choose_symm (show k-1 ≤ n-k-1 by omega),
    show n-k-j-(k-j) = n-k-k by omega,
    show n-k-1-(k-1) = n-k-k by omega]
  exact Nat.choose_le_choose _ (by omega)

lemma q37 {n k : ℕ} (hn : 2*k ≤ n) {c : ℝ}
    {f : EuclideanSpace ℝ (V n k)} (hf : q4 n k f = c • f) (hnz : f ≠ 0) :
    -((n-k-1).choose (k-1) : ℝ) ≤ c ∧
      (c ≤ ((n-k-1).choose (k-1) : ℝ) ∨ c = ((n-k).choose k : ℝ)) := by
  obtain ⟨j, hj, rfl, _⟩ := q23 hf hnz
  by_cases h : j = 0
  · subst j
    simp only [pow_zero, one_mul, Nat.sub_zero, or_true, and_true]
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  have hcomp : ((n-k-j).choose (k-j) : ℝ) ≤ ((n-k-1).choose (k-1) : ℝ) := by
    exact_mod_cast q47 hn hj (Nat.pos_of_ne_zero h)
  have ha : |(-1 : ℝ)^j * ((n-k-j).choose (k-j) : ℝ)| ≤ ((n-k-1).choose (k-1) : ℝ) := by
    simpa using hcomp
  exact ⟨(abs_le.mp ha).1, Or.inl (abs_le.mp ha).2⟩

lemma q39 {n k : ℕ} (hk : 0 < k) (hn : 2*k+1 ≤ n)
    (f : EuclideanSpace ℝ (V n k))
    (hf : q4 n k f = ((n-k).choose k : ℝ) • f) :
    ∃ c : ℝ, f = c • ones (V n k) := by
  let N : ℝ := Fintype.card (V n k)
  have hN : N ≠ 0 := by
    have hv : Nonempty (V n k) := by
      obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty.mpr
        (show k ≤ #(univ : Finset (Fin n)) by simpa using (show k ≤ n by omega)))
      exact ⟨⟨s, (mem_powersetCard.mp hs).2⟩⟩
    change (Fintype.card (V n k) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (V n k) ≠ 0)
  let c := (∑ v, f v) / N
  refine ⟨c, ?_⟩
  let g := f - c • ones (V n k)
  have hg : q4 n k g = ((n-k).choose k : ℝ) • g := by
    simp [g, hf, q33, smul_sub, smul_comm c]
  have hsum : ∑ v, g v = 0 := by
    simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, mul_one,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    change (∑ v, f v) - N*c = 0
    rw [mul_comm N, show c*N = ∑ v, f v from div_mul_cancel₀ _ hN, sub_self]
  by_contra hne
  have hg0 : g ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  obtain ⟨j, hj, he, hz⟩ := q23 hg hg0
  have hj' : 0 < j := Nat.pos_of_ne_zero (fun h => hz h hsum)
  have hc : ((n-k-j).choose (k-j) : ℝ) ≤ ((n-k-1).choose (k-1) : ℝ) := by
    exact_mod_cast q47 (by omega : 2*k ≤ n) hj hj'
  have hlt : (n-k-1).choose (k-1) < (n-k).choose k := by
    have hkp : 0 < k := by omega
    have hp : 0 < (n-k-1).choose k := Nat.choose_pos (by omega)
    have hpasc := Nat.choose_succ_succ (n-k-1) (k-1)
    rw [show (n-k-1).succ = n-k by omega, show (k-1).succ = k by omega] at hpasc
    omega
  have hltR : ((n-k-1).choose (k-1) : ℝ) < ((n-k).choose k : ℝ) := by exact_mod_cast hlt
  have habs := congrArg abs he
  simp at habs
  exact hlt.not_ge (by simpa [← habs] using (show (n-k-j).choose (k-j) ≤ (n-k-1).choose (k-1) by exact_mod_cast hc))

lemma q35 {n k : ℕ} (hk : 0 < k) (hn : 2*k+1 ≤ n) (f : EuclideanSpace ℝ (V n k)) :
    let b : ℝ := (n-k-1).choose (k-1);
    -b * ⟪f, f⟫_ℝ ≤ ⟪f, q4 n k f⟫_ℝ ∧
      ((∑ v, f v) = 0 → ⟪f, q4 n k f⟫_ℝ ≤ b * ⟪f, f⟫_ℝ) := by
  dsimp only
  let h := q20 n k
  let B := h.eigenvectorBasis rfl
  let e := h.eigenvalues rfl
  have H (i) : q4 n k (B i) = e i • B i := h.apply_eigenvectorBasis rfl i
  have Hnz (i) : B i ≠ 0 := (h.hasEigenvector_eigenvectorBasis rfl i).2
  have hquad : ⟪f, q4 n k f⟫_ℝ = ∑ i, e i * (B.repr f i)^2 := by
    rw [← B.repr.inner_map_map f (q4 n k f), q10]
    apply sum_congr rfl
    intro i _
    rw [show B.repr (q4 n k f) i = e i * B.repr f i from
      h.eigenvectorBasis_apply_self_apply rfl f i]
    ring
  rw [hquad, ← B.repr.inner_map_map f f, q10, mul_sum]
  refine ⟨sum_le_sum (fun i _ => ?_), fun hsum => ?_⟩
  · have he := (q37 (by omega : 2*k ≤ n) (H i) (Hnz i)).1
    simpa [pow_two] using mul_le_mul_of_nonneg_right he (mul_self_nonneg (B.repr f i))
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rcases (q37 (by omega : 2*k ≤ n) (H i) (Hnz i)).2 with hi | hi
    · simpa [pow_two] using mul_le_mul_of_nonneg_right hi (mul_self_nonneg (B.repr f i))
    · obtain ⟨c,hc⟩ := q39 hk hn (B i) (hi ▸ H i)
      have hzero : B.repr f i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, hc, real_inner_smul_left, q10]
        simp [ones, hsum]
      simp [hzero]

def q7 {ι : Type*} (s : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun v => if v ∈ s then 1 else 0

lemma q12 {ι : Type*} (s : Finset ι) (v : ι) :
    q7 s v = if v ∈ s then 1 else 0 := rfl

lemma q16 {ι : Type*} [Fintype ι] (s : Finset ι) :
    ∑ v, q7 s v = (s.card : ℝ) := by
  simp [q12]

lemma q28 {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι) (s : Finset ι) :
    ⟪q7 s, f⟫_ℝ = ∑ v ∈ s, f v := by
  simp [q10, q12, ite_mul, ← sum_filter]

lemma q25 {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι) :
    ⟪ones ι, f⟫_ℝ = ∑ v, f v := by simp [q10, ones]

lemma q15 {ι : Type*} [Fintype ι] (s : Finset ι) :
    ⟪q7 s, q7 s⟫_ℝ = (s.card : ℝ) := by
  rw [q28]
  simp [q12]

def q1 {n k : ℕ} (s t : Finset (V n k)) : ℝ :=
  ∑ u ∈ s, ∑ v ∈ t, q5 u v

lemma q67 {n k : ℕ} (s t : Finset (V n k)) :
    q1 s t = q1 t s := by
  unfold q1
  rw [sum_comm]
  exact sum_congr rfl (fun v _ => sum_congr rfl (fun u _ => q51 u v))

lemma q9 {n k : ℕ} (s t : Finset (V n k)) :
    ⟪q7 s, q4 n k (q7 t)⟫_ℝ = q1 s t := by
  simp [q28, q18, q12, mul_ite, ← sum_filter, q1]

lemma q13 {n k : ℕ} (s : Finset (V n k)) :
    q1 s sᶜ = ((n-k).choose k : ℝ) * s.card - q1 s s := by
  have h (u : V n k) : (∑ v ∈ s, q5 u v) + (∑ v ∈ sᶜ, q5 u v) =
      ((n-k).choose k : ℝ) := by
    rw [sum_add_sum_compl, q56]
  unfold q1
  simp_rw [eq_sub_iff_add_eq, add_comm (∑ u ∈ s, ∑ v ∈ sᶜ, q5 u v),
    ← sum_add_distrib, h, sum_const, nsmul_eq_mul, mul_comm]

lemma q22 {n k : ℕ} (s t : Finset (V n k)) : 0 ≤ q1 s t := by
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  unfold q5
  split <;> norm_num

lemma q49 {n k : ℕ} (hk : 0 < k) (s : Finset (V n k)) :
    q1 s s ≤ (s.card : ℝ) * ((s.card : ℝ) - 1) := by
  have hself (u : V n k) : q5 u u = 0 := by
    rw [q5, if_neg]
    simpa [← card_eq_zero, u.property] using hk.ne'
  have h (u : V n k) (hu : u ∈ s) : (∑ v ∈ s, q5 u v) ≤ (s.card : ℝ) - 1 := by
    rw [← sum_erase_add _ _ hu, hself, add_zero, ← Nat.cast_one,
      ← Nat.cast_sub (card_pos.mpr ⟨u, hu⟩), ← card_erase_of_mem hu]
    exact (sum_le_sum fun v (_ : v ∈ s.erase u) => show q5 u v ≤ 1 by
      unfold q5
      split <;> norm_num).trans_eq (by simp)
  exact (sum_le_sum h).trans_eq (by simp [nsmul_eq_mul]; ring)

lemma q52 {n k : ℕ} (s : Finset (V n k)) :
    q1 s s ≤ ((n-k).choose k : ℝ) * s.card := by
  have h := q22 s sᶜ
  rw [q13] at h
  linarith

lemma q34 {n k : ℕ} (f : EuclideanSpace ℝ (V n k)) :
    ⟪ones (V n k), q4 n k f⟫_ℝ = ((n-k).choose k : ℝ) * ∑ v, f v := by
  rw [← q20 n k, q33, real_inner_smul_left, q25]

lemma q41 {n k : ℕ} (hk : 0 < k) (hn : 2*k+1 ≤ n)
    (s : Finset (V n k)) :
    let N : ℝ := Fintype.card (V n k)
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    (d-b) * (s.card : ℝ) * (N - s.card) ≤ N * q1 s sᶜ := by
  dsimp only
  by_cases hN : Fintype.card (V n k) = 0
  · have hcard : s.card = 0 := by have := card_le_univ (s := s); omega
    simp [hN, hcard]
  let N : ℝ := Fintype.card (V n k)
  let m : ℝ := s.card
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let c : ℝ := m/N
  have hN' : 0 < N := by
    change 0 < (Fintype.card (V n k) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hc : c * N = m := div_mul_cancel₀ m hN'.ne'
  let f := q7 s - c • ones (V n k)
  have hs : ∑ v, f v = 0 := by
    simp only [f, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, PiLp.toLp_apply,
      mul_one, sum_sub_distrib, q16, sum_const, nsmul_eq_mul]
    change m - N*c = 0
    rw [mul_comm N, hc, sub_self]
  have h := (q35 hk hn f).2 hs
  change ⟪f, q4 n k f⟫_ℝ ≤ b * ⟪f, f⟫_ℝ at h
  have hx : ⟪q7 s, ones (V n k)⟫_ℝ = m := by
    rw [real_inner_comm, q25, q16]
  have hy : ⟪ones (V n k), q7 s⟫_ℝ = m := by
    rw [q25, q16]
  have hz : ⟪ones (V n k), ones (V n k)⟫_ℝ = N := by
    rw [q25]
    simp [ones, N]
  have hsq : ⟪f, f⟫_ℝ = m - c*m := by
    simp only [f, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hx, hy, hz, q15, ← show (s.card : ℝ) = m from rfl]
    nlinarith [congrArg (fun x : ℝ => c*x) hc]
  have hquad : ⟪f, q4 n k f⟫_ℝ = q1 s s - d*c*m := by
    simp only [f, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, q9, q34,
      q33, q16, hx, hz, ← show (s.card : ℝ) = m from rfl,
      ← show ((n-k).choose k : ℝ) = d from rfl]
    nlinarith [congrArg (fun x : ℝ => d*c*x) hc]
  rw [hquad, hsq] at h
  rw [q13]
  change (d-b)*m*(N-m) ≤ N*(d*m-q1 s s)
  have hp := mul_le_mul_of_nonneg_right h hN'.le
  nlinarith [congrArg (fun x : ℝ => d*m*x) hc, congrArg (fun x : ℝ => b*m*x) hc]

lemma q46 {n k : ℕ} (hn : n = 2*k+1)
    {v w a b : V n k} (hne : v ≠ w)
    (hav : Disjoint a.val v.val) (haw : Disjoint a.val w.val)
    (hbv : Disjoint b.val v.val) (hbw : Disjoint b.val w.val) : a = b := by
  let t := v.val ∪ w.val
  have ht : k < t.card := by
    rw [← v.property]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
    intro h
    have hw : w.val ⊆ v.val := h ▸ subset_union_right
    exact hne (Subtype.ext (eq_of_subset_of_card_le hw (by rw [w.property, v.property])).symm)
  have ht' : tᶜ.card ≤ k := by rw [card_compl, Fintype.card_fin]; omega
  have ha : a.val ⊆ tᶜ := by
    rw [subset_compl_iff_disjoint_right, show t = v.val ∪ w.val from rfl, disjoint_union_right]
    exact ⟨hav, haw⟩
  have hb : b.val ⊆ tᶜ := by
    rw [subset_compl_iff_disjoint_right, show t = v.val ∪ w.val from rfl, disjoint_union_right]
    exact ⟨hbv, hbw⟩
  exact Subtype.ext ((eq_of_subset_of_card_le ha (by rwa [a.property])).trans
    (eq_of_subset_of_card_le hb (by rwa [b.property])).symm)

lemma q58 {n k : ℕ} (hn : n = 2*k+1) (s : Finset (V n k)) :
    5 * q1 s s ≤ (s.card : ℝ) * (s.card + 9) := by
  let a (u : V n k) := ∑ v ∈ s, q5 u v
  let T (u v w : V n k) := if v = w then 0 else q5 u v * q5 u w
  have hT (u v w) :
      T u v w = q5 u v * q5 u w - if v = w then q5 u v else 0 := by
    by_cases h : v = w
    · subst w
      simp only [T, if_true]
      unfold q5
      split <;> norm_num
    · simp [T, h]
  have h1 (u) : (∑ v ∈ s, ∑ w ∈ s, T u v w) = (a u)^2 - a u := by
    simp_rw [hT, sum_sub_distrib]
    rw [show (∑ v ∈ s, ∑ w ∈ s, if v = w then q5 u v else 0) = a u by
      apply sum_congr rfl
      intro v hv
      simp [hv]]
    simp [a, ← mul_sum, ← sum_mul, pow_two]
  have h2 (v w) : (∑ u ∈ s, T u v w) ≤ 1 := by
    by_cases h : v = w
    · simp [T, h]
    simp only [T, h, if_false]
    have ht : (∑ u ∈ s, q5 u v * q5 u w) =
        (#(s.filter (fun u => Disjoint u.val v.val ∧ Disjoint u.val w.val)) : ℝ) := by
      simp_rw [q5, ite_mul, one_mul, zero_mul, ← ite_and, ← sum_filter]
      simp
    have hc : #(s.filter (fun u => Disjoint u.val v.val ∧ Disjoint u.val w.val)) ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨hav,haw⟩ := (mem_filter.mp ha).2
      obtain ⟨hbv,hbw⟩ := (mem_filter.mp hb).2
      exact q46 hn h hav haw hbv hbw
    rw [ht]
    exact_mod_cast hc
  have h3 : (∑ u ∈ s, ((a u)^2 - a u)) ≤ (s.card : ℝ) * s.card := by
    simp_rw [← h1]
    rw [sum_comm (s := s) (t := s)]
    apply le_trans ?_ (show (∑ v ∈ s, ∑ w ∈ s, (1 : ℝ)) ≤ _ by simp [nsmul_eq_mul])
    apply sum_le_sum
    intro v hv
    rw [sum_comm]
    exact sum_le_sum (fun w _ => h2 v w)
  have h4 : 5 * q1 s s - 9 * (s.card : ℝ) ≤ (∑ u ∈ s, ((a u)^2 - a u)) := by
    rw [show q1 s s = ∑ u ∈ s, a u from rfl, mul_sum,
      show 9 * (s.card : ℝ) = ∑ _ ∈ s, (9 : ℝ) by simp [nsmul_eq_mul, mul_comm],
      ← sum_sub_distrib]
    exact sum_le_sum (fun u _ => by nlinarith [sq_nonneg (a u - 3)])
  linarith

lemma q21 (w k : ℕ) (hk : 0 < k) (hw : 0 < w) :
    ((w.choose k : ℝ) * k) = (w : ℝ) * ((w-1).choose (k-1) : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (w-1) (k-1)
  rw [show w-1+1 = w by omega, show k-1+1 = k by omega] at h
  exact_mod_cast h.symm

lemma q44 (n k : ℕ) : Fintype.card (V n k) = n.choose k := by
  have h := q26 n k (univ : Finset (Fin n)) (fun _ => True)
  simpa [card_powersetCard] using h

lemma q60 (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj' ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma q61 {n k : ℕ} (hn : n = 2*k+1) (hk : 5 ≤ k) :
    30*(k : ℝ) ≤ Fintype.card (V n k) := by
  have hm : (n.choose 3 : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast q60 n 3 k (by omega) (by omega)
  have h2 := Nat.choose_succ_right_eq n 1
  have h3 := Nat.choose_succ_right_eq n 2
  simp only [Nat.choose_one_right, show n-1=2*k by omega,
    show n-2=2*k-1 by omega] at h2 h3
  have htwo : (n.choose 2 : ℝ)*2 = (2*(k : ℝ)+1)*(2*k) := by
    have h2' : (n.choose 2 : ℝ)*2 = (n : ℝ) * (2*(k : ℝ)) := by exact_mod_cast h2
    have hnR : (n : ℝ) = 2*(k : ℝ)+1 := by exact_mod_cast hn
    rw [h2', hnR]
  have hthree : (n.choose 3 : ℝ)*3 = (n.choose 2 : ℝ)*(2*(k : ℝ)-1) := by
    have hh : (n.choose 3 : ℝ)*3 = (n.choose 2 : ℝ)*((2*k-1 : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hh
    exact hh
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have h90 : 90 ≤ (2*(k : ℝ)+1)*(2*k-1) := by
    nlinarith [mul_nonneg (show 0 ≤ 2*(k : ℝ)-10 by linarith)
      (show 0 ≤ 2*(k : ℝ)+10 by linarith)]
  have hh := mul_le_mul_of_nonneg_right h90 (show 0 ≤ (k : ℝ) by positivity)
  have hh2 := congrArg (fun x : ℝ => x*(2*(k : ℝ)-1)) htwo
  rw [q44]
  nlinarith only [hm, hthree, hh, hh2]

lemma q62 {n k : ℕ} (hn : 2*k+2 ≤ n) (hk : 5 ≤ k) :
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    let r : ℝ := (n-k : ℕ) / (k : ℝ)
    2*r*(d+b) < (d-b)*(d-r) := by
  dsimp only
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let r : ℝ := (n-k : ℕ) / (k : ℝ)
  change 2*r*(d+b) < (d-b)*(d-r)
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hr : r*(k : ℝ) = (n-k : ℕ) := div_mul_cancel₀ _ hk0.ne'
  have hr2 : (n-k : ℕ) ≥ (k : ℝ) + 2 := by exact_mod_cast (show k+2 ≤ n-k by omega)
  have hr1 : 1 < r := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hk0.le
    linarith
  have hd : d = r*b := by
    have h := q21 (n-k) k (by omega) (by omega)
    rw [show r*b = ((n-k : ℕ) : ℝ)*b/k by dsimp [r]; ring]
    exact (eq_div_iff hk0.ne').mpr h
  have hbNat : (k+1).choose 2 ≤ (n-k-1).choose (k-1) := by
    have hsym := Nat.choose_symm (show k-1 ≤ k+1 by omega)
    rw [show k+1-(k-1) = 2 by omega] at hsym
    rw [hsym]
    exact Nat.choose_le_choose _ (by omega)
  have hb : ((k+1).choose 2 : ℝ) ≤ b := by
    dsimp [b]
    exact_mod_cast hbNat
  have hchoose : ((k+1).choose 2 : ℝ)*2 = ((k : ℝ)+1)*k := by
    have h := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.add_sub_cancel, Nat.choose_one_right] at h
    exact_mod_cast h
  have hb2 : 2*(k : ℝ)+3 < b := by
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ)-5 by linarith)
      (show 0 ≤ (k : ℝ)+2 by linarith)]
  rw [hd]
  have hfirst : 4 ≤ (r-1)*(2*k) := by nlinarith [hr, hr2]
  have hsecond := mul_lt_mul_of_pos_left (show 2*(k : ℝ) < b-3 by linarith) (show 0 < r-1 by linarith)
  have hmul := mul_pos (mul_pos (show 0 < r by linarith only [hr1])
    (show 0 < b by linarith only [hb2, hkR]))
    (show 0 < (r-1)*(b-3)-4 by linarith)
  nlinarith only [hmul]

lemma q54 {n k : ℕ} (hk : 0 < k) (hn : 2*k+1 ≤ n)
    (s : Finset (V n k)) :
    let N : ℝ := Fintype.card (V n k)
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    ∃ t : Finset (V n k), (t.card : ℝ) = min (s.card : ℝ) (N-s.card) ∧
      (t.card : ℝ) ≤ N/2 ∧ q1 s sᶜ = q1 t tᶜ ∧
      (d-b)*(t.card : ℝ)*(N-t.card) ≤ N*q1 t tᶜ := by
  dsimp only
  have hc : ((sᶜ).card : ℝ) = Fintype.card (V n k) - (s.card : ℝ) := by
    rw [card_compl, Nat.cast_sub (card_le_univ s)]
  by_cases h : (s.card : ℝ) ≤ (Fintype.card (V n k) : ℝ) - s.card
  · exact ⟨s, (min_eq_left h).symm, by linarith, rfl, q41 hk hn s⟩
  · refine ⟨sᶜ, hc.trans (min_eq_right (le_of_lt (lt_of_not_ge h))).symm,
      by rw [hc]; linarith, ?_, q41 hk hn sᶜ⟩
    rw [compl_compl, q67]

lemma q59 {n k : ℕ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ n)
    (s : Finset (V n k)) :
    let N : ℝ := Fintype.card (V n k)
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    let r : ℝ := (n-k : ℕ) / (k : ℝ)
    d-r ≤ (s.card : ℝ) → d+1 ≤ N-s.card → r*(d+b) < q1 s sᶜ := by
  dsimp only
  let N : ℝ := Fintype.card (V n k)
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let r : ℝ := (n-k : ℕ) / (k : ℝ)
  change d-r ≤ (s.card : ℝ) → d+1 ≤ N-s.card → r*(d+b) < q1 s sᶜ
  intro hs hout
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hrp : 0 < r := by
    apply div_pos _ hkp
    exact_mod_cast (show 0 < n-k by omega)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Nat.choose_pos (show k ≤ n-k by omega))
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast (Nat.choose_pos (show k-1 ≤ n-k-1 by omega))
  change d+1 ≤ N-(s.card : ℝ) at hout
  have hN : 0 < N := by
    have hm : 0 ≤ (s.card : ℝ) := by positivity
    linarith only [hout, hd, hm]
  obtain ⟨t, ht, hhalf, heq, hbound⟩ := q54 (by omega : 0 < k) hn s
  let h : ℝ := t.card
  let e := q1 t tᶜ
  change h = min (s.card : ℝ) (N-s.card) at ht
  change h ≤ N/2 at hhalf
  change (d-b)*h*(N-h) ≤ N*e at hbound
  rw [heq]
  change r*(d+b) < e
  have hlow : d-r ≤ h := by rw [ht]; exact le_min hs (by linarith)
  by_cases ho : n = 2*k+1
  · have hd' : d = k+1 := by
      dsimp [d]
      rw [show n-k = k+1 by omega, Nat.choose_succ_self_right]
      push_cast <;> rfl
    have hb' : b = k := by
      dsimp [b]
      rw [show n-k-1 = k-1+1 by omega, Nat.choose_succ_self_right,
        show k-1+1 = k by omega]
    have hr' : r = 1+1/(k : ℝ) := by
      dsimp [r]
      rw [show n-k = k+1 by omega, Nat.cast_add, Nat.cast_one, add_div, div_self hkp.ne']
    have hv : r*(d+b) < 2*(k : ℝ)+10/3 := by
      rw [hr', hd', hb']
      have hbnd : 1/(k : ℝ) ≤ 1/5 := (div_le_div_iff_of_pos_left zero_lt_one hkp (by norm_num)).mpr hkR
      have hee : (1/(k : ℝ)) * k = 1 := div_mul_cancel₀ _ hkp.ne'
      nlinarith
    have hlow' : (k : ℝ) ≤ h := by
      by_contra! hh
      change (t.card : ℝ) < (k : ℝ) at hh
      have hnat : t.card < k := by exact_mod_cast hh
      have H : (t.card : ℝ) + 1 ≤ k := by exact_mod_cast hnat
      rw [hd', hr'] at hlow
      have hsmall : 1/(k : ℝ) < 1 := (div_lt_iff₀ hkp).mpr (by linarith)
      change (t.card : ℝ) + 1 ≤ _ at H
      linarith
    by_cases hx : h ≤ 3*(k : ℝ)
    · have hcodeg := q58 ho t
      change 5 * q1 t t ≤ h*(h+9) at hcodeg
      have hE := q13 t
      change e = d*h-q1 t t at hE
      rw [hd'] at hE
      have hp := mul_nonneg (show 0 ≤ h-k by linarith) (show 0 ≤ 4*(k : ℝ)-4-h by linarith)
      have hp' := mul_nonneg (show 0 ≤ (k : ℝ)-5 by linarith) (show 0 ≤ 4*(k : ℝ)+6 by linarith)
      linarith only [show (k : ℝ)*(4*k-4) ≤ 5*e by nlinarith only [hcodeg, hE, hp],
        show 5*(2*(k : ℝ)+10/3) < (k : ℝ)*(4*k-4) by nlinarith only [hp'], hv]
    · have hN' : 30*(k : ℝ) ≤ N := q61 ho hk
      have hmono := mul_nonneg (show 0 ≤ h-3*(k : ℝ) by linarith) (show 0 ≤ N-h-3*(k : ℝ) by linarith)
      rw [hd', hb'] at hbound
      have hb1 : 3*(k : ℝ)*(N-3*k) ≤ N*e := by nlinarith only [hbound, hmono]
      have hb2 : (27/10 : ℝ)*k*N ≤ 3*(k : ℝ)*(N-3*k) := by
        nlinarith only [mul_nonneg (show 0 ≤ N-30*(k : ℝ) by linarith) hkp.le]
      have hh := (mul_le_mul_iff_right₀ hN).mp (by simpa [mul_comm N] using hb2.trans hb1)
      linarith
  · have hgap := q62 (show 2*k+2 ≤ n by omega) hk
    change 2*r*(d+b) < (d-b)*(d-r) at hgap
    have hdb : 0 ≤ d-b := by
      have hpas := Nat.choose_succ_succ (n-k-1) (k-1)
      rw [show (n-k-1).succ = n-k by omega, show (k-1).succ = k by omega] at hpas
      have : (n-k-1).choose (k-1) ≤ (n-k).choose k := by omega
      exact sub_nonneg.mpr (by dsimp [b,d]; exact_mod_cast this)
    have h1 := mul_le_mul_of_nonneg_left hlow hdb
    have h2 := mul_nonneg (mul_nonneg hdb (show 0 ≤ h by positivity))
      (show 0 ≤ N-2*h by linarith)
    have h3 : (d-b)*h*N ≤ (2*e)*N := by nlinarith only [hbound, h2]
    have h4 := (mul_le_mul_iff_left₀ hN).mp h3
    linarith only [hgap, h1, h4]

def q0 {n k : ℕ} (b : ℝ) (f g : EuclideanSpace ℝ (V n k)) : ℝ :=
  ⟪f, q4 n k g⟫_ℝ + b*⟪f, g⟫_ℝ

lemma q11 {n k : ℕ} (b : ℝ) (f g : EuclideanSpace ℝ (V n k)) :
    q0 b f g = q0 b g f := by
  unfold q0
  rw [← q20 n k, real_inner_comm (q4 n k f), real_inner_comm f g]

lemma q27 {n k : ℕ} (b : ℝ) (f g h : EuclideanSpace ℝ (V n k)) :
    q0 b f (g-h) = q0 b f g - q0 b f h := by
  simp only [q0, map_sub, inner_sub_right]
  ring

lemma q19 {n k : ℕ} {ι : Type*} [Fintype ι] (b : ℝ)
    (f : EuclideanSpace ℝ (V n k)) (a : ι → ℝ) (g : ι → EuclideanSpace ℝ (V n k)) :
    q0 b f (∑ i, a i • g i) = ∑ i, a i * q0 b f (g i) := by
  simp only [q0, map_sum, map_smul, inner_sum, real_inner_smul_right, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma q38 {n k : ℕ} (b : ℝ) (f : EuclideanSpace ℝ (V n k)) :
    q0 b (ones (V n k)) f = (((n-k).choose k : ℝ)+b)*∑ v, f v := by
  rw [q0, q34, q25, add_mul]

lemma q48 {n k : ℕ} (b : ℝ) (F G : Finset (V n k))
    (h : G = F ∨ (Disjoint F G ∧ ∀ u ∈ F, ∀ v ∈ G, q5 u v = 0)) :
    q0 b (q7 F) (q7 G) =
      if F = G then b*(F.card : ℝ) + q1 F F else 0 := by
  rcases h with rfl | ⟨hd, hz⟩
  · rw [if_pos rfl, q0, q9, q15, add_comm]
  by_cases he : F = G
  · subst G
    rw [if_pos rfl, q0, q9, q15, add_comm]
  rw [if_neg he, q0, q9, q28]
  have hpair : q1 F G = 0 := sum_eq_zero (fun u hu => sum_eq_zero (fun v hv => hz u hu v hv))
  rw [hpair, sum_eq_zero (fun u hu => by simp [q12, fun hv => (disjoint_left.mp hd) hu hv]),
    mul_zero, add_zero]

lemma q43 {n k : ℕ} (hk : 0 < k) (hn : 2*k+1 ≤ n)
    {ι : Type*} [Fintype ι] (F : ι → Finset (V n k))
    (hne : ∀ i, (F i).Nonempty)
    (hpair : ∀ i j, i ≠ j → Disjoint (F i) (F j) ∧
      ∀ u ∈ F i, ∀ v ∈ F j, q5 u v = 0) :
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    (∑ i, (d+b)*((F i).card : ℝ)^2/(b*(F i).card+q1 (F i) (F i))) ≤
      (Fintype.card (V n k) : ℝ) := by
  dsimp only
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let N : ℝ := Fintype.card (V n k)
  let m (i : ι) : ℝ := (F i).card
  let q (i : ι) : ℝ := b*m i+q1 (F i) (F i)
  let a (i : ι) : ℝ := (d+b)*m i/q i
  let U (i : ι) := q7 (F i)
  let z := ∑ i, a i • U i
  let o := ones (V n k)
  have hb0 : 0 < b := by
    change 0 < ((n-k-1).choose (k-1) : ℝ)
    exact_mod_cast Nat.choose_pos (show k-1 ≤ n-k-1 by omega)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hm (i) : 0 < m i := by
    change 0 < ((F i).card : ℝ)
    exact_mod_cast card_pos.mpr (hne i)
  have hq (i) : 0 < q i := add_pos_of_pos_of_nonneg (mul_pos hb0 (hm i)) (q22 _ _)
  have ha (i) : a i*q i = (d+b)*m i := div_mul_cancel₀ _ (hq i).ne'
  have hdiag (i) : q0 b (U i) (U i) = q i := by
    change q0 b (q7 (F i)) (q7 (F i)) =
      b*((F i).card : ℝ)+q1 (F i) (F i)
    rw [q0, q9, q15, add_comm]
  have hoff (i j) (hij : i ≠ j) : q0 b (U i) (U j) = 0 := by
    have hp := hpair i j hij
    have he : F i ≠ F j := by
      intro hh
      obtain ⟨v,hv⟩ := hne i
      exact (disjoint_left.mp hp.1) hv (hh ▸ hv)
    simp [U, q48 b (F i) (F j) (Or.inr hp), he]
  have hz (i) : q0 b (U i) z = a i*q i := by
    change q0 b (U i) (∑ j, a j • U j) = _
    rw [q19, ← hdiag]
    apply sum_eq_single i
    · exact fun j _ hj => by rw [hoff i j hj.symm, mul_zero]
    · simp
  have hoo : q0 b o o = (d+b)*N := by
    change q0 b (ones (V n k)) (ones (V n k)) = _
    rw [q38]
    simp [ones, d, N]
  have hoz : q0 b o z = ∑ i, a i*((d+b)*m i) := by
    change q0 b o (∑ i, a i • U i) = _
    rw [q19]
    apply sum_congr rfl
    intro i _
    simp [o, q38, U, m, d, q16]
  have hzz : q0 b z z = ∑ i, a i*((d+b)*m i) := by
    change q0 b z (∑ i, a i • U i) = _
    rw [q19]
    change (∑ i, a i * q0 b z (U i)) = _
    simp_rw [q11 b z, hz, ha]
  have hP : 0 ≤ q0 b (o-z) (o-z) := by
    have hh := (q35 hk hn (o-z)).1
    change -b * ⟪o-z, o-z⟫_ℝ ≤ ⟪o-z, q4 n k (o-z)⟫_ℝ at hh
    unfold q0
    linarith only [hh]
  have hX : q0 b (o-z) (o-z) = (d+b)*N - ∑ i, a i*((d+b)*m i) := by
    calc
      q0 b (o-z) (o-z) = (q0 b o o - q0 b o z) -
          (q0 b z o - q0 b z z) := by
        rw [q11 b (o-z), q27,
          q11 b (o-z) o, q11 b (o-z) z, q27, q27]
      _ = _ := by rw [hoo, hoz, q11 b z o, hoz, hzz]; ring
  rw [hX] at hP
  have hrewrite : (∑ i, a i*((d+b)*m i)) =
      (d+b) * ∑ i, (d+b)*(m i)^2/q i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [a]
    ring
  rw [hrewrite, ← mul_sub] at hP
  change (∑ i, (d+b)*(m i)^2/q i) ≤ N
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (add_pos_of_nonneg_of_pos hd0 hb0)).mp hP)

lemma q64 {n k : ℕ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ n)
    (s : Finset (V n k)) (hs : s.Nonempty) :
    let N : ℝ := Fintype.card (V n k)
    let d : ℝ := (n-k).choose k
    let b : ℝ := (n-k-1).choose (k-1)
    let r : ℝ := (n-k : ℕ)/(k : ℝ)
    d+1 ≤ N-s.card →
    (s.card : ℝ)+r ≤ (d+b)*(s.card : ℝ)^2/(b*s.card+q1 s s) ∧
      (1 < s.card → (s.card : ℝ)+r < (d+b)*(s.card : ℝ)^2/(b*s.card+q1 s s)) := by
  dsimp only
  intro hout
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let r : ℝ := (n-k : ℕ)/(k : ℝ)
  let m : ℝ := s.card
  let j := q1 s s
  have hm : 0 < m := by change 0 < (s.card : ℝ); exact_mod_cast card_pos.mpr hs
  have hb : 0 < b := by
    change 0 < ((n-k-1).choose (k-1) : ℝ)
    exact_mod_cast Nat.choose_pos (show k-1 ≤ n-k-1 by omega)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < r := by apply div_pos _ hk0; exact_mod_cast (show 0 < n-k by omega)
  have hd : d = r*b := by
    have h := q21 (n-k) k (by omega) (by omega)
    rw [show r*b = ((n-k : ℕ) : ℝ)*b/k by dsimp [r]; ring]
    exact (eq_div_iff hk0.ne').mpr h
  have hj : 0 ≤ j := q22 s s
  have hj' : j ≤ m*(m-1) := q49 (by omega) s
  have hq : 0 < b*m+j := add_pos_of_pos_of_nonneg (mul_pos hb hm) hj
  change m+r ≤ (d+b)*m^2/(b*m+j) ∧ (1 < s.card → m+r < (d+b)*m^2/(b*m+j))
  by_cases he : s.card = 1
  · have hm' : m = 1 := by simp [m, he]
    have hj0 : j = 0 := by rw [hm'] at hj'; linarith
    refine ⟨(le_div_iff₀ hq).mpr ?_, by simp [he]⟩
    rw [hm', hj0, hd]
    ring_nf <;> exact le_rfl
  have hmn : 1 < s.card := by have := card_pos.mpr hs; omega
  have hm1 : 1 < m := by change (1 : ℝ) < (s.card : ℝ); exact_mod_cast hmn
  suffices hh : (m+r)*(b*m+j) < (d+b)*m^2 by
    exact ⟨((lt_div_iff₀ hq).mpr hh).le, fun _ => (lt_div_iff₀ hq).mpr hh⟩
  by_cases hsmall : m < d-r
  · have hp := mul_le_mul_of_nonneg_left hj' (show 0 ≤ m+r by positivity)
    have hpos := mul_pos (mul_pos hm (sub_pos.mpr hm1)) (show 0 < d-m-r by linarith)
    have hrel := congrArg (fun x : ℝ => m*x) hd
    nlinarith only [hp, hpos, hrel]
  · have hE := q59 hk hn s (le_of_not_gt hsmall) hout
    rw [q13] at hE
    change r*(d+b) < d*m-j at hE
    have hE' := mul_lt_mul_of_pos_left hE hm
    have hJ : j ≤ d*m := q52 s
    have hh := mul_le_mul_of_nonneg_left hJ hr.le
    have hrel := congrArg (fun x : ℝ => m*x) hd
    nlinarith only [hE', hh, hrel]

lemma q24 {n k : ℕ} (hk : 0 < k) (u v : V n k) :
    (kneser n k).Adj u v ↔ Disjoint u.val v.val := by
  rw [kneser, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2.elim id (fun hv => hv.symm), fun h => ⟨?_, Or.inl h⟩⟩
  rintro rfl
  have hz : u.val = ∅ := by simpa using h
  have hc := u.property
  rw [hz, card_empty] at hc
  omega

abbrev q3 {n k : ℕ} (S : Set (V n k)) :=
  ((kneser n k).induce Sᶜ).ConnectedComponent

def q2 {n k : ℕ} (S : Set (V n k)) (C : q3 S) : Finset (V n k) :=
  univ.filter fun v => ∃ hv : v ∈ Sᶜ, ((kneser n k).induce Sᶜ).connectedComponentMk ⟨v,hv⟩ = C

lemma q6 {n k : ℕ} {S : Set (V n k)} {C : q3 S} {v : V n k} :
    v ∈ q2 S C ↔
      ∃ hv : v ∈ Sᶜ, ((kneser n k).induce Sᶜ).connectedComponentMk ⟨v,hv⟩ = C := by
  simp [q2]

lemma q14 {n k : ℕ} {S : Set (V n k)} (C : q3 S) :
    (q2 S C).Nonempty := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ u => exact ⟨u.val, q6.mpr ⟨u.property, rfl⟩⟩

lemma q17 {n k : ℕ} {S : Set (V n k)} (hk : 0 < k)
    {C D : q3 S} (hCD : C ≠ D) :
    Disjoint (q2 S C) (q2 S D) ∧
      ∀ u ∈ q2 S C, ∀ v ∈ q2 S D, q5 u v = 0 := by
  constructor
  · rw [disjoint_left]
    intro u hC hD
    obtain ⟨hu, hC'⟩ := q6.mp hC
    obtain ⟨_, hD'⟩ := q6.mp hD
    exact hCD (hC'.symm.trans hD')
  · intro u hu v hv
    unfold q5
    rw [if_neg]
    intro h
    obtain ⟨hu', hC⟩ := q6.mp hu
    obtain ⟨hv', hD⟩ := q6.mp hv
    have ha : ((kneser n k).induce Sᶜ).Adj ⟨u,hu'⟩ ⟨v,hv'⟩ := (q24 hk u v).mpr h
    exact hCD (hC.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha).trans hD))

lemma q45 {n k : ℕ} {S : Set (V n k)} (hk : 0 < k)
    (hc : 2 ≤ comps n k S) (C : q3 S) :
    (n-k).choose k + 1 ≤ Fintype.card (V n k) - (q2 S C).card := by
  letI : Fintype (q3 S) := Fintype.ofFinite _
  have hcard : 1 < Fintype.card (q3 S) := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  obtain ⟨D, hDC⟩ := Fintype.exists_ne_of_one_lt_card hcard C
  obtain ⟨v, hv⟩ := q14 D
  obtain ⟨hdis, hcross⟩ := q17 hk hDC
  let L : Finset (V n k) := univ.filter (fun u => Disjoint v.val u.val)
  have hL : v ∉ L := by
    simp [L, ← q24 hk]
  have hsub : insert v L ⊆ (q2 S C)ᶜ := by
    intro u hu
    rw [mem_compl]
    rcases mem_insert.mp hu with rfl | hu
    · exact fun hu => disjoint_left.mp hdis hv hu
    · intro hu'
      have hd : Disjoint v.val u.val := (mem_filter.mp hu).2
      have he := hcross v hv u hu'
      simp [q5, hd] at he
  have hh := card_le_card hsub
  rwa [card_compl, card_insert_of_notMem hL, q40 v] at hh

lemma q57 {n k : ℕ} {S : Set (V n k)} [Fintype (q3 S)] (hk : 0 < k) :
    (∑ C : q3 S, (q2 S C).card) = Sᶜ.ncard := by
  have hUnion : (univ : Finset (q3 S)).biUnion (q2 S) =
      (Set.toFinite Sᶜ).toFinset := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, q6, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨C,hv,_⟩
      exact hv
    · intro hv
      exact ⟨_,hv,rfl⟩
  rw [Set.ncard_eq_toFinset_card, ← hUnion, card_biUnion]
  intro C _ D _ hCD
  exact (q17 hk hCD).1

lemma q42 {n k : ℕ} {S : Set (V n k)}
    (h : ∀ C : q3 S, (q2 S C).card ≤ 1) :
    (kneser n k).IsIndepSet Sᶜ := by
  intro u hu v hv hne ha
  let G := (kneser n k).induce Sᶜ
  let C := G.connectedComponentMk ⟨u,hu⟩
  have hu' : u ∈ q2 S C := q6.mpr ⟨hu,rfl⟩
  have hv' : v ∈ q2 S C :=
    q6.mpr ⟨hv, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show G.Adj ⟨v,hv⟩ ⟨u,hu⟩ from ha.symm)⟩
  exact hne (card_le_one.mp (h C) u hu' v hv')

lemma q31 {n k : ℕ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ n)
    (S : Set (V n k)) (hc : 2 ≤ comps n k S) :
    let r : ℝ := (n-k : ℕ)/(k : ℝ)
    r*(comps n k S : ℝ) ≤ (S.ncard : ℝ) ∧
      ((S.ncard : ℝ) = r*(comps n k S : ℝ) → (kneser n k).IsIndepSet Sᶜ) := by
  dsimp only
  letI : Fintype (q3 S) := Fintype.ofFinite _
  let F := q2 S
  let r : ℝ := (n-k : ℕ)/(k : ℝ)
  let d : ℝ := (n-k).choose k
  let b : ℝ := (n-k-1).choose (k-1)
  let N : ℝ := Fintype.card (V n k)
  let W (C : q3 S) : ℝ := (d+b)*((F C).card : ℝ)^2/(b*(F C).card+q1 (F C) (F C))
  let L (C : q3 S) : ℝ := ((F C).card : ℝ)+r
  have hkp : 0 < k := by omega
  have hN : ∑ C, W C ≤ N :=
    q43 hkp hn F q14 (fun _ _ h => q17 hkp h)
  have hW (C : q3 S) : L C ≤ W C ∧ (1 < (F C).card → L C < W C) := by
    apply q64 hk hn (F C) (q14 C)
    have h := q45 hkp hc C
    rw [← Nat.cast_sub (Finset.card_le_univ (s := F C))]
    exact_mod_cast h
  have hL : (∑ C, L C) = (Sᶜ.ncard : ℝ) + r*(comps n k S : ℝ) := by
    have hcard : comps n k S = Fintype.card (q3 S) := Nat.card_eq_fintype_card
    simp only [L, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm r]
    rw [← Nat.cast_sum, q57 hkp]
  have hNS : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = N := by
    change (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = Fintype.card (V n k)
    exact_mod_cast (S.ncard_add_ncard_compl.trans Nat.card_eq_fintype_card)
  change r*(comps n k S : ℝ) ≤ (S.ncard : ℝ) ∧ _
  refine ⟨?_, fun he => q42 (fun C => ?_)⟩
  · have hw := sum_le_sum (fun C (_ : C ∈ (univ : Finset (q3 S))) => (hW C).1)
    linarith only [hL, hNS, hw, hN]
  · by_contra! h
    have hw := sum_lt_sum (fun C (_ : C ∈ (univ : Finset (q3 S))) => (hW C).1)
      ⟨C, mem_univ _, (hW C).2 h⟩
    linarith only [hL, hNS, hw, hN, he]

lemma q32 {n k : ℕ} {S : Set (V n k)}
    (h : (kneser n k).IsIndepSet Sᶜ) : comps n k S = Sᶜ.ncard := by
  have hG : ((kneser n k).induce Sᶜ) = ⊥ := by
    ext u v
    change (kneser n k).Adj u.val v.val ↔ False
    refine iff_false_intro (fun ha => ?_)
    exact h u.property v.property ha.ne ha
  unfold comps
  rw [hG, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph ↥(Sᶜ)).connectedComponentMk ⟨?_, ?_⟩)).symm
  · intro u v huv
    exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact huv)
  · intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ u => exact ⟨u, rfl⟩

def q36 {n k : ℕ} (x : Fin n) : Set (V n k) := {v | x ∈ v.val}

lemma q65 {n k : ℕ} (x : Fin n) (hk : 0 < k) :
    (q36 (k := k) x).ncard = (n-1).choose (k-1) := by
  have h := (q26 n k (univ : Finset (Fin n)) (fun v => {x} ⊆ v)).trans
    (card_filter_powersetCard_subset {x} (univ : Finset (Fin n)) k (subset_univ _) (by simp; omega))
  simp only [subset_univ, true_and, card_univ, Fintype.card_fin, card_singleton] at h
  have hf : (Set.toFinite (q36 (k := k) x)).toFinset =
      (univ : Finset (V n k)).filter (fun v => {x} ⊆ v.val) := by
    ext v
    simp [q36]
  rw [Set.ncard_eq_toFinset_card, hf]
  exact h

lemma q63 (n k : ℕ) (hk : 5 ≤ k) (hn : 2*k+1 ≤ n) :
    toughness n k = (n : ℝ)/k-1 ∧
      ∀ S : Set (V n k), 2 ≤ comps n k S →
        (S.ncard : ℝ)/(comps n k S : ℝ) = toughness n k → IsMaxIndep n k Sᶜ := by
  let r : ℝ := (n-k : ℕ)/(k : ℝ)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < r := by apply div_pos _ hkR; exact_mod_cast (show 0 < n-k by omega)
  have hr' : r = (n : ℝ)/k-1 := by
    dsimp [r]
    rw [Nat.cast_sub (show k ≤ n by omega), sub_div, div_self hkR.ne']
  let x : Fin n := ⟨0, by omega⟩
  let I := q36 (k := k) x
  have hI : (kneser n k).IsIndepSet I := by
    intro u hu v hv _ ha
    exact (disjoint_left.mp ((q24 (by omega) u v).mp ha)) hu hv
  have hIc : I.ncard = (n-1).choose (k-1) := q65 x (by omega)
  have hI2 : 2 ≤ I.ncard := by
    have hmono := Nat.choose_le_choose (k-1) (show k ≤ n-1 by omega)
    have he : k.choose (k-1) = k := by
      calc
        k.choose (k-1) = ((k-1)+1).choose (k-1) := congrArg (fun t : ℕ => t.choose (k-1)) (by omega)
        _ = k := by rw [Nat.choose_succ_self_right]; omega
    rw [he] at hmono
    omega
  have hcom : comps n k Iᶜ = I.ncard := by
    rw [q32 (S := Iᶜ) (by simpa using hI), compl_compl]
  have hratio : (Iᶜ.ncard : ℝ)/(comps n k Iᶜ : ℝ) = r := by
    have h := q21 n k (by omega) (by omega)
    have htot : ((Iᶜ.ncard : ℝ)+(I.ncard : ℝ)) = (n.choose k : ℝ) := by
      exact_mod_cast (I.ncard_compl_add_ncard.trans ((Nat.card_eq_fintype_card).trans (q44 n k)))
    have hp : 0 < (I.ncard : ℝ) := by exact_mod_cast (show 0 < I.ncard by omega)
    rw [hcom, hr']
    apply (div_eq_iff hp.ne').mpr
    have haux : ((I.ncard : ℝ)*((n : ℝ)/k)) = (n.choose k : ℝ) := by
      rw [hIc, show ((n-1).choose (k-1) : ℝ)*((n : ℝ)/k) = (n : ℝ)*((n-1).choose (k-1) : ℝ)/k by ring]
      exact (div_eq_iff hkR.ne').mpr h.symm
    nlinarith only [htot, haux]
  let T : Set ℝ := {q | ∃ S : Set (V n k), 2 ≤ comps n k S ∧
    q = (S.ncard : ℝ)/(comps n k S : ℝ)}
  have hT : r ∈ T := ⟨Iᶜ, hcom.symm ▸ hI2, hratio.symm⟩
  have hl : ∀ q ∈ T, r ≤ q := by
    rintro q ⟨S,hc,rfl⟩
    have hpos : 0 < (comps n k S : ℝ) := by exact_mod_cast (show 0 < comps n k S by omega)
    exact (le_div_iff₀ hpos).mpr (q31 hk hn S hc).1
  have ht : toughness n k = r := by
    change sInf T = r
    exact le_antisymm (csInf_le ⟨r,fun q hq => hl q hq⟩ hT) (le_csInf ⟨r,hT⟩ hl)
  refine ⟨ht.trans hr', fun S hc he => ?_⟩
  have hp : 0 < (comps n k S : ℝ) := by exact_mod_cast (show 0 < comps n k S by omega)
  have heq := (div_eq_iff hp.ne').mp (he.trans ht)
  have hSI := (q31 hk hn S hc).2 heq
  refine ⟨hSI, fun J hJ => ?_⟩
  by_contra! hj
  have hcs : comps n k S = Sᶜ.ncard := q32 hSI
  have hcj : comps n k Jᶜ = J.ncard := by
    rw [q32 (S := Jᶜ) (by simpa using hJ), compl_compl]
  have hjc : 2 ≤ comps n k Jᶜ := by omega
  have hJcut := (q31 hk hn Jᶜ hjc).1
  rw [hcj] at hJcut
  rw [hcs] at heq
  have htot : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) =
      (Jᶜ.ncard : ℝ) + (J.ncard : ℝ) := by
    exact_mod_cast (S.ncard_add_ncard_compl.trans J.ncard_compl_add_ncard.symm)
  have hlt : (Sᶜ.ncard : ℝ) < (J.ncard : ℝ) := by exact_mod_cast hj
  have hlt' := mul_lt_mul_of_pos_left hlt hr
  linarith only [heq, hJcut, htot, hlt, hlt']

end
end Proof_S_arxiv_2008_08183

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08183.main := by
  exact Proof_S_arxiv_2008_08183.q63
