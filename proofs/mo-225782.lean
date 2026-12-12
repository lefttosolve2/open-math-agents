import OMAStatements.S_mo_225782

namespace OMA.S_mo_225782.Proof

open scoped BigOperators TensorProduct MonomialOrder
open MvPolynomial

noncomputable section

variable {k : Type*} [Field k] {m n r : ℕ}

private abbrev Cell (m n : ℕ) := Fin m × Fin n
private abbrev q0 (m n r : ℕ) := Cell m r ⊕ Cell r n
private abbrev q1 (m n : ℕ) := Cell m n →₀ ℕ

private def q2 (k : Type*) [Field k] (m n r : ℕ) :
    MvPolynomial (Cell m n) k →ₐ[k] MvPolynomial (q0 m n r) k :=
  aeval fun p =>
    ∑ c : Fin r, X (Sum.inl (p.1, c)) * X (Sum.inr (c, p.2))

private lemma q3 :
    RingHom.ker (multiplicationMap k m n r).toRingHom =
      RingHom.ker (q2 k m n r).toRingHom := by
  let e := tensorEquivSum k (Cell m r) (Cell r n) k
  have he (f : MvPolynomial (Cell m n) k) :
      e (multiplicationMap k m n r f) = q2 k m n r f := by
    change (e.toAlgHom.comp (multiplicationMap k m n r)) f = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro p
    change e (multiplicationMap k m n r (X p)) = q2 k m n r (X p)
    simp only [multiplicationMap, q2, aeval_X, map_sum, e,
      tensorEquivSum_X_tmul_X]
  ext f
  change multiplicationMap k m n r f = 0 ↔ q2 k m n r f = 0
  rw [← he, ← map_zero e]
  exact e.injective.eq_iff.symm

private lemma q4 :
    minorIdeal k m n r ≤ RingHom.ker (q2 k m n r).toRingHom := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change ((genericMatrix k m n).submatrix a b).det ∈
    RingHom.ker (q2 k m n r).toRingHom
  rw [RingHom.mem_ker, RingHom.map_det]
  let A : Matrix (Fin (r + 1)) (Fin r) (MvPolynomial (q0 m n r) k) :=
    Matrix.of fun i c => X (Sum.inl (a i, c))
  let B : Matrix (Fin r) (Fin (r + 1)) (MvPolynomial (q0 m n r) k) :=
    Matrix.of fun c j => X (Sum.inr (c, b j))
  have hmatrix : (q2 k m n r).toRingHom.mapMatrix
      ((genericMatrix k m n).submatrix a b) = A * B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.submatrix_apply, q2, genericMatrix, Matrix.of_apply,
      aeval_X, Matrix.mul_apply, A, B]
  rw [hmatrix]
  by_contra h
  have hrank := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hrank
  omega

private abbrev q5 : MonomialOrder (Cell m n) :=
  (MonomialOrder.lex : MonomialOrder (Fin m ×ₗ Fin n))

private abbrev q6 (p q : Cell m n) : Prop :=
  (toLex p : Fin m ×ₗ Fin n) < toLex q

private lemma q7 {p q : Cell m n} :
    q6 p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) :=
  Prod.Lex.toLex_lt_toLex

private lemma q8 {a b : q1 m n} :
    a ≺[q5] b ↔ ∃ p, (∀ q, q6 q p → a q = b q) ∧ a p < b p :=
  Iff.rfl

private def q9 (d : q1 m n) (i : Fin m) : ℕ := ∑ j, d (i, j)
private def qa (d : q1 m n) (j : Fin n) : ℕ := ∑ i, d (i, j)

private lemma qb {α : Type*} [Fintype α] [LinearOrder α]
    {f g : α → ℕ} {i : α} (hs : ∑ j, f j = ∑ j, g j)
    (he : ∀ j < i, f j = g j) (hi : f i < g i) :
    ∃ j > i, g j < f j := by
  classical
  by_contra! h
  have hle (j : α) : f j ≤ g j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact (he j hj).le
    · exact hi.le
    · exact h j hj
  exact (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩).ne hs

private lemma qc {a b : q1 m n}
    (ha : ∀ i l j t, i < l → j < t → a (i, j) ≠ 0 → a (l, t) = 0)
    (hr : ∀ i, q9 a i = q9 b i) (hc : ∀ j, qa a j = qa b j) :
    a ≼[q5] b := by
  by_contra! h
  obtain ⟨⟨i, j⟩, he, hi⟩ := q8.mp h
  obtain ⟨t, hjt, ht⟩ := qb (hr i).symm
    (fun t ht => he (i, t) (q7.mpr (Or.inr ⟨rfl, ht⟩))) hi
  obtain ⟨l, hil, hl⟩ := qb (hc t)
    (fun l hl => (he (l, t) (q7.mpr (Or.inl hl))).symm) ht
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt hl)) (ha i l j t hil hjt
    (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)))

private lemma qd {a b : q1 m n}
    (ha : ∀ i l j t, i < l → t < j → a (i, j) ≠ 0 → a (l, t) = 0)
    (hr : ∀ i, q9 a i = q9 b i) (hc : ∀ j, qa a j = qa b j) :
    b ≼[q5] a := by
  by_contra! h
  obtain ⟨⟨i, j⟩, he, hi⟩ := q8.mp h
  obtain ⟨t, hjt, ht⟩ := qb (hr i)
    (fun t ht => he (i, t) (q7.mpr (Or.inr ⟨rfl, ht⟩))) hi
  obtain ⟨l, hil, hl⟩ := qb (hc j)
    (fun l hl => he (l, j) (q7.mpr (Or.inl hl))) hi
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt hl)) (ha i l t j hil hjt
    (Nat.ne_of_gt (Nat.zero_lt_of_lt ht)))

private def qe (r : ℕ) (d : q1 m n) : Prop :=
  ¬ ∃ (a : Fin (r + 1) ↪o Fin m) (b : Fin (r + 1) ↪o Fin n), ∀ i, d (a i, b i) ≠ 0

private def qf (d : q1 m n) (p : Cell m n) (s : ℕ) : Prop :=
  ∃ (a : Fin (s + 1) → Fin m) (b : Fin (s + 1) → Fin n),
    StrictMono a ∧ StrictMono b ∧ (∀ i, d (a i, b i) ≠ 0) ∧ (a (Fin.last s), b (Fin.last s)) = p

private lemma qg {d : q1 m n} {p : Cell m n} {s : ℕ}
    (hd : qe r d) (h : qf d p s) : s < r := by
  by_contra! hrs
  obtain ⟨a, b, ha, hb, hs, _⟩ := h
  let f : Fin (r + 1) → Fin (s + 1) := Fin.castLE (Nat.succ_le_succ hrs)
  have hf : StrictMono f := fun _ _ h => h
  exact hd ⟨OrderEmbedding.ofStrictMono (a ∘ f) (ha.comp hf),
    OrderEmbedding.ofStrictMono (b ∘ f) (hb.comp hf), fun i => hs (f i)⟩

private lemma qh {d : q1 m n} {p q : Cell m n} {s : ℕ}
    (h : qf d p s) (h₁ : p.1 < q.1) (h₂ : p.2 < q.2) (hq : d q ≠ 0) :
    qf d q (s + 1) := by
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h
  obtain rfl : (a (Fin.last s), b (Fin.last s)) = p := hp
  refine ⟨Fin.snoc a q.1, Fin.snoc b q.2, ?_, ?_, ?_, by simp⟩
  · simpa only [Fin.insertNth_last'] using Fin.strictMono_insertNth_last ha q.1 h₁
  · simpa only [Fin.insertNth_last'] using Fin.strictMono_insertNth_last hb q.2 h₂
  · intro i
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa using hs i
    · simpa using hq

private lemma qi {d : q1 m n} (hr : 0 < r) (hd : qe r d) :
    ∃ color : Cell m n → Fin r,
      ∀ p q, p.1 < q.1 → p.2 < q.2 → d p ≠ 0 → d q ≠ 0 → color p ≠ color q := by
  classical
  let levels (p : Cell m n) : Finset (Fin r) := Finset.univ.filter (fun c => qf d p c)
  have hn (p : Cell m n) (hp : d p ≠ 0) : (levels p).Nonempty := by
    refine ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change qf d p 0
    refine ⟨fun _ => p.1, fun _ => p.2, ?_, ?_, fun _ => hp, rfl⟩ <;>
      intro i j hij <;> exfalso <;> omega
  let color (p : Cell m n) : Fin r :=
    if hp : d p ≠ 0 then (levels p).max' (hn p hp) else ⟨0, hr⟩
  have hmem (p : Cell m n) (hp : d p ≠ 0) : color p ∈ levels p := by
    simpa only [color, dif_pos hp] using Finset.max'_mem (levels p) (hn p hp)
  refine ⟨color, ?_⟩
  intro p q h₁ h₂ hp hq
  have he := qh (Finset.mem_filter.mp (hmem p hp)).2 h₁ h₂ hq
  let c : Fin r := ⟨(color p : ℕ) + 1, qg hd he⟩
  have hc : c ∈ levels q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hle : c ≤ color q := by
    simpa only [color, dif_pos hq] using Finset.le_max' (levels q) c hc
  exact ne_of_lt (lt_of_lt_of_le (show color p < c from Nat.lt_succ_self _) hle)

private lemma qj {α : Type*} [Fintype α] (f : α → q1 m n) (i : Fin m) :
    q9 (∑ t, f t) i = ∑ t, q9 (f t) i := by
  simp only [q9, Finsupp.finsetSum_apply]
  exact Finset.sum_comm

private lemma qk {α : Type*} [Fintype α] (f : α → q1 m n) (j : Fin n) :
    qa (∑ t, f t) j = ∑ t, qa (f t) j := by
  simp only [qa, Finsupp.finsetSum_apply]
  exact Finset.sum_comm

private lemma ql (p : Cell m n) (e : ℕ) (i : Fin m) :
    q9 (Finsupp.single p e) i = if p.1 = i then e else 0 := by
  classical
  rcases p with ⟨a, b⟩
  by_cases h : a = i
  · subst i
    simp [q9, Finsupp.single_apply]
  · simp [q9, Finsupp.single_apply, h, Ne.symm h]

private lemma qm (p : Cell m n) (e : ℕ) (j : Fin n) :
    qa (Finsupp.single p e) j = if p.2 = j then e else 0 := by
  classical
  rcases p with ⟨a, b⟩
  by_cases h : b = j
  · subst j
    simp [qa, Finsupp.single_apply]
  · simp [qa, Finsupp.single_apply, h, Ne.symm h]

private def qn {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) : q1 m n :=
  ∑ i, Finsupp.single (a (σ i), b i) 1

private lemma qo {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) (p : Cell m n) :
    qn a b σ p = if ∃ i, (a (σ i), b i) = p then 1 else 0 := by
  classical
  rw [qn, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hi]
    · intro j _ hj
      apply Finsupp.single_eq_of_ne
      intro h'
      exact hj (b.injective (congrArg Prod.snd (h'.symm.trans hi.symm)))
  · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (fun hi => h ⟨i, hi.symm⟩)

private lemma qp {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) (p : Cell m n) :
    qn a b σ p ≠ 0 ↔ ∃ i, (a (σ i), b i) = p := by
  classical
  rw [qo]
  split_ifs <;> simp_all

private lemma qq {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    {σ : Equiv.Perm (Fin s)} (hσ : σ ≠ 1) :
    qn a b σ ≺[q5] qn a b 1 := by
  classical
  apply lt_of_le_of_ne
  · apply qd
    · intro i l j t hil ht hp
      by_contra hq
      obtain ⟨u, hu⟩ := (qp a b 1 (i, j)).mp hp
      obtain ⟨v, hv⟩ := (qp a b 1 (l, t)).mp hq
      simp only [Equiv.Perm.one_apply, Prod.mk.injEq] at hu hv
      have huv : u < v := a.strictMono.lt_iff_lt.mp (by simpa [hu.1, hv.1] using hil)
      exact (not_lt_of_ge (b.monotone huv.le)) (by simpa [hu.2, hv.2] using ht)
    · intro i
      simp only [qn, qj, ql, Equiv.Perm.one_apply]
      exact (Equiv.sum_comp σ (fun j => if a j = i then 1 else 0)).symm
    · intro j
      simp only [qn, qk, qm]
  · intro h
    have he := q5.toSyn.injective h
    apply hσ
    apply Equiv.ext
    intro i
    have hp := (qp a b σ (a (σ i), b i)).mpr ⟨i, rfl⟩
    rw [he] at hp
    obtain ⟨j, hj⟩ := (qp a b 1 (a (σ i), b i)).mp hp
    simp only [Equiv.Perm.one_apply, Prod.mk.injEq] at hj
    exact (a.injective hj.1).symm.trans (b.injective hj.2)

private lemma qr {s : ℕ} (d : q1 m n)
    (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n) (hd : ∀ i, d (a i, b i) ≠ 0) :
    qn a b 1 ≤ d := by
  classical
  intro p
  rw [qo]
  split_ifs with hp
  · obtain ⟨i, rfl⟩ := hp
    exact Nat.one_le_iff_ne_zero.mpr (hd i)
  · exact Nat.zero_le _

private lemma qs (a : Fin (r + 1) ↪o Fin m) (b : Fin (r + 1) ↪o Fin n) :
    ((genericMatrix k m n).submatrix a b).det =
      ∑ σ : Equiv.Perm (Fin (r + 1)), monomial (qn a b σ)
        (((Equiv.Perm.sign σ : ℤ) : k)) := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (C : k →+* MvPolynomial (Cell m n) k)]
  change C _ * (∏ i, X (a (σ i), b i)) = _
  rw [qn, monomial_sum_index]
  rfl

private def qt (k : Type*) [Field k] (m n r : ℕ) :
    Submodule k (MvPolynomial (Cell m n) k) where
  carrier := {f | ∀ d, ¬ qe r d → coeff d f = 0}
  zero_mem' := fun d _ => coeff_zero d
  add_mem' := by
    intro f g hf hg d hd
    simp [coeff_add, hf d hd, hg d hd]
  smul_mem' := by
    intro c f hf d hd
    simp [coeff_smul, hf d hd]

private lemma qu (d : q1 m n) (c : k) :
    monomial d c ∈ (minorIdeal k m n r).restrictScalars k ⊔ qt k m n r := by
  classical
  let S := (minorIdeal k m n r).restrictScalars k ⊔ qt k m n r
  change monomial d c ∈ S
  have wf : WellFounded (fun a b : q1 m n => a ≺[q5] b) :=
    InvImage.wf q5.toSyn wellFounded_lt
  revert c
  refine wf.induction (C := fun d => ∀ c : k, monomial d c ∈ S) d ?_
  intro d ih c
  by_cases hd : qe r d
  · apply (show qt k m n r ≤ S from le_sup_right)
    intro e he
    rw [coeff_monomial]
    split_ifs with h
    · exact (he (h ▸ hd)).elim
    · rfl
  obtain ⟨a, b, hab⟩ := Classical.not_not.mp hd
  let t := qn a b 1
  let e := d - t
  have ht : e + t = d := tsub_add_cancel_of_le (qr d a b hab)
  let term (σ : Equiv.Perm (Fin (r + 1))) : MvPolynomial (Cell m n) k :=
    monomial (e + qn a b σ) (c * (((Equiv.Perm.sign σ : ℤ) : k)))
  have hm : monomial e c * ((genericMatrix k m n).submatrix a b).det =
      ∑ σ, term σ := by
    rw [qs, Finset.mul_sum]
    simp only [monomial_mul, term]
  have hmem : monomial e c * ((genericMatrix k m n).submatrix a b).det ∈ S := by
    apply (show (minorIdeal k m n r).restrictScalars k ≤ S from le_sup_left)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(a, b), rfl⟩)
  have hrest : (∑ σ ∈ Finset.univ.erase 1, term σ) ∈ S := by
    refine Submodule.sum_mem S fun σ hs => ?_
    apply ih (e + qn a b σ)
    have hlt := qq a b (Finset.mem_erase.mp hs).1
    obtain ⟨p, he, hlt⟩ := q8.mp hlt
    apply q8.mpr
    refine ⟨p, fun q hq => ?_, ?_⟩
    · rw [← ht, Finsupp.add_apply, Finsupp.add_apply, he q hq]
    · rw [← ht, Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_lt_add_left hlt _
  have hone : term 1 = monomial d c := by simp [term, ← ht, t]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1), hone] at hm
  rw [hm] at hmem
  exact (add_sub_cancel_left _ _).subst (S.sub_mem hmem hrest)

private lemma qv (f : MvPolynomial (Cell m n) k) :
    f ∈ (minorIdeal k m n r).restrictScalars k ⊔ qt k m n r := by
  nth_rw 1 [f.as_sum]
  exact Submodule.sum_mem _ fun d _ => qu d (coeff d f)

private abbrev qw (d : q1 m n) := Σ p : Cell m n, Fin (d p)

private lemma qx (d : q1 m n) :
    (∑ t : qw d, Finsupp.single t.1 1) = d := by
  classical
  rw [Fintype.sum_sigma]
  calc
    (∑ p : Cell m n, ∑ _ : Fin (d p), Finsupp.single p 1) =
        ∑ p : Cell m n, Finsupp.single p (d p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simpa using ((Finsupp.singleAddHom p : ℕ →+ q1 m n).map_nsmul 1 (d p)).symm
    _ = d := Finsupp.univ_sum_single d

private def qy {d : q1 m n} (f : qw d → Fin r) (c : Fin r) :
    q1 m n :=
  ∑ t, Finsupp.single t.1 (if f t = c then 1 else 0)

private def qz {d : q1 m n} (f : qw d → Fin r) :
    q0 m n r →₀ ℕ :=
  ∑ t, (Finsupp.single (Sum.inl (t.1.1, f t)) 1 +
    Finsupp.single (Sum.inr (f t, t.1.2)) 1)

private lemma qA {d : q1 m n} (f : qw d → Fin r)
    (c : Fin r) (p : Cell m n) :
    qy f c p ≠ 0 ↔ ∃ t, t.1 = p ∧ f t = c := by
  classical
  rw [qy, Finsupp.finsetSum_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun t : qw d => Finsupp.single t.1 (if f t = c then 1 else 0) p)
      (fun _ _ => Nat.zero_le _)]
  push_neg
  apply exists_congr
  intro t
  by_cases hp : t.1 = p <;> by_cases hc : f t = c <;>
    simp [Finsupp.single_apply, hp, hc, Ne.symm]

private lemma qB {d : q1 m n} (f : qw d → Fin r) :
    (∑ c, qy f c) = d := by
  classical
  calc
    (∑ c, qy f c) = ∑ t : qw d, Finsupp.single t.1 1 := by
      simp only [qy]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single_of_mem (f t) (Finset.mem_univ _)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
    _ = d := qx d

private lemma qC {d : q1 m n} (f : qw d → Fin r)
    (c : Fin r) (i : Fin m) :
    q9 (qy f c) i = qz f (Sum.inl (i, c)) := by
  classical
  rw [qy, qj, qz, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hi : t.1.1 = i <;> by_cases hc : f t = c <;>
    simp [ql, Finsupp.single_apply, hi, hc, Ne.symm] <;> simp [q9]

private lemma qD {d : q1 m n} (f : qw d → Fin r)
    (c : Fin r) (j : Fin n) :
    qa (qy f c) j = qz f (Sum.inr (c, j)) := by
  classical
  rw [qy, qk, qz, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hj : t.1.2 = j <;> by_cases hc : f t = c <;>
    simp [qm, Finsupp.single_apply, hj, hc, Ne.symm] <;> simp [qa]

private lemma qE {a b : q1 m n} {color : Cell m n → Fin r}
    (hcolor : ∀ p q, p.1 < q.1 → p.2 < q.2 → a p ≠ 0 → a q ≠ 0 → color p ≠ color q)
    (g : qw b → Fin r) (he : qz (fun t : qw a => color t.1) =
      qz g) :
    a ≼[q5] b ∧
      (a = b → ∀ c, qy (fun t : qw a => color t.1) c = qy g c) := by
  classical
  let f : qw a → Fin r := fun t => color t.1
  have hle (c : Fin r) : qy f c ≼[q5] qy g c := by
    apply qc
    · intro i l j t hi hj hp
      by_contra hq
      obtain ⟨u, hu, huc⟩ := (qA f c (i, j)).mp hp
      obtain ⟨v, hv, hvc⟩ := (qA f c (l, t)).mp hq
      exact hcolor u.1 v.1 (by simpa [hu, hv] using hi) (by simpa [hu, hv] using hj)
        (Nat.ne_of_gt (Nat.zero_lt_of_lt u.2.isLt)) (Nat.ne_of_gt (Nat.zero_lt_of_lt v.2.isLt))
        (huc.trans hvc.symm)
    · intro i
      rw [qC, qC, he]
    · intro j
      rw [qD, qD, he]
  have ha := (congrArg q5.toSyn (qB f))
  have hb := (congrArg q5.toSyn (qB g))
  rw [map_sum] at ha hb
  refine ⟨?_, ?_⟩
  · rw [← ha, ← hb]
    exact Finset.sum_le_sum fun c _ => hle c
  · intro hab c
    by_contra hne
    have hlt := lt_of_le_of_ne (hle c) (fun h => hne (q5.toSyn.injective h))
    have hsum := Finset.sum_lt_sum (fun c _ => hle c) ⟨c, Finset.mem_univ c, hlt⟩
    rw [ha, hb, hab] at hsum
    exact lt_irrefl _ hsum

private lemma qF {d : q1 m n} {color : Cell m n → Fin r}
    (g : qw d → Fin r)
    (he : ∀ c, qy (fun t : qw d => color t.1) c = qy g c) :
    g = (fun t => color t.1) := by
  funext t
  have ht := (qA g (g t) t.1).mpr ⟨t, rfl, rfl⟩
  rw [← he (g t)] at ht
  obtain ⟨u, hu, hc⟩ := (qA (fun t : qw d => color t.1) (g t) t.1).mp ht
  exact hc.symm.trans (congrArg color hu)

private lemma qG (d : q1 m n) (a : k) :
    q2 k m n r (monomial d a) =
      ∑ f : qw d → Fin r, monomial (qz f) a := by
  classical
  have hmono : monomial d a = C a * ∏ t : qw d, X t.1 := by
    change monomial d a = C a * ∏ t : qw d, monomial (Finsupp.single t.1 1) 1
    rw [← monomial_sum_index, qx]
  rw [hmono, map_mul, map_prod, q2, aeval_C]
  simp only [aeval_X]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [qz, monomial_sum_index]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  simp only [X, monomial_mul, mul_one]

private lemma qH (hr : 0 < r) {f : MvPolynomial (Cell m n) k}
    (hf : f ∈ qt k m n r) (hzero : q2 k m n r f = 0) : f = 0 := by
  classical
  by_contra hn
  obtain ⟨d, hd, hmax⟩ :=
    Finset.exists_max_image f.support q5.toSyn (support_nonempty.mpr hn)
  have hcoeff := mem_support_iff.mp hd
  have hdnormal : qe r d := by
    by_contra h
    exact hcoeff (hf d h)
  obtain ⟨color, hcolor⟩ := qi hr hdnormal
  let g : qw d → Fin r := fun t => color t.1
  let e := qz g
  have hdcoeff : coeff e (q2 k m n r (monomial d (coeff d f))) = coeff d f := by
    rw [qG, coeff_sum, Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · simp [e, coeff_monomial]
    · intro h _ hh
      have hne : qz h ≠ e := by
        intro he
        exact hh (qF h ((qE hcolor h he.symm).2 rfl))
      simp [coeff_monomial, hne, Ne.symm hne]
  have hother (b : q1 m n) (hb : b ∈ f.support) (hbd : b ≠ d) :
      coeff e (q2 k m n r (monomial b (coeff b f))) = 0 := by
    rw [qG, coeff_sum]
    apply Finset.sum_eq_zero
    intro h _
    have hne : qz h ≠ e := by
      intro he
      have hle := (qE hcolor h he.symm).1
      exact hbd (q5.toSyn.injective (le_antisymm (hmax b hb) hle))
    simp [coeff_monomial, hne, Ne.symm hne]
  have h : coeff e (q2 k m n r f) = coeff d f := by
    nth_rw 1 [f.as_sum]
    rw [map_sum, coeff_sum, Finset.sum_eq_single_of_mem d hd]
    · exact hdcoeff
    · exact hother
  rw [hzero, coeff_zero] at h
  exact hcoeff h.symm

private lemma qI (hr : 0 < r) :
    RingHom.ker (q2 k m n r).toRingHom ≤ minorIdeal k m n r := by
  intro f hf
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (qv (r := r) f)
  have hpzero : q2 k m n r p = 0 := q4 hp
  have hqzero : q2 k m n r q = 0 := by
    have hs : q2 k m n r (p + q) = 0 := by rw [hpq]; exact hf
    rwa [map_add, hpzero, zero_add] at hs
  have hqeq := qH hr hq hqzero
  rw [← hpq, hqeq, add_zero]
  exact hp

end

end OMA.S_mo_225782.Proof

open OMA.S_mo_225782.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_225782.main := by
  intro k _ m n r _ _ hr
  have h := le_antisymm (q4 (k := k) (m := m) (n := n) (r := r))
    (qI hr)
  exact ⟨h.symm ▸ RingHom.ker_isPrime (q2 k m n r).toRingHom,
    h.trans q3.symm⟩
