import OMAReductions.R_Erdos1073_erdos_1073_R2

-- Reduction Erdos1073.erdos_1073.R2.H2.R1 of step Erdos1073.erdos_1073.R2.H2
-- Credit: @connoranderson

/-!
# Factorial divisors at the same Dirichlet exponent as their prime pairs

Call u eligible if it is composite and divides n!+1 for some n. At any
fixed s>0 we prove that bounded sums of u^(-s) on eligible products of
two primes, allowing repetition, suffice for bounded sums over ALL
eligible u. In fact two finite tail thresholds suffice.

Compare R1 (@PetrouilFan) and R1.H2.R1 (@JoakimMunkhammar) on separating
semiprimes, squares and triples. No estimate on triples or higher common
intersections is needed here. The argument uses two finite Cauchy
inequalities and works at the original s.

Write u=pqr where p,q are the first two prime factors with multiplicity
and r>1. The three products pq, pr, qr inherit the witness. In each
ordered pair the left factor is the least prime factor, hence the product
determines the pair uniquely. With w(t)=t^(-s/2) the weight of u equals
w(pq) w(pr) w(qr). A large u forces p large since n<p and u≤n!+1.
The sum of squares for the pq entries can therefore be made ≤1/4.
The other two arrays each have sum of squares at most the original
sum. So the long factorizations cost at most half that sum, and we can
absorb them. The only open estimates are the two prime-pair tails.
-/

open Nat Finset
open scoped Classical

namespace OMA.R_Erdos1073_erdos_1073_R2_H2_R1

/-- A finite tail estimate for distinct primes sharing a witness. -/
def H1 : Prop := ∀ s : ℝ, 0 < s → ∃ K : ℕ, ∀ F : Finset ℕ,
    (∀ u ∈ F, K ≤ u ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p*q ∧
      ∃ n : ℕ, u ∣ n ! + 1) → (∑ u ∈ F, (u : ℝ)^(-s)) ≤ 1/8

/-- The corresponding estimate for prime-square lifts. -/
def H2 : Prop := ∀ s : ℝ, 0 < s → ∃ K : ℕ, ∀ F : Finset ℕ,
    (∀ u ∈ F, K ≤ u ∧ ∃ p : ℕ, p.Prime ∧ u = p*p ∧
      ∃ n : ℕ, u ∣ n ! + 1) → (∑ u ∈ F, (u : ℝ)^(-s)) ≤ 1/8

lemma contraction (I : Finset ℕ) (f g : ℕ → ℕ → ℝ) (S : ℝ)
    (hf : (∑ e ∈ I ×ˢ I, f e.1 e.2 ^ 2) ≤ 1/4)
    (hg : (∑ e ∈ I ×ˢ I, g e.1 e.2 ^ 2) ≤ S) :
    (∑ z ∈ (I ×ˢ I) ×ˢ I, f z.1.1 z.1.2 * (g z.1.1 z.2 * g z.1.2 z.2)) ≤ S/2 := by
  let a := fun p : ℕ => ∑ r ∈ I, (g p r)^2
  let b := fun e : ℕ × ℕ => ∑ r ∈ I, g e.1 r * g e.2 r
  have ha : 0 ≤ ∑ p ∈ I, a p := sum_nonneg fun p _ => sum_nonneg fun r _ => sq_nonneg _
  have has : (∑ p ∈ I, a p) ≤ S := by rw [sum_product] at hg; exact hg
  have hb : (∑ e ∈ I ×ˢ I, (b e)^2) ≤ S^2 := by
    calc
      _ ≤ ∑ e ∈ I ×ˢ I, a e.1 * a e.2 :=
        sum_le_sum fun e _ => sum_mul_sq_le_sq_mul_sq I (g e.1) (g e.2)
      _ = (∑ p ∈ I, a p)^2 := by rw [sum_product, sq, sum_mul]; simp_rw [← mul_sum]
      _ ≤ _ := pow_le_pow_left₀ ha has 2
  have h := sum_mul_sq_le_sq_mul_sq (I ×ˢ I) (fun e => f e.1 e.2) b
  have h' := h.trans (mul_le_mul hf hb (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  rw [sum_product]
  simp_rw [← mul_sum]
  change (∑ e ∈ I ×ˢ I, f e.1 e.2 * b e) ≤ S/2
  nlinarith only [h', ha.trans has]

lemma inject_weight {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (u : α → ℝ) (v : β → ℝ) (f : α → β)
    (hf : ∀ a ∈ A, f a ∈ B) (hi : Set.InjOn f A)
    (he : ∀ a ∈ A, u a = v (f a)) (hv : ∀ b ∈ B, 0 ≤ v b) :
    ∑ a ∈ A, u a ≤ ∑ b ∈ B, v b := by
  calc
    _ = ∑ b ∈ A.image f, v b := by rw [sum_image hi]; exact sum_congr rfl he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun b hb _ => hv b hb)

lemma row_norm (I T : Finset ℕ) (hT : ∀ u ∈ T, 1 < u) (w : ℕ → ℝ) :
    let G := fun p r : ℕ => if p = (p*r).minFac ∧ p*r ∈ T then w (p*r) else 0
    (∑ e ∈ I ×ˢ I, (G e.1 e.2)^2) ≤ ∑ u ∈ T, (w u)^2 := by
  intro G
  let A := (I ×ˢ I).filter fun e => e.1 = (e.1*e.2).minFac ∧ e.1*e.2 ∈ T
  have he : (∑ e ∈ I ×ˢ I, (G e.1 e.2)^2) = ∑ e ∈ A, (w (e.1*e.2))^2 := by
    unfold A G
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split <;> simp
  rw [he]
  apply inject_weight A T _ _ (fun e => e.1*e.2) (fun _ h => (mem_filter.mp h).2.2) _
    (fun _ _ => rfl) (fun _ _ => sq_nonneg _)
  rintro ⟨p,r⟩ ha ⟨q,t⟩ hb hpq
  obtain ⟨hp,hm⟩ := (mem_filter.mp ha).2
  have hq := (mem_filter.mp hb).2.1
  change p*r = q*t at hpq
  change p = (p*r).minFac at hp
  change q = (q*t).minFac at hq
  have e : p = q := hp.trans ((congrArg Nat.minFac hpq).trans hq.symm)
  subst q
  have hn : 1 < p*r := hT _ hm
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hn
  exact Prod.ext rfl ((Nat.mul_right_inj hp0).mp hpq)

lemma inherits {p r u n x : ℕ} (hp : p.Prime) (hr : 1 < r)
    (hu : u < x) (hd : p*r ∣ u) (hf : u ∣ n ! + 1) :
    p*r ∈ (range x).filter (fun v => v.Composite ∧ ∃ k, k ! + 1 ≡ 0 [MOD v]) := by
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hf (by positivity)
  have hpr := Nat.le_of_dvd hu0 hd
  exact mem_filter.mpr ⟨mem_range.mpr (hpr.trans_lt hu),
    ⟨by nlinarith [hp.two_le], Nat.not_prime_of_mul_eq rfl hp.ne_one hr.ne'⟩,
    n, Nat.modEq_zero_iff_dvd.mpr (hd.trans hf)⟩

lemma factor_triangle (x K u : ℕ) (hu : u ∈ (range x).filter
    (fun v => v.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD v])) (hl : K ! + 1 < u)
    (hpair : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ u = p*q) :
    let T := (range x).filter (fun v => v.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD v])
    ∃ p q r : ℕ, p < x ∧ q < x ∧ r < x ∧ u = p*q*r ∧
      (p = (p*q).minFac ∧ p*q ∈ T ∧ K ≤ p*q ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p*q = a*b) ∧
      (p = (p*r).minFac ∧ p*r ∈ T) ∧ (q = (q*r).minFac ∧ q*r ∈ T) := by
  intro T
  obtain ⟨hu,⟨hu1,hu2⟩,n,hn⟩ := mem_filter.mp hu
  rw [mem_range] at hu
  rw [Nat.modEq_zero_iff_dvd] at hn
  let p := u.minFac
  let v := u / p
  let q := v.minFac
  let r := v / q
  have hp : p.Prime := Nat.minFac_prime hu1.ne'
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hv : 1 < v := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) hu2)
  have hpv : p*v = u := Nat.mul_div_cancel' hpu
  have hq : q.Prime := Nat.minFac_prime hv.ne'
  have hqr : q*r = v := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have hr : 1 < r := hq.one_lt.trans_le
    (Nat.minFac_le_div (by omega) (fun h => hpair ⟨p,v,hp,h,hpv.symm⟩))
  have hfac : u = p*q*r := by rw [mul_assoc, hqr, hpv]
  have h1 : p*q ∣ u := ⟨r,hfac⟩
  have h2 : p*r ∣ u := ⟨q,by rw [hfac]; ring⟩
  have h3 : q*r ∣ u := ⟨p,by rw [hfac]; ring⟩
  have hmin {a : ℕ} (hpa : p ∣ a) (hau : a ∣ u) (ha : 1 < a) : p = a.minFac :=
    le_antisymm (Nat.minFac_le_of_dvd (Nat.minFac_prime ha.ne').two_le
      ((Nat.minFac_dvd a).trans hau)) (Nat.minFac_le_of_dvd hp.two_le hpa)
  have hnk : K < n := by
    by_contra! h
    have hle := Nat.le_of_dvd (by positivity) hn
    have := Nat.factorial_le h
    omega
  have hnp : n < p := by
    by_contra! h
    exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)).mp (hpu.trans hn))
  have hkp := (hnk.trans hnp).le.trans
    (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (Nat.dvd_mul_right p q))
  have hlt {z : ℕ} (hz : z ∣ u) := (Nat.le_of_dvd (by omega : 0 < u) hz).trans_lt hu
  exact ⟨p,q,r,hlt hpu,hlt ((Nat.dvd_mul_left q p).trans h1),
    hlt ((Nat.dvd_mul_left r q).trans h3),hfac,
    ⟨hmin (Nat.dvd_mul_right p q) h1 (by nlinarith [hp.two_le,hq.two_le]),
      inherits hp hq.one_lt hu h1 hn,hkp,p,q,hp,hq,rfl⟩,
    ⟨hmin (Nat.dvd_mul_right p r) h2 (by nlinarith [hp.two_le]),inherits hp hr hu h2 hn⟩,
    ⟨by rw [hqr],inherits hq hr hu h3 hn⟩⟩

lemma heavy_part (x K : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmul : ∀ i j, w (i*j) = w i * w j) :
    let T := (range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])
    let P := T.filter (fun u => K ≤ u ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b)
    let U := T.filter (fun u => K ! + 1 < u ∧ ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b)
    (∑ u ∈ P, (w u)^2) ≤ 1/4 →
    (∑ u ∈ U, (w u)^2) ≤ (∑ u ∈ T, (w u)^2)/2 := by
  intro T P U hp
  let f := fun p q : ℕ => if p = (p*q).minFac ∧ p*q ∈ P then w (p*q) else 0
  let g := fun p r : ℕ => if p = (p*r).minFac ∧ p*r ∈ T then w (p*r) else 0
  have ht : ∀ u ∈ T, 1 < u := fun _ h => (mem_filter.mp h).2.1.1
  have hpp : ∀ u ∈ P, 1 < u := fun _ h => ht _ (mem_filter.mp h).1
  have hf : (∑ e ∈ range x ×ˢ range x, f e.1 e.2 ^ 2) ≤ 1/4 :=
    (row_norm (range x) P hpp w).trans hp
  have hg : (∑ e ∈ range x ×ˢ range x, g e.1 e.2 ^ 2) ≤ ∑ u ∈ T, (w u)^2 :=
    row_norm (range x) T ht w
  have fac : ∀ u ∈ U, ∃ p q r : ℕ, p < x ∧ q < x ∧ r < x ∧ u = p*q*r ∧
      (p = (p*q).minFac ∧ p*q ∈ P) ∧ (p = (p*r).minFac ∧ p*r ∈ T) ∧
      (q = (q*r).minFac ∧ q*r ∈ T) := by
    intro u hu
    obtain ⟨h,hl,hpair⟩ := mem_filter.mp hu
    obtain ⟨p,q,r,hi,hj,hk,he,⟨h0,h1,h2⟩,h3,h4⟩ := factor_triangle x K u h hl hpair
    exact ⟨p,q,r,hi,hj,hk,he,⟨h0,mem_filter.mpr ⟨h1,h2⟩⟩,h3,h4⟩
  choose! p q r h using fac
  let enc := fun u => ((p u,q u),r u)
  have dec (u : ℕ) (hu : u ∈ U) : (enc u).1.1 * (enc u).1.2 * (enc u).2 = u :=
    (h u hu).2.2.2.1.symm
  refine le_trans ?_ (contraction (range x) f g _ hf hg)
  refine inject_weight U _ _ _ enc ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hi,hj,hk,_⟩ := h u hu
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,mem_range.mpr hk⟩
  · intro u hu v hv he
    exact (dec u hu).symm.trans ((congrArg (fun z : (ℕ × ℕ) × ℕ =>
      z.1.1*z.1.2*z.2) he).trans (dec v hv))
  · intro u hu
    obtain ⟨_,_,_,he,h1,h2,h3⟩ := h u hu
    change (w u)^2 = f (p u) (q u) * (g (p u) (r u) * g (q u) (r u))
    unfold f g
    rw [if_pos h1,if_pos h2,if_pos h3]
    conv_lhs => rw [he]
    simp only [hmul]
    ring
  · intro z _
    have hn (s : Finset ℕ) (i j : ℕ) :
        0 ≤ if i = (i*j).minFac ∧ i*j ∈ s then w (i*j) else 0 := by
      split
      · exact hw _
      · exact le_rfl
    exact mul_nonneg (hn P _ _) (mul_nonneg (hn T _ _) (hn T _ _))

lemma pair_tail (h1 : H1) (h2 : H2) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℕ, ∀ x : ℕ,
      let T := (range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])
      let P := T.filter (fun u => K ≤ u ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b)
      (∑ u ∈ P, (u : ℝ)^(-s)) ≤ 1/4 := by
  obtain ⟨k,hk⟩ := h1 s hs
  obtain ⟨l,hl⟩ := h2 s hs
  refine ⟨max k l, ?_⟩
  intro x T P
  let D := fun u : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p*q
  have witness (u : ℕ) (h : u ∈ P) : ∃ n : ℕ, u ∣ n ! + 1 := by
    obtain ⟨n,hn⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
    exact ⟨n, Nat.modEq_zero_iff_dvd.mp hn⟩
  have hA := hk (P.filter D) (by
    intro u hu
    obtain ⟨h,p,q,hp,hq,hn,e⟩ := mem_filter.mp hu
    exact ⟨(le_max_left _ _).trans (mem_filter.mp h).2.1,p,q,hp,hq,hn,e,witness u h⟩)
  have hB := hl (P.filter (fun u => ¬ D u)) (by
    intro u hu
    obtain ⟨h,hd⟩ := mem_filter.mp hu
    obtain ⟨_,hu,p,q,hp,hq,e⟩ := mem_filter.mp h
    have he : p = q := Classical.byContradiction fun hn => hd ⟨p,q,hp,hq,hn,e⟩
    exact ⟨(le_max_right _ _).trans hu,p,hp,by rw [e,he],witness u h⟩)
  have he := sum_filter_add_sum_filter_not P D (fun u => (u : ℝ)^(-s))
  linarith only [hA,hB,he]

/-- At a fixed exponent, a small tail on prime pairs already controls all composites. -/
lemma fixed_exponent (x K : ℕ) (s : ℝ) (hs : 0 < s) :
    let T := (range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])
    let P := T.filter (fun u => K ≤ u ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b)
    (∑ u ∈ P, (u : ℝ)^(-s)) ≤ 1/4 →
      (∑ u ∈ T, (u : ℝ)^(-s)) ≤ 2*((K ! : ℝ)+3) := by
  intro T P hp
  let U := T.filter (fun u => K ! + 1 < u ∧ ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b)
  let D := T.filter (fun u => u ≤ K ! + 1)
  let w := fun i : ℕ => (i : ℝ)^(-s/2)
  let W := fun i : ℕ => (i : ℝ)^(-s)
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have hm (i j : ℕ) : w (i*j) = w i * w j := by
    simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hsq (i : ℕ) : (w i)^2 = W i := by
    unfold w W
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hcost : (∑ u ∈ U, W u) ≤ (∑ u ∈ T, W u)/2 := by
    have hb : (∑ u ∈ P, (w u)^2) ≤ 1/4 := by simpa only [hsq] using
      (show (∑ u ∈ P, W u) ≤ 1/4 from hp)
    simpa only [hsq] using heavy_part x K w hw hm hb
  have hd : (∑ u ∈ D, W u) ≤ (K ! : ℝ) + 2 := by
    have hd1 : D ⊆ range (K ! + 2) :=
      fun u hu => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hu).2)
    have hdc := card_le_card hd1
    rw [card_range] at hdc
    calc
      _ ≤ ∑ _u ∈ D, (1 : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        have hu1 : 1 < u := (mem_filter.mp (mem_filter.mp hu).1).2.1.1
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hu1.le) (by linarith)
      _ = (D.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hdc
  have sub : T ⊆ (D ∪ P) ∪ U := by
    intro u hu
    by_cases h : u ≤ K ! + 1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))
    by_cases h1 : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ u = a*b
    · have := Nat.self_le_factorial K
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hu,by omega,h1⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hu,by omega,h1⟩)
  have hn (i : ℕ) : 0 ≤ W i := by unfold W; positivity
  have add (A B : Finset ℕ) :
      (∑ i ∈ A ∪ B, W i) ≤ (∑ i ∈ A, W i) + ∑ i ∈ B, W i := by
    have eq : (∑ i ∈ A ∪ B, W i) + ∑ i ∈ A ∩ B, W i =
        (∑ i ∈ A, W i) + ∑ i ∈ B, W i := sum_union_inter
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun i _ => hn i))) eq.le
  have htot := sum_le_sum_of_subset_of_nonneg (f := W) sub (fun i _ _ => hn i)
  change (∑ u ∈ P, W u) ≤ 1/4 at hp
  change (∑ u ∈ T, W u) ≤ _
  linarith only [htot,add (D ∪ P) U,add D P,hp,hd,hcost]

lemma count_bound (T : Finset ℕ) (x j C : ℕ) (hj : 1 ≤ j) (hx : C^(2*j) ≤ x)
    (ht : ∀ u ∈ T, 1 < u ∧ u < x) (s : ℝ) (hs : 0 < s)
    (he : s * ((2*j : ℕ) : ℝ) = 1) (hw : (∑ u ∈ T, (u : ℝ)^(-s)) ≤ C) :
    T.card^j ≤ x := by
  let y := (x : ℝ)^s
  have hy : 0 ≤ y := by unfold y; positivity
  have hye : y^(2*j) = (x : ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),he,Real.rpow_one]
  have hc : (C : ℝ) ≤ y := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hy (by omega : 2*j ≠ 0)
    rw [hye] at hh
    exact hh.not_ge (by exact_mod_cast hx)
  have hcard : (T.card : ℝ) ≤ y^2 := by
    calc
      _ = ∑ _u ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ T, (u : ℝ)^(-s)*y := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨hu1,hux⟩ := ht u hu
        have hp : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hle : (u : ℝ)^s ≤ y :=
          Real.rpow_le_rpow hp.le (by exact_mod_cast hux.le) hs.le
        rw [Real.rpow_neg hp.le, ← div_eq_inv_mul]
        exact (one_le_div (by positivity : 0 < (u : ℝ)^s)).mpr hle
      _ ≤ _ := by rw [← sum_mul,sq]; exact mul_le_mul_of_nonneg_right (hw.trans hc) hy
  have he' : (T.card : ℝ)^j ≤ (x : ℝ) := by
    rw [← hye, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
  exact_mod_cast he'

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R2.H2 := by
  intro h1 h2 j hj
  let s : ℝ := 1 / ((2*j : ℕ) : ℝ)
  have hj0 : 0 < j := hj
  have hs : 0 < s := by unfold s; positivity
  have he : s * ((2*j : ℕ) : ℝ) = 1 := one_div_mul_cancel (by positivity)
  obtain ⟨K,hK⟩ := pair_tail h1 h2 hs
  let C : ℕ := 2 * (K ! + 3)
  refine ⟨C^(2*j), ?_⟩
  intro x hx
  refine count_bound _ x j C hj hx ?_ s hs he ?_
  · intro u hu
    obtain ⟨hu,ha,_⟩ := mem_filter.mp hu
    exact ⟨ha.1,mem_range.mp hu⟩
  · simpa only [C,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using fixed_exponent x K s hs (hK x)

end OMA.R_Erdos1073_erdos_1073_R2_H2_R1
