import OMAStatements.S_oeis_a185895

open Polynomial

namespace OeisA185895Conjecture3Lean4Web

open OMA.S_oeis_a185895

noncomputable section

private lemma q0 (s : Finset ℕ) :
    ∏ k ∈ s, (C (1 / (k.factorial : ℚ)) * X ^ k) =
      C (∏ k ∈ s, (1 / (k.factorial : ℚ))) * X ^ (∑ k ∈ s, k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, ih]
      simp only [Finset.prod_insert hk, C_mul, pow_add]
      ring

lemma q1 (n : ℕ) :
    P n = ∑ s ∈ (Finset.Icc 1 n).powerset,
      C ((-1 : ℚ) ^ s.card * ∏ k ∈ s, (1 / (k.factorial : ℚ))) *
        X ^ (∑ k ∈ s, k) := by
  classical
  rw [P, Finset.prod_sub]
  simp only [Finset.prod_const_one, q0]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mul_one]
  rw [show (-1 : Polynomial ℚ) = C (-1 : ℚ) by simp, ← C_pow, ← mul_assoc,
    ← C_mul]

lemma q2 (n N : ℕ) :
    coeff (P n) N = ∑ s ∈ (Finset.Icc 1 n).powerset,
      if (∑ k ∈ s, k) = N then
        (-1 : ℚ) ^ s.card * ∏ k ∈ s, (1 / (k.factorial : ℚ))
      else 0 := by
  rw [q1]
  simp only [finset_sum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [eq_comm]

lemma q3 (s : Finset ℕ) :
    (Nat.multinomial s id : ℚ) =
      ((∑ k ∈ s, k).factorial : ℚ) *
        ∏ k ∈ s, (1 / (k.factorial : ℚ)) := by
  rw [Nat.multinomial]
  rw [Nat.cast_div (Nat.prod_factorial_dvd_factorial_sum s id)]
  push_cast
  · simp [id_eq, div_eq_mul_inv, Finset.prod_inv_distrib]
  · positivity

def q4 (N : ℕ) : ℤ :=
  ∑ s ∈ (Finset.Icc 1 N).powerset,
    if (∑ k ∈ s, k) = N then
      (-1 : ℤ) ^ s.card * (Nat.multinomial s id : ℤ)
    else 0

lemma q5 (N : ℕ) :
    coeff (P N) N * (N.factorial : ℚ) = (q4 N : ℚ) := by
  rw [q2]
  rw [Finset.sum_mul]
  simp only [q4, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_zero]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rw [← h]
    calc
      ((-1 : ℚ) ^ s.card * ∏ k ∈ s, (1 / (k.factorial : ℚ))) *
          (((∑ k ∈ s, k).factorial : ℕ) : ℚ) =
        (-1 : ℚ) ^ s.card *
          (((∑ k ∈ s, k).factorial : ℚ) *
            ∏ k ∈ s, (1 / (k.factorial : ℚ))) := by ring
      _ = (-1 : ℚ) ^ s.card * (Nat.multinomial s id : ℚ) := by
        rw [← q3]
  · ring

theorem q6 {N : ℕ} (hN : N ≠ 0) : a N = q4 N := by
  rw [a, if_neg hN, q5]
  simp

end

end OeisA185895Conjecture3Lean4Web

open scoped BigOperators

namespace A185895Alt

lemma q7
    {p k m j : ℕ} (hp : p.Prime) (hj : 0 < j) (hpm : p ^ k ∣ p * m) :
    p ^ k ∣ p ^ j * m.choose j := by
  by_cases hjm : j ≤ m
  · have hm : m ≠ 0 := ne_of_gt (hj.trans_le hjm)
    have hc : m.choose j ≠ 0 := Nat.choose_ne_zero hjm
    have hpow : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hpow hc)]
    have hk : k ≤ (p * m).factorization p :=
      (hp.pow_dvd_iff_le_factorization (mul_ne_zero hp.ne_zero hm)).mp hpm
    have hjm' : j - 1 ≤ m - 1 := Nat.sub_le_sub_right hjm 1
    have hc' : (m - 1).choose (j - 1) ≠ 0 := Nat.choose_ne_zero hjm'
    have hchoose :
        m * (m - 1).choose (j - 1) = m.choose j * j := by
      simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm),
        Nat.sub_add_cancel hj] using Nat.add_one_mul_choose_eq (m - 1) (j - 1)
    have hfac := congrArg (fun x : ℕ ↦ x.factorization p) hchoose
    change (m * (m - 1).choose (j - 1)).factorization p =
      (m.choose j * j).factorization p at hfac
    rw [Nat.factorization_mul hm hc', Nat.factorization_mul hc hj.ne'] at hfac
    have hvj : j.factorization p < j := Nat.factorization_lt p hj.ne'
    rw [Nat.factorization_mul hp.ne_zero hm] at hk
    simp only [Finsupp.add_apply, hp.factorization_self] at hk
    rw [Nat.factorization_mul hpow hc, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hk hfac ⊢
    omega
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hjm), mul_zero]
    exact dvd_zero _

lemma q8
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m)
    {R : Type*} [CommSemiring R] [CharP R (p ^ k)] (A Q : R) :
    (A + (p : R) * Q) ^ m = A ^ m := by
  rw [add_comm, add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hdvd : p ^ k ∣ p ^ i * m.choose i :=
      q7 hp hi_pos hpm
    have hz : ((p ^ i * m.choose i : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R (p ^ k) (p ^ i * m.choose i)).2 hdvd
    rw [mul_pow]
    push_cast at hz
    calc
      (p : R) ^ i * Q ^ i * A ^ (m - i) * (m.choose i : R) =
          ((p : R) ^ i * (m.choose i : R)) *
            (Q ^ i * A ^ (m - i)) := by ring
      _ = 0 := by rw [hz, zero_mul]
  · intro h
    simp at h

lemma q9
    {p : ℕ} (hp : p.Prime) {R α : Type*} [CommSemiring R]
    (s : Finset α) (f : α → R) :
    ∃ Q : R, (∑ i ∈ s, f i) ^ p = (∑ i ∈ s, (f i) ^ p) + (p : R) * Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simp [hp.ne_zero]
  | @insert a s ha ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨T, hT⟩ := exists_add_pow_prime_eq hp (f a) (∑ i ∈ s, f i)
      refine ⟨Q + f a * (∑ i ∈ s, f i) * T, ?_⟩
      simp only [Finset.sum_insert ha]
      rw [hT, hQ]
      ring

lemma qa
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m)
    {R α : Type*} [CommSemiring R] [CharP R (p ^ k)]
    (s : Finset α) (f : α → R) :
    (∑ i ∈ s, f i) ^ (p * m) = (∑ i ∈ s, (f i) ^ p) ^ m := by
  obtain ⟨Q, hQ⟩ := q9 hp s f
  rw [pow_mul, hQ, q8 hp hpm]

open MvPolynomial

variable {R α : Type*} [CommSemiring R] [Fintype α]

noncomputable def qb (f : α → ℕ) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

lemma qc (f : α → ℕ) (i : α) : qb f i = f i := by
  simp [qb]

lemma qd (f : α → ℕ) :
    (qb f).support ⊆ (Finset.univ : Finset α) := by
  exact Finset.subset_univ _

lemma qe (f : α → ℕ) :
    (∏ i : α, (X i : MvPolynomial α R) ^ f i) = monomial (qb f) 1 := by
  rw [← prod_X_pow_eq_monomial]
  rw [Finset.prod_subset (qd f)]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [qc]
  · intro i hi hnot
    have hz : qb f i = 0 := by simpa [Finsupp.mem_support_iff] using hnot
    rw [hz, pow_zero]

lemma qf : Function.Injective (qb : (α → ℕ) → (α →₀ ℕ)) := by
  exact Finsupp.equivFunOnFinite.symm.injective

lemma qg (f : α → ℕ) (N : ℕ) :
    coeff (qb f) ((∑ i : α, X i) ^ N : MvPolynomial α R) =
      if (∑ i : α, f i) = N then (Nat.multinomial Finset.univ f : R) else 0 := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  simp_rw [← MvPolynomial.C_eq_coe_nat]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    qe, MvPolynomial.coeff_monomial]
  by_cases hsum : (∑ i : α, f i) = N
  · rw [if_pos hsum]
    rw [Finset.sum_eq_single f]
    · simp
    · intro g hg hgf
      have heg : qb g ≠ qb f := fun h ↦ hgf (qf h)
      simp [heg]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_piAntidiag.mpr ⟨by simpa using hsum, fun _ _ ↦ Finset.mem_univ _⟩
  · rw [if_neg hsum]
    apply Finset.sum_eq_zero
    intro g hg
    have hgf : qb g ≠ qb f := by
      intro h
      have : g = f := qf h
      subst g
      have hsum' := (Finset.mem_piAntidiag.mp hg).1
      apply hsum
      simpa using hsum'
    simp [hgf]

lemma qh
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m)
    (f : α → ℕ) (hsum : (∑ i : α, f i) = p * m) :
    (Nat.multinomial Finset.univ f : ZMod (p ^ k)) =
      if ∀ i, p ∣ f i then
        (Nat.multinomial Finset.univ (fun i ↦ f i / p) : ZMod (p ^ k))
      else 0 := by
  classical
  let S : MvPolynomial α (ZMod (p ^ k)) := ∑ i : α, X i
  have hpoly : S ^ (p * m) = expand p (S ^ m) := by
    calc
      S ^ (p * m) = (∑ i : α, (X i : MvPolynomial α (ZMod (p ^ k))) ^ p) ^ m := by
        simpa [S] using qa hp hpm
          (Finset.univ : Finset α) (fun i ↦ (X i : MvPolynomial α (ZMod (p ^ k))))
      _ = expand p (S ^ m) := by simp [S]
  have hcoeff := congrArg (MvPolynomial.coeff (qb f)) hpoly
  rw [qg f (p * m), if_pos hsum] at hcoeff
  by_cases hdiv : ∀ i, p ∣ f i
  · rw [if_pos hdiv]
    let g : α → ℕ := fun i ↦ f i / p
    have hfg : qb f = p • qb g := by
      ext i
      simp only [qc, Finsupp.smul_apply, smul_eq_mul, g]
      exact (Nat.mul_div_cancel' (hdiv i)).symm
    have hsumg : (∑ i : α, g i) = m := by
      have hp_sum : p * (∑ i : α, g i) = p * m := by
        calc
          p * (∑ i : α, g i) = ∑ i : α, p * g i := by
            rw [Finset.mul_sum]
          _ = ∑ i : α, f i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact Nat.mul_div_cancel' (hdiv i)
          _ = p * m := hsum
      exact Nat.eq_of_mul_eq_mul_left hp.pos hp_sum
    rw [hfg, MvPolynomial.coeff_expand_smul p hp.ne_zero,
      qg g m, if_pos hsumg] at hcoeff
    simpa [g] using hcoeff
  · rw [if_neg hdiv]
    push_neg at hdiv
    obtain ⟨i, hi⟩ := hdiv
    have hz : (expand p (S ^ m)).coeff (qb f) = 0 :=
      MvPolynomial.coeff_expand_of_not_dvd (S ^ m) (by simpa [qc] using hi)
    exact hcoeff.trans hz

lemma qi (s : Finset ℕ) (f : ℕ → ℕ) :
    Nat.multinomial (Finset.univ : Finset s) (fun x : s ↦ f x) =
      Nat.multinomial s f := by
  unfold Nat.multinomial
  rw [Finset.univ_eq_attach, Finset.sum_attach]
  congr 1
  exact Finset.prod_attach s (fun x ↦ (f x).factorial)

lemma qj
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m)
    (s : Finset ℕ) (hsum : ∑ x ∈ s, x = p * m) :
    (Nat.multinomial s id : ZMod (p ^ k)) =
      if ∀ x ∈ s, p ∣ x then
        (Nat.multinomial (s.image (· / p)) id : ZMod (p ^ k))
      else 0 := by
  classical
  have hsum' : ∑ x : s, (x : ℕ) = p * m := by
    calc
      ∑ x : s, (x : ℕ) = ∑ x ∈ s, x := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach s id
      _ = p * m := hsum
  have h := qh hp hpm
    (fun x : s ↦ (x : ℕ)) hsum'
  have hsub_id :
      Nat.multinomial (Finset.univ : Finset s) (fun x : s ↦ (x : ℕ)) =
        Nat.multinomial s id := by
    simpa only [id_eq] using qi s id
  rw [hsub_id] at h
  by_cases hd : ∀ x ∈ s, p ∣ x
  · rw [if_pos hd]
    rw [if_pos (fun x : s ↦ hd x x.property)] at h
    have hinj : Set.InjOn (· / p) s := by
      intro x hx y hy hxy
      calc
        x = p * (x / p) := (Nat.mul_div_cancel' (hd x hx)).symm
        _ = p * (y / p) := congrArg (p * ·) hxy
        _ = y := Nat.mul_div_cancel' (hd y hy)
    have hsub_div :
        Nat.multinomial (Finset.univ : Finset s) (fun x : s ↦ (x : ℕ) / p) =
          Nat.multinomial s (fun x ↦ x / p) :=
      qi s (fun x ↦ x / p)
    rw [hsub_div] at h
    have himage :
        Nat.multinomial (s.image (· / p)) id =
          Nat.multinomial s (fun x ↦ x / p) := by
      unfold Nat.multinomial
      rw [Finset.sum_image hinj, Finset.prod_image hinj]
      simp only [id_eq]
    rw [← himage] at h
    exact h
  · rw [if_neg hd]
    have hd' : ¬ ∀ x : s, p ∣ (x : ℕ) := by
      intro hd'
      apply hd
      intro x hx
      exact hd' ⟨x, hx⟩
    rw [if_neg hd'] at h
    exact h

def scale (p : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (p * ·)

lemma qk {p : ℕ} (hp : 0 < p) :
    Function.Injective (p * · : ℕ → ℕ) := by
  intro a b h
  exact Nat.mul_left_cancel hp h

@[simp] lemma ql {p : ℕ} (hp : 0 < p) (s : Finset ℕ) :
    (scale p s).card = s.card :=
  Finset.card_image_of_injective s (qk hp)

lemma qm {p x : ℕ} {s : Finset ℕ} :
    x ∈ scale p s ↔ ∃ y ∈ s, p * y = x := by
  simp [scale, eq_comm]

lemma qn {p M : ℕ} (hp : 0 < p) {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 M) :
    scale p s ⊆ Finset.Icc 1 (p * M) := by
  intro x hx
  rw [qm] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyI := hs hy
  simp only [Finset.mem_Icc] at hyI ⊢
  constructor <;> nlinarith

lemma qo {p : ℕ} (_hp : 0 < p) (s : Finset ℕ)
    (hdiv : ∀ x ∈ s, p ∣ x) :
    scale p (s.image (· / p)) = s := by
  ext x
  constructor
  · intro hx
    rw [qm] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa [Nat.mul_div_cancel' (hdiv z hz)] using hz
  · intro hx
    rw [qm]
    refine ⟨x / p, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    exact Nat.mul_div_cancel' (hdiv x hx)

lemma qp {p : ℕ} (s : Finset ℕ)
    (hdiv : ∀ x ∈ s, p ∣ x) : Set.InjOn (· / p) s := by
  intro x hx y hy hxy
  calc
    x = p * (x / p) := (Nat.mul_div_cancel' (hdiv x hx)).symm
    _ = p * (y / p) := congrArg (p * ·) hxy
    _ = y := Nat.mul_div_cancel' (hdiv y hy)

lemma qq {p M : ℕ} (hp : 0 < p) {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 (p * M)) (hdiv : ∀ x ∈ s, p ∣ x) :
    s.image (· / p) ⊆ Finset.Icc 1 M := by
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzI := hs hz
  simp only [Finset.mem_Icc] at hzI ⊢
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hzI.1 (hdiv z hz)) hp))
  · exact Nat.div_le_of_le_mul hzI.2

lemma qr {p M : ℕ} (hp : 0 < p) {s : Finset ℕ}
    (hsum : ∑ x ∈ s, x = p * M) (hdiv : ∀ x ∈ s, p ∣ x) :
    ∑ x ∈ s.image (· / p), x = M := by
  rw [Finset.sum_image (qp s hdiv)]
  rw [← Nat.sum_div hdiv, hsum]
  simp [hp.ne']

lemma qs {p : ℕ} (hp : 0 < p) (s : Finset ℕ) :
    (scale p s).image (· / p) = s := by
  ext x
  simp [scale, hp.ne']

def qt (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (fun s ↦ ∑ x ∈ s, x = N)

lemma qu {N : ℕ} {s : Finset ℕ} :
    s ∈ qt N ↔ s ⊆ Finset.Icc 1 N ∧ ∑ x ∈ s, x = N := by
  simp [qt]

lemma qv {p M : ℕ} (hp : 0 < p) {s : Finset ℕ}
    (hs : s ∈ qt M) : scale p s ∈ qt (p * M) := by
  rw [qu] at hs ⊢
  exact ⟨qn hp hs.1, by
    rw [show ∑ x ∈ scale p s, x = p * ∑ x ∈ s, x by
      rw [scale, Finset.sum_image]
      · simp [Finset.mul_sum]
      · exact fun _ _ _ _ h ↦ qk hp h]
    rw [hs.2]⟩

lemma qw {p M : ℕ} (hp : 0 < p) {s : Finset ℕ}
    (hs : s ∈ qt (p * M)) (hdiv : ∀ x ∈ s, p ∣ x) :
    s.image (· / p) ∈ qt M := by
  rw [qu] at hs ⊢
  exact ⟨qq hp hs.1 hdiv, qr hp hs.2 hdiv⟩

lemma qx {p : ℕ} {s : Finset ℕ} {x : ℕ}
    (hx : x ∈ scale p s) : p ∣ x := by
  rw [qm] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact dvd_mul_right p y

def qy (p : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, p ∣ x

noncomputable instance divisibleDecidable (p : ℕ) (s : Finset ℕ) :
    Decidable (qy p s) :=
  Classical.propDecidable _

def qz (q : ℕ) (s : Finset ℕ) : ZMod q :=
  (-1 : ZMod q) ^ s.card * (Nat.multinomial s id : ZMod q)

def qA (p q : ℕ) (s : Finset ℕ) : ZMod q :=
  (-1 : ZMod q) ^ s.card *
    (Nat.multinomial (s.image (· / p)) id : ZMod q)

lemma qB
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m)
    {s : Finset ℕ} (hs : s ∈ qt (p * m)) :
    qz (p ^ k) s =
      if qy p s then qA p (p ^ k) s else 0 := by
  classical
  rw [qz, qA]
  have hsum : ∑ x ∈ s, x = p * m := (qu.mp hs).2
  rw [qj hp hpm s hsum]
  by_cases hd : qy p s
  · have hd' : ∀ x ∈ s, p ∣ x := by simpa [qy] using hd
    rw [if_pos hd', if_pos hd]
  · have hd' : ¬ ∀ x ∈ s, p ∣ x := by simpa [qy] using hd
    rw [if_neg hd', if_neg hd, mul_zero]

theorem qC
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m) :
    ∑ s ∈ qt (p * m), qz (p ^ k) s =
      ∑ s ∈ qt m, qz (p ^ k) s := by
  classical
  calc
    ∑ s ∈ qt (p * m), qz (p ^ k) s =
        ∑ s ∈ qt (p * m),
          if qy p s then qA p (p ^ k) s else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact qB hp hpm hs
    _ = ∑ s ∈ (qt (p * m)).filter (qy p),
          qA p (p ^ k) s := by
      rw [Finset.sum_filter]
    _ = ∑ s ∈ qt m, qz (p ^ k) s := by
      symm
      apply Finset.sum_nbij' (scale p) (fun s ↦ s.image (· / p))
      · intro s hs
        rw [Finset.mem_filter]
        refine ⟨qv hp.pos hs, ?_⟩
        intro x hx
        exact qx hx
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact qw hp.pos hs.1 hs.2
      · intro s hs
        exact qs hp.pos s
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact qo hp.pos s hs.2
      · intro s hs
        simp [qz, qA, qs hp.pos, ql hp.pos]

def qD (N : ℕ) : ℤ :=
  ∑ s ∈ qt N,
    (-1 : ℤ) ^ s.card * (Nat.multinomial s id : ℤ)

lemma qE (q N : ℕ) :
    (qD N : ZMod q) =
      ∑ s ∈ qt N, qz q s := by
  classical
  simp [qD, qz]

theorem qF
    {p k m : ℕ} (hp : p.Prime) (hpm : p ^ k ∣ p * m) :
    Int.ModEq ((p : ℤ) ^ k) (qD (p * m)) (qD m) := by
  have hz := qC hp hpm
  rw [← qE (p ^ k) (p * m),
    ← qE (p ^ k) m] at hz
  have hm := (ZMod.intCast_eq_intCast_iff
    (qD (p * m)) (qD m) (p ^ k)).mp hz
  simpa only [Int.natCast_pow] using hm

theorem qG
    {p n k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Int.ModEq ((p : ℤ) ^ k)
      (qD (n * p ^ k))
      (qD (n * p ^ (k - 1))) := by
  let m := n * p ^ (k - 1)
  have hindex : p * m = n * p ^ k := by
    calc
      p * m = n * (p ^ (k - 1) * p) := by simp [m, mul_comm, mul_left_comm]
      _ = n * p ^ ((k - 1) + 1) := by rw [pow_succ]
      _ = n * p ^ k := by rw [Nat.sub_add_cancel hk]
  have hpm : p ^ k ∣ p * m := by
    rw [hindex]
    exact dvd_mul_left (p ^ k) n
  simpa only [hindex, m] using qF hp hpm

end A185895Alt

namespace OeisA185895Conjecture3Lean4Web

open OMA.S_oeis_a185895

open A185895Alt

lemma qH (N : ℕ) :
    q4 N = qD N := by
  classical
  simp only [q4, qD, qt, Finset.sum_filter]

theorem qI (p : ℕ) (hp : p.Prime) (n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ k] := by
  have hleft : n * p ^ k ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos hn (Nat.pow_pos hp.pos))
  have hright : n * p ^ (k - 1) ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos hn (Nat.pow_pos hp.pos))
  rw [q6 hleft, q6 hright,
    qH, qH]
  exact qG hp hk

end OeisA185895Conjecture3Lean4Web

theorem OMA.solution : type_of% @OMA.S_oeis_a185895.main :=
  fun p hp n k hn hk => OeisA185895Conjecture3Lean4Web.qI p hp n k hn hk
