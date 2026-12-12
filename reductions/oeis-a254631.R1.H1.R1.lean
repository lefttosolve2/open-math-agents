import OMAReductions.R_oeis_a254631_R1

-- Credit: @billylubanski
namespace OMA.R_oeis_a254631_R1_H1_R1

open OMA.S_oeis_a254631 Finset

/-- Find a norm in the upper part of the allowable interval by checking
only the prime factors in the class 2 mod 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 1776 ≤ n → ∃ k : ℕ, 36*k^2 < 24*n+19 ∧ 24*n+19 ≤ 72*k^2 ∧
    ∀ p ∈ (24*n+19-36*k^2).primeFactors, p % 3 = 2 →
      Even ((24*n+19-36*k^2).factorization p)

/-- The elementary binary quadratic form criterion, with no interval restriction. -/
def H2 : Prop :=
  ∀ m : ℕ, (∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)) →
    ∃ r s : ℕ, m = r^2 + 3*s^2

/-- Checked initial range for both assertions in A254631. -/
def H3 : Prop :=
  ∀ n : ℕ, n < 1776 → 0 < a n ∧ (35 < n → 1 < a n)



section

private lemma residues (n k r s : ℕ)
    (he : 24*n+19 = r^2+3*s^2+36*k^2) :
    ∃ x t : ℕ, s = 2*x+1 ∧ r = 2*t ∧ t%3 ≠ 0 ∧ t%2 = k%2 := by
  have mod4 (a : ℕ) : a^2%4 = a%2 := by
    have h := Nat.mod_lt a (by decide : 0 < 4)
    rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)]
    interval_cases a%4 <;> decide
  have hr := mod4 r
  have hs := mod4 s
  have hkm := mod4 k
  have hr2 : r = 2*(r/2) := by omega
  have hs2 : s = 2*(s/2)+1 := by omega
  let t := r/2
  let x := s/2
  refine ⟨x,t,hs2,hr2,?_⟩
  have he' : 24*n+19 = 4*t^2+3*(2*x+1)^2+36*k^2 := by
    rw [he]
    change r^2+3*s^2+36*k^2 = 4*(r/2)^2+3*(2*(s/2)+1)^2+36*k^2
    have hrt : r^2 = 4*(r/2)^2 := by nlinarith only [congrArg (fun z : ℕ => z^2) hr2]
    rw [hrt, ← hs2]
  constructor
  · intro h0
    have ht3 : 3 ∣ t^2 := dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h0) (by decide : (2:ℕ) ≠ 0)
    omega
  · have hodd : (2*x+1)^2 = 4*(x*(x+1))+1 := by ring
    have := Nat.two_dvd_mul_add_one x
    have htm := mod4 t
    omega

/-- A signed t of the form ±r/2 is chosen to make 3k+t congruent to 2
modulo 6. The interval bound keeps both reconstructed coordinates nonnegative. -/
private lemma split_octagonal (k t : ℕ) (h3 : t%3 ≠ 0) (h2 : t%2 = k%2)
    (hle : t ≤ 3*k) :
    ∃ y z : ℕ, y+z=k ∧
      (t+3*z = 3*y+2 ∨ t+3*y+2 = 3*z) := by
  by_cases h : t%3 = 2
  · exact ⟨(3*k+t-2)/6, k-(3*k+t-2)/6, by omega, Or.inl (by omega)⟩
  · exact ⟨(3*k-t-2)/6, k-(3*k-t-2)/6, by omega, Or.inr (by omega)⟩

private lemma octagonal_identity (x y z t : ℕ)
    (ht : t+3*z = 3*y+2 ∨ t+3*y+2 = 3*z) :
    24*(x*(x+1)/2 + y*(3*y+2) + z*(3*z-2))+19 =
      (2*t)^2+3*(2*x+1)^2+36*(y+z)^2 := by
  have he := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one x)
  have hz : z*(3*z-2)+2*z = 3*z^2 := by
    rcases z with _ | z
    · decide
    have := Nat.sub_add_cancel (by omega : 2 ≤ 3*(z+1))
    nlinarith only [congrArg (fun w : ℕ => (z+1)*w) this]
  rcases ht with h | h
  · have hsq := congrArg (fun w : ℕ => w^2) h
    have hm := congrArg (fun w : ℕ => 6*z*w) h
    nlinarith only [he,hz,hsq,hm]
  · have hsq := congrArg (fun w : ℕ => w^2) h
    have hm := congrArg (fun w : ℕ => (6*y+4)*w) h
    nlinarith only [he,hz,hsq,hm]

private lemma bounded (x y z n : ℕ) (h : x*(x+1)/2+y*(3*y+2)+z*(3*z-2)=n) :
    x ≤ n ∧ y ≤ n ∧ z ≤ n := by
  have hx : x ≤ x*(x+1)/2 := by
    have : 2*x ≤ x*(x+1) := by nlinarith [Nat.mul_self_le_mul_self_iff.mpr (Nat.zero_le x)]
    omega
  have hy : y ≤ y*(3*y+2) := by nlinarith
  have hz : z ≤ z*(3*z-2) := by
    rcases z with _ | z
    · decide
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end

/-- Every norm representation in this window supplies a triple with y+z=k.
The value of k is retained, so different k give different triples. -/
theorem triple_of_norm (n k r s : ℕ) (hu : 24*n+19 ≤ 72*k^2)
    (he : 24*n+19 = r^2+3*s^2+36*k^2) :
    ∃ x y z : ℕ, s=2*x+1 ∧ y+z=k ∧ x*(x+1)/2+y*(3*y+2)+z*(3*z-2)=n := by
  obtain ⟨x,t,hx,ht,h3,h2⟩ := residues _ _ _ _ he
  have hle : t ≤ 3*k := by
    rw [ht] at he
    nlinarith
  obtain ⟨y,z,hk,hsgn⟩ := split_octagonal k t h3 h2 hle
  refine ⟨x,y,z,hx,hk,?_⟩
  have he' := octagonal_identity x y z t hsgn
  rw [hk, ← hx, ← ht, ← he] at he'
  omega

private lemma count_norm (n k : ℕ) (hu : 24*n+19 ≤ 72*k^2)
    (hnorm : ∃ r s : ℕ, 24*n+19 = r^2+3*s^2+36*k^2) :
    ∃ t ∈ ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t =>
      t.1*(t.1+1)/2 + t.2.1*(3*t.2.1+2) + t.2.2*(3*t.2.2-2) = n), t.2.1+t.2.2=k := by
  obtain ⟨r,s,h⟩ := hnorm
  obtain ⟨x,y,z,_,hk,he⟩ := triple_of_norm n k r s hu h
  obtain ⟨hx,hy,hz⟩ := bounded _ _ _ _ he
  refine ⟨(x,y,z),mem_filter.mpr ⟨?_,he⟩,hk⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy),mem_range.mpr (Nat.lt_succ_of_le hz)⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a254631_R1.H1 := by
  intro sieve norms small n
  by_cases hn : n < 1776
  · exact (small n hn).1
  obtain ⟨k,hl,hu,hk⟩ := sieve n (by omega)
  obtain ⟨r,s,he⟩ := norms _ hk
  obtain ⟨t,ht,_⟩ := count_norm n k hu ⟨r,s,by omega⟩
  exact card_pos.mpr ⟨t,ht⟩

/-- A pair of different admissible k suffices for the strict multiplicity
claim. The finite check also handles the smaller n. -/
theorem multiplicity_of_two_norms (small : H3)
    (h : ∀ n : ℕ, 1776 ≤ n → ∃ k l : ℕ, k ≠ l ∧
      (24*n+19 ≤ 72*k^2 ∧ ∃ r s : ℕ, 24*n+19 = r^2+3*s^2+36*k^2) ∧
      (24*n+19 ≤ 72*l^2 ∧ ∃ r s : ℕ, 24*n+19 = r^2+3*s^2+36*l^2)) :
    OMA.R_oeis_a254631_R1.H2 := by
  intro n hn
  by_cases hs : n < 1776
  · exact (small n hs).2 hn
  obtain ⟨k,l,hne,⟨hk,hr⟩,hl,hs'⟩ := h n (by omega)
  obtain ⟨t,ht,hkt⟩ := count_norm n k hk hr
  obtain ⟨u,hu,hlu⟩ := count_norm n l hl hs'
  exact one_lt_card.mpr ⟨t,ht,u,hu,fun he => hne (by rw [← hkt,← hlu,he])⟩

/-- Lower bounds for the number of nonnegative lattice points in the
specified part of the ellipsoid transfer with no loss of multiplicity. -/
theorem count_transfer (n : ℕ) (W : Finset (ℕ × ℕ × ℕ))
    (hw : ∀ v ∈ W, 24*n+19 = v.1^2+3*v.2.1^2+36*v.2.2^2 ∧
                       24*n+19 ≤ 72*v.2.2^2) : W.card ≤ a n := by
  classical
  let S := ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t =>
    t.1*(t.1+1)/2 + t.2.1*(3*t.2.1+2) + t.2.2*(3*t.2.2-2) = n)
  have hit : ∀ v : W, ∃ t : S, v.val.2.1 = 2*t.val.1+1 ∧ v.val.2.2 = t.val.2.1+t.val.2.2 := by
    intro v
    obtain ⟨he,hu⟩ := hw _ v.property
    obtain ⟨x,y,z,hx,hk,he⟩ := triple_of_norm n _ _ _ hu he
    obtain ⟨h1,h2,h3⟩ := bounded _ _ _ _ he
    refine ⟨⟨(x,y,z),mem_filter.mpr ⟨?_,he⟩⟩,hx,hk.symm⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h1),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2),mem_range.mpr (Nat.lt_succ_of_le h3)⟩⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro v w heq
    obtain ⟨hv1,hv2⟩ := hf v
    rw [heq, ← (hf w).1] at hv1
    rw [heq, ← (hf w).2] at hv2
    have hv := (hw _ v.property).1
    have hw' := (hw _ w.property).1
    rw [hv1,hv2] at hv
    have he : v.val.1 = w.val.1 := by
      apply Nat.mul_self_inj.mp
      rw [← sq, ← sq]
      omega
    exact Subtype.ext (Prod.ext he (Prod.ext hv1 hv2))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

end OMA.R_oeis_a254631_R1_H1_R1
