import OMAReductions.R_oeis_a001223_R1

-- Reduction oeis-a001223.R1.H1.R1 of step oeis-a001223.R1.H1
-- Credit: @vovakirdan

namespace OMA.R_oeis_a001223_R1_H1_R1

/-!
## Removing prime factors of multiplicity one

The monic prime tuple conjecture alone suffices whenever the common
slope is squarefree. To remove a fresh factor p, add offsets that
make exactly one class feasible modulo p. They are large enough that
divisibility can never be primality. At other small primes they all
imitate one original offset. Large primes are dealt with by counting.

Repeated prime factors require a separate input: a weak restriction
on concentration in a next digit for tuples already occurring
arbitrarily far out. Neither a main term nor a discrepancy rate is
needed. The second input is unused in squarefree_transfer and late_ratio.
The latter already gives both original prime-gap ratio claims.
-/
open Finset
open scoped Classical

/-- Ordinary prime tuples, with no congruence condition on the translate. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S.Nonempty →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ t + s) →
    ∃ t : ℕ, ∀ s ∈ S, (t + s).Prime

/-- If a tuple occurs unboundedly often, and p already divides the
slope, then in arbitrarily late finite windows no class of the
parameter modulo p takes a fraction as large as 1/(p-1). -/
def H2 : Prop :=
  ∀ (B p : ℕ) (S : Finset ℕ), 0 < B → p.Prime → p ∣ B → S.Nonempty →
    (∀ L : ℕ, ∃ t ≥ L, ∀ s ∈ S, (B*t + s).Prime) →
    ∀ L : ℕ, ∃ N : ℕ,
      let W := (Ico L N).filter (fun t => ∀ s ∈ S, (B*t + s).Prime)
      ∀ r < p, (p-1) * (W.filter (fun t => t % p = r)).card < W.card

/-- A single translate in the monic conjecture gives arbitrarily late
ones by moving all the offsets by the same amount. -/
lemma late_monic (tuples : H1) (S : Finset ℕ) (hs : S.Nonempty)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ t+s) (L : ℕ) :
    ∃ t ≥ L, ∀ s ∈ S, (t+s).Prime := by
  let T := S.image (fun s => L+s)
  have good (q : ℕ) (hq : q.Prime) : ∃ t : ℕ, ∀ s ∈ T, ¬ q ∣ t+s := by
    obtain ⟨t,ht⟩ := adm q hq
    refine ⟨t+L*(q-1),?_⟩
    intro x hx hdiv
    obtain ⟨s,hmem,rfl⟩ := mem_image.mp hx
    have e : t+L*(q-1)+(L+s) = (t+s)+L*q := by
      rw [show t+L*(q-1)+(L+s) = (t+s) + L*((q-1)+1) by ring, Nat.sub_add_cancel hq.one_le]
    rw [e] at hdiv
    exact ht s hmem ((Nat.dvd_add_iff_left (dvd_mul_left q L)).mpr hdiv)
  obtain ⟨t,h⟩ := tuples T (hs.image _) good
  exact ⟨t+L,Nat.le_add_left _ _,fun s hmem => by rw [add_assoc]; exact h _ (mem_image_of_mem _ hmem)⟩

/-- The elementary large-prime sieve, for a set rather than a list of offsets.
See also the indexed argument in the merged proof oeis-a001223.R1.H2. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001223.R1.H2.lean (via LTS Wiki)
lemma avoid_large {B q : ℕ} (S : Finset ℕ) (hq : q.Prime) (hb : ¬ q ∣ B)
    (hs : S.card < q) : ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ B*t + s := by
  by_contra! h
  choose g hg using h
  have inj : Set.InjOn g (range q : Finset ℕ) := by
    intro x hx y hy he
    have ax : B*x + g x ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (hg x).2
    have ay : B*y + g y ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (hg y).2
    rw [he] at ax
    have hc : Nat.gcd q B = 1 := hq.coprime_iff_not_dvd.mpr hb
    have e := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ (ax.trans ay.symm))
    exact (Nat.mod_eq_of_lt (mem_range.mp hx)).symm.trans
      ((show x % q = y % q from e).trans (Nat.mod_eq_of_lt (mem_range.mp hy)))
  have lim := card_le_card_of_injOn (s := range q) (t := S) g (fun t _ => (hg t).1) inj
  rw [card_range] at lim
  omega

/-- For a new factor p, impose a residue on the translate using large
auxiliary offsets. All the original offsets are preserved. -/
lemma force_residue {B p : ℕ} (S : Finset ℕ) (hB : 0 < B) (hp : p.Prime)
    (hfree : ¬ p ∣ B) (hs : S.Nonempty)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ B*p*t + s) :
    ∃ T : Finset ℕ, S ⊆ T ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ T, ¬ q ∣ B*t + s) ∧
      ∀ t : ℕ, (∀ s ∈ T, (B*t+s).Prime) → p ∣ t := by
  obtain ⟨a,ha⟩ := hs
  let Q := (range (S.card+p+1)).filter (fun q => q.Prime ∧ q ≠ p)
  let D := B * ∏ q ∈ Q, q
  have hd : 0 < D := Nat.mul_pos hB (prod_pos (fun q hq => (mem_filter.mp hq).2.1.pos))
  have cp : p.Coprime D := by
    apply Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hfree)
    exact Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes hp (mem_filter.mp hq).2.1).mpr (mem_filter.mp hq).2.2.symm)
  let u := fun r => (Nat.chineseRemainder cp r a).val + p * (D*2)
  have ul (r : ℕ) : p < u r := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < D*2 by omega) hp.pos
    dsimp [u]; omega
  have up (r : ℕ) : u r ≡ r [MOD p] := by
    have h := (Nat.chineseRemainder cp r a).property.1.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p (D*2)))
    simpa only [add_zero] using h
  have ud (r : ℕ) : u r ≡ a [MOD D] := by
    have h := (Nat.chineseRemainder cp r a).property.2.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right D 2) p))
    simpa only [add_zero] using h
  let R := (range p).erase 0
  let T := S ∪ R.image u
  have hsub : S ⊆ T := subset_union_left
  refine ⟨T,hsub,?_,?_⟩
  · intro q hq
    by_cases he : q = p
    · subst q
      obtain ⟨t,ht⟩ := adm p hp
      refine ⟨0,fun s hmem hdiv => ?_⟩
      rw [mul_zero,zero_add] at hdiv
      rcases mem_union.mp hmem with ho|hu
      · exact ht s ho (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left p B) t) hdiv)
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
      have hh := Nat.modEq_zero_iff_dvd.mp ((up r).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
      exact (mem_erase.mp hr).1 (Nat.eq_zero_of_dvd_of_lt hh (mem_range.mp (mem_erase.mp hr).2))
    by_cases hqd : q ∣ D
    · obtain ⟨t,ht⟩ := adm q hq
      refine ⟨p*t,fun s hmem hdiv => ?_⟩
      rw [← mul_assoc] at hdiv
      rcases mem_union.mp hmem with ho|hu
      · exact ht s ho hdiv
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
      have hh := (Nat.ModEq.of_dvd hqd (ud r)).add_left (B*p*t)
      exact ht a ha (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
    have hlarge : S.card + p < q := by
      by_contra! hle
      have hm : q ∈ Q := mem_filter.mpr ⟨mem_range.mpr (by omega),hq,he⟩
      exact hqd (dvd_mul_of_dvd_right (dvd_prod_of_mem id hm) B)
    apply avoid_large T hq (fun h => hqd (dvd_mul_of_dvd_left h _))
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans ((card_le_card (erase_subset _ _)).trans_eq (card_range p))) _)) hlarge
  · intro t hprime
    by_contra h
    have ht : ¬ p ∣ B*t := fun hdv => (hp.dvd_mul.mp hdv).elim hfree h
    have hn : B*t % p ≠ 0 := fun hzero => ht (Nat.dvd_of_mod_eq_zero hzero)
    have hlt := Nat.mod_lt (B*t) hp.pos
    let r := p - B*t % p
    have hr : r ∈ R := mem_erase.mpr ⟨by dsimp [r]; omega,mem_range.mpr (by dsimp [r]; omega)⟩
    have eq : B*t + u r ≡ 0 [MOD p] := by
      have hsum := (Nat.mod_modEq (B*t) p).symm.add (up r)
      rw [show B*t % p + r = p by dsimp [r]; omega] at hsum
      exact hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hp' := hprime (u r) (mem_union.mpr (Or.inr (mem_image_of_mem u hr)))
    have hdv := Nat.modEq_zero_iff_dvd.mp eq
    exact (ne_of_lt ((ul r).trans_le (Nat.le_add_left _ _)))
      ((Nat.prime_dvd_prime_iff_eq hp hp').mp hdv)

/-- For a repeated factor, the weak nonconcentration bound implies
that some prime value occurs in the zero class in the given window. -/
lemma next_digit (spread : H2) {B p : ℕ} (S : Finset ℕ)
    (hB : 0 < B) (hp : p.Prime) (hd : p ∣ B) (hs : S.Nonempty)
    (many : ∀ L : ℕ, ∃ t ≥ L, ∀ s ∈ S, (B*t+s).Prime) (L : ℕ) :
    ∃ t ≥ L, (∀ s ∈ S, (B*t+s).Prime) ∧ p ∣ t := by
  obtain ⟨N,hN⟩ := spread B p S hB hp hd hs many L
  let W := (Ico L N).filter (fun t => ∀ s ∈ S, (B*t+s).Prime)
  let R := (range p).erase 0
  by_contra no
  have inside (t : ℕ) (ht : t ∈ W) : t % p ∈ R := by
    obtain ⟨h0,h1⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨fun h => no ⟨t,(mem_Ico.mp h0).1,h1,Nat.dvd_of_mod_eq_zero h⟩,
      mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  have card : R.card = p-1 := by
    dsimp [R]; rw [card_erase_of_mem (mem_range.mpr hp.pos),card_range]
  have ne : R.Nonempty := card_pos.mp (by rw [card]; have := hp.two_le; omega)
  have he : ∑ r ∈ R, (W.filter (fun t => t % p = r)).card = W.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem inside]
  have hlt : ∑ r ∈ R, (p-1) * (W.filter (fun t => t % p = r)).card <
      ∑ _r ∈ R, W.card :=
    sum_lt_sum_of_nonempty ne (fun r hr => hN r (mem_range.mp (mem_erase.mp hr).2))
  rw [← mul_sum,he,sum_const,smul_eq_mul,card] at hlt
  exact lt_irrefl _ hlt

/-- Eliminate a prime at a time. The induction parameter A is the slope;
the number of shifts is allowed to increase at each fresh prime. -/
lemma transfer (tuples : H1) (A : ℕ) (hA : 0 < A) (cases : Squarefree A ∨ H2)
    (S : Finset ℕ) (hs : S.Nonempty)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ A*t+s) :
    ∀ L : ℕ, ∃ t ≥ L, ∀ s ∈ S, (A*t+s).Prime := by
  induction A using Nat.strong_induction_on generalizing S with
  | h A ih =>
    by_cases h : A = 1
    · subst A
      simp only [one_mul] at adm ⊢
      exact late_monic tuples S hs adm
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨B,hB⟩ := hpa
    rw [mul_comm] at hB
    subst A
    have hpos : 0 < B := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hA)
    have hlt : B < B*p := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
    have hc : Squarefree B ∨ H2 := by
      rcases cases with sq|spread
      · exact Or.inl (Nat.squarefree_iff_prime_squarefree.mpr (fun q hq hdiv =>
          Nat.squarefree_iff_prime_squarefree.mp sq q hq (dvd_mul_of_dvd_left hdiv p)))
      · exact Or.inr spread
    intro L
    have chooseT : ∃ t ≥ p*L, (∀ s ∈ S, (B*t+s).Prime) ∧ p ∣ t := by
      by_cases hd : p ∣ B
      · have spread : H2 := cases.resolve_left (fun sq =>
          Nat.squarefree_iff_prime_squarefree.mp sq p hp (Nat.mul_dvd_mul_right hd p))
        have old (q : ℕ) (hq : q.Prime) : ∃ t : ℕ, ∀ s ∈ S, ¬q ∣ B*t+s := by
          obtain ⟨u,hu⟩ := adm q hq
          exact ⟨p*u,fun s hmem => by rw [← mul_assoc]; exact hu s hmem⟩
        exact next_digit spread S hpos hp hd hs (ih B hlt hpos hc S hs old) (p*L)
      · obtain ⟨T,sub,good,force⟩ := force_residue S hpos hp hd hs adm
        obtain ⟨t,ht,prime⟩ := ih B hlt hpos hc T (hs.mono sub) good (p*L)
        exact ⟨t,ht,fun s hmem => prime s (sub hmem),force t prime⟩
    obtain ⟨_,hl,prime,t,rfl⟩ := chooseT
    exact ⟨t,Nat.le_of_mul_le_mul_left hl hp.pos,
      fun s hmem => by rw [mul_assoc]; exact prime s hmem⟩

/-- No hypothesis about next digits for a squarefree slope. -/
theorem squarefree_transfer (tuples : H1) {A : ℕ} (ha : 0 < A) (h : Squarefree A)
    (S : Finset ℕ) (hs : S.Nonempty)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ s ∈ S, ¬ q ∣ A*t+s) :
    ∀ L : ℕ, ∃ t ≥ L, ∀ s ∈ S, (A*t+s).Prime :=
  transfer tuples A ha (Or.inl h) S hs adm

/-!
Squarefree refinement of the CRT proof of the factorial-offset
case, followed by arbitrarily late prime gap patterns.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001223.R1.H2.lean (via LTS Wiki)


lemma P_prime (N h : ℕ) : (Nat.nth Nat.Prime (N + h)).Prime := Nat.prime_nth_prime _

lemma P_ge (N h : ℕ) : N + h < Nat.nth Nat.Prime (N + h) := by
  have := Nat.add_two_le_nth_prime (N + h)
  omega

lemma P_inj (N : ℕ) {h₁ h₂ : ℕ} (e : Nat.nth Nat.Prime (N + h₁) = Nat.nth Nat.Prime (N + h₂)) : h₁ = h₂ := by
  have := Nat.nth_injective Nat.infinite_setOfPred_prime e
  omega

/-- A product of distinct primes is only divisible by those primes. -/
lemma prime_dvd_prod {p N : ℕ} {H : Finset ℕ} (hp : p.Prime) (hd : p ∣ ∏ h ∈ H, Nat.nth Nat.Prime (N + h)) :
    ∃ h ∈ H, p = Nat.nth Nat.Prime (N + h) := by
  obtain ⟨h, hh, hdh⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  exact ⟨h, hh, (Nat.prime_dvd_prime_iff_eq hp (P_prime N h)).mp hdh⟩

lemma le_prod {N h : ℕ} {H : Finset ℕ} (hh : h ∈ H) : Nat.nth Nat.Prime (N + h) ≤ ∏ k ∈ H, Nat.nth Nat.Prime (N + k) := by
  apply Nat.le_of_dvd
  · exact Finset.prod_pos (fun k _ => (P_prime N k).pos)
  · exact Finset.dvd_prod_of_mem _ hh

/-- CRT construction: one large prime per omitted offset. -/
theorem squarefree_cover :
  ∀ (m : ℕ) (f : ℕ → ℕ), StrictMono f → f 0 = 0 →
    (∀ i ≤ m, (m+1).factorial ∣ f i) →
    ∃ A b : ℕ, 0 < A ∧ Squarefree A ∧
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ A*t + b + f i) ∧
      ∀ t h : ℕ, h ≤ f m → (∀ i ≤ m, h ≠ f i) → ¬ (A*t + b + h).Prime := by
  intro m f hf hf0 hdvd
  let N := f m + m + 2
  let H := (range (f m + 1)).filter (fun h => ∀ i ≤ m, h ≠ f i)
  let A := ∏ h ∈ H, Nat.nth Nat.Prime (N + h)
  have hs : ∀ h ∈ H, Nat.nth Nat.Prime (N + h) ≠ 0 := fun h _ => (P_prime N h).ne_zero
  have pp : Set.Pairwise (H : Set ℕ) (Function.onFun Nat.Coprime (fun h => Nat.nth Nat.Prime (N+h))) := by
    intro h₁ _ h₂ _ hne
    exact (Nat.coprime_primes (P_prime N h₁) (P_prime N h₂)).mpr (fun e => hne (P_inj N e))
  obtain ⟨b₀, hb₀⟩ := Nat.chineseRemainderOfFinset (fun h => Nat.nth Nat.Prime (N + h) - h) (fun h => Nat.nth Nat.Prime (N+h)) H hs pp
  have hApos : 0 < A := Finset.prod_pos (fun k _ => (P_prime N k).pos)
  -- each omitted offset gets its prime
  have kill : ∀ h ∈ H, Nat.nth Nat.Prime (N + h) ∣ b₀ + h := by
    intro h hh
    have hlt : h < Nat.nth Nat.Prime (N + h) := by have := P_ge N h; omega
    have c := (hb₀ h hh).add_right h
    rw [Nat.sub_add_cancel hlt.le] at c
    exact (Nat.modEq_zero_iff_dvd.mp (c.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
  have square : Squarefree A := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
      (fun i _ => (P_prime N i).prime.squarefree)
    intro i hi j hj hij
    exact Nat.coprime_iff_isRelPrime.mp (pp hi hj hij)
  refine ⟨A, b₀ + 2*A, hApos, square, ?_, ?_⟩
  · intro p hp
    by_cases hpA : p ∣ A
    · obtain ⟨h, hh, rfl⟩ := prime_dvd_prod hp hpA
      refine ⟨0, fun i hi hdiv => ?_⟩
      have hH := (Finset.mem_filter.mp hh)
      have hhle : h ≤ f m := by have := Finset.mem_range.mp hH.1; omega
      have hfi : f i ≤ f m := hf.monotone hi
      have hPh : f m < Nat.nth Nat.Prime (N + h) := by have := P_ge N h; omega
      have d1 : Nat.nth Nat.Prime (N + h) ∣ b₀ + f i := by
        have : Nat.nth Nat.Prime (N + h) ∣ 2*A := dvd_mul_of_dvd_right hpA 2
        have e : A*0 + (b₀ + 2*A) + f i = (b₀ + f i) + 2*A := by ring
        rw [e] at hdiv
        exact (Nat.dvd_add_left this).mp hdiv
      have d2 := kill h hh
      have c : b₀ + f i ≡ b₀ + h [MOD Nat.nth Nat.Prime (N + h)] :=
        (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
      have c2 := Nat.ModEq.add_left_cancel' b₀ c
      unfold Nat.ModEq at c2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c2
      exact hH.2 i hi c2.symm
    · by_cases hpm : p ≤ m + 1
      · have hpf : ∀ i ≤ m, p ∣ f i := fun i hi =>
          dvd_trans (Nat.dvd_factorial hp.pos hpm) (hdvd i hi)
        by_cases hb : p ∣ b₀ + 2*A
        · refine ⟨1, fun i hi hdiv => hpA ?_⟩
          have : p ∣ A*1 + (b₀ + 2*A) := (Nat.dvd_add_left (hpf i hi)).mp hdiv
          rw [mul_one] at this
          exact (Nat.dvd_add_left hb).mp this
        · refine ⟨0, fun i hi hdiv => hb ?_⟩
          rw [mul_zero, zero_add] at hdiv
          exact (Nat.dvd_add_left (hpf i hi)).mp hdiv
      · let S := (range (m+1)).image (fun i => (b₀+2*A)+f i)
        have hcard : S.card ≤ m+1 := card_image_le.trans_eq (card_range _)
        obtain ⟨t,ht⟩ := avoid_large S hp hpA (by omega)
        refine ⟨t,fun i hi => ?_⟩
        rw [add_assoc]
        exact ht _ (mem_image_of_mem _ (mem_range.mpr (by omega : i < m+1)))
  · intro t h hh hne hprime
    have hH : h ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hd : Nat.nth Nat.Prime (N + h) ∣ A*t + (b₀ + 2*A) + h := by
      have e : A*t + (b₀ + 2*A) + h = (b₀ + h) + A*(t+2) := by ring
      rw [e]
      exact dvd_add (kill h hH) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hH) _)
    have hle := le_prod (N := N) hH
    have hgt : Nat.nth Nat.Prime (N + h) < A*t + (b₀ + 2*A) + h := by
      have := (P_prime N h).two_le
      change Nat.nth Nat.Prime (N + h) ≤ A at hle
      nlinarith
    rcases hprime.eq_one_or_self_of_dvd _ hd with e | e
    · exact (P_prime N h).one_lt.ne' e
    · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a001223.R1.lean (via LTS Wiki)
/-- The gap-ratio application needs only ordinary prime tuples.
For each fixed separation, occurrences have unbounded index. -/
theorem late_ratio (tuples : H1) (N : ℕ) {x y j : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hj : 0 < j) :
    ∃ k ≥ N, x * OMA.S_oeis_a001223.gap (k+j) = y * OMA.S_oeis_a001223.gap k := by
  obtain ⟨f, hf, hf0, hfirst, hlast, hdvd⟩ := A001223.exists_scaled_gap_offsets hx hy hj
  obtain ⟨A,b,hA,hsq,hlocal,hcomposite⟩ := squarefree_cover (j+1) f hf hf0 (fun i _ => hdvd i)
  let S := (range (j+2)).image (fun i => b + f i)
  have mem (i : ℕ) (hi : i ≤ j+1) : b + f i ∈ S :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have hs : S.Nonempty := ⟨_,mem 0 (Nat.zero_le _)⟩
  have good (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ s ∈ S, ¬p ∣ A*t+s := by
    obtain ⟨t,h⟩ := hlocal p hp
    refine ⟨t,?_⟩
    intro s hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    rw [← add_assoc]
    exact h i (by have := mem_range.mp hi; omega)
  obtain ⟨t,htN,pr⟩ := squarefree_transfer tuples hA hsq S hs good (Nat.nth Nat.Prime N)
  have ht (i : ℕ) (hi : i ≤ j+1) : (A*t+b+f i).Prime := by
    rw [add_assoc]; exact pr _ (mem i hi)
  let z := A*t+b
  let run (i : ℕ) := z + f i
  have hrun : StrictMono run := fun _ _ hij => Nat.add_lt_add_left (hf hij) _
  have hbetween : ∀ i < j+1, ∀ q, run i < q → q < run (i+1) → ¬q.Prime := by
    intro i hi q hlo hhi
    change z + f i < q at hlo
    change q < z + f (i+1) at hhi
    have hbound := hf.monotone (show i+1 ≤ j+1 by omega)
    have hh := hcomposite t (q-z) (by omega) (by
      intro a _ h
      by_cases ha : a ≤ i
      · have := hf.monotone ha
        omega
      · have := hf.monotone (show i+1 ≤ a by omega)
        omega)
    change ¬(z + (q-z)).Prime at hh
    rwa [show z + (q-z) = q by omega] at hh
  obtain ⟨k,hk⟩ := A001223.consecutive_pattern_eq_nth run (j+1) hrun ht hbetween
  have h0 := hk 0 (by omega)
  have h1 := hk 1 (by omega)
  have hj0 := hk j (by omega)
  have hj1 := hk (j+1) le_rfl
  simp only [Nat.add_zero, ← Nat.add_assoc, run] at h0 h1 hj0 hj1
  have tb : t ≤ A*t := by simpa using Nat.mul_le_mul_right t hA
  have kn : N ≤ k := by
    by_contra! h
    have hxk : Nat.nth Nat.Prime k < Nat.nth Nat.Prime N := Nat.nth_strictMono Nat.infinite_setOfPred_prime h
    dsimp [z] at h0
    omega
  refine ⟨k, kn, ?_⟩
  unfold OMA.S_oeis_a001223.gap
  rw [hj1, hj0, h1, h0, Nat.add_sub_add_left, Nat.add_sub_add_left, hfirst, hlast]
  ac_rfl

theorem main : H1 → H2 → OMA.R_oeis_a001223_R1.H1 := by
  intro tuples spread m A b f ha _ adm
  let S := (range (m+1)).image (fun i => b + f i)
  have mem (i : ℕ) (hi : i ≤ m) : b + f i ∈ S :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have hs : S.Nonempty := ⟨_,mem 0 (Nat.zero_le _)⟩
  have hx (q : ℕ) (hq : q.Prime) : ∃ t : ℕ, ∀ s ∈ S, ¬q ∣ A*t+s := by
    obtain ⟨t,h⟩ := adm q hq
    refine ⟨t,?_⟩
    intro s hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    rw [← add_assoc]
    exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨t,_,h⟩ := transfer tuples A ha (Or.inr spread) S hs hx 0
  exact ⟨t,fun i hi => by rw [add_assoc]; exact h _ (mem i hi)⟩

end OMA.R_oeis_a001223_R1_H1_R1

