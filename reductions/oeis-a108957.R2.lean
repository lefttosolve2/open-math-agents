import OMAStatements.S_oeis_a108957

/-!
# OEIS A108957. A simultaneous CRT construction

Credit: @czm111111 with OpenAI Codex. Statement by @unserus.
The single-side primorial estimates in #112200 and desk notes by
@perturbedmuffin and @YevhenDiachenko0 suggested using a bound on the rough part.

A mathematical argument for the two inputs, including code for the finite
sums, is at
https://github.com/czm111111/open-math-agents/tree/81b49f74da2b63c681d1ebc116e0495a1f6cce25/research/oeis-a108957

Only two quantitative prime estimates are assumed. Below we prove
the finite-field assertion, the greedy two-array construction,
the allocation of exceptional primes, CRT, and the divisor sum estimates.
No infinitude assumption on special primes is needed.
-/

namespace OMA.R_oeis_a108957_R2

open OMA.S_oeis_a108957 Finset Real ArithmeticFunction

/-- Reciprocal mass bounds on the two prime-pair pools. In the first
pool we have set aside five primes of weight between .189 and .190.
The second estimate in each pair only needs a cutoff of 1000. -/
def H1 : Prop :=
  ∀ (t : ℕ) (s : Finset ℕ), (t = 2 ∨ t = 4) →
    (∀ p ∈ s, Nat.Prime p ∧ 5 < p ∧ p % 8 = t + 1 ∧
      p ∉ ({11,19,59,83,211} : Finset ℕ) ∧
      (Nat.Prime ((p-1)/t) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) →
    (∑ p ∈ s, (1:ℝ) / ((p:ℝ)-1)) ≤ (if t = 2 then 0.240 else 0.450) ∧
    (∑ p ∈ s with p ≤ 1000, (1:ℝ) / ((p:ℝ)-1)) ≤ (if t = 2 then 0.190 else 0.320)

/-- Purely numerical packing bound. Group the remaining primes by
divisors of p-1. Each group has a maximum permitted load. The estimate
includes the current prime and the reciprocal sum at earlier primes.
Here non-generating primes are omitted, as they need no load. -/
def H2 : Prop :=
  ∀ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ 5 < p ∧ p ∉ ({11,19,59,83,211} : Finset ℕ) ∧
      ¬ (p % 8 = 3 ∧ (Nat.Prime ((p-1)/2) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) ∧
      ¬ (p % 8 = 5 ∧ (Nat.Prime ((p-1)/4) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) ∧
      (∀ x : ZMod p, ∃ k : ℕ, x = 2^k ∨ x+1 = 2^k)) →
    ∃ (I : Finset ℕ) (f d : ℕ → ℕ) (B : ℕ → ℝ),
      (∑ i ∈ I, B i) ≤ 0.095 ∧
      (∀ i ∈ I, 0 < d i ∧ 0 ≤ B i) ∧
      (∀ p ∈ s, f p ∈ I ∧ d (f p) ∣ p-1 ∧
        (1:ℝ) / ((p:ℝ)-1) + (if (d (f p))^4 + 4*(d (f p))^2 < p then 1 else 2) *
          (∑ q ∈ s with f q = f p ∧ q < p, 1 / ((q:ℝ)-1)) / d (f p) ≤ B (f p))

lemma small_nonzero {p : ℕ} (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have h' : ¬ p ∣ 2 := fun he => (not_le.mpr h) (Nat.le_of_dvd (by decide) he)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h'

lemma minus_ne_one {p : ℕ} (h : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro he
  apply small_nonzero h
  linear_combination -he

lemma two_half {p : ℕ} (hp : p.Prime) (hr : p % 8 = 3 ∨ p % 8 = 5) :
    (2 : ZMod p)^(p/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega : p ≠ 2), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega : ¬ p % 2 = 0),
    if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7))] at h
  simpa using h.symm

lemma parity_hit {p k : ℕ} (hp : p.Prime) (hr : p % 8 = 3)
    (h : (2 : ZMod p)^k = -1) : k % 2 = 1 := by
  have h1 := two_half hp (.inl hr)
  have h2 : (-1 : ZMod p)^k = -1 := by
    nth_rw 1 [← h1]
    rw [← pow_mul, mul_comm, pow_mul, h]
    exact Odd.neg_one_pow (show Odd (p/2) from ⟨p/4, by omega⟩)
  by_contra hn
  have h3 : (-1 : ZMod p)^k = 1 :=
    Even.neg_one_pow (show Even k from ⟨k/2, by omega⟩)
  exact minus_ne_one (by omega : 2 < p) (h2.symm.trans h3)

lemma even_hit {p k : ℕ} (hp : p.Prime) (hr : p % 8 = 3)
    (h : (2 : ZMod p)^k = 1) : k % 2 = 0 := by
  have h1 := two_half hp (.inl hr)
  have h2 : (-1 : ZMod p)^k = 1 := by
    nth_rw 1 [← h1]
    rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  by_contra hn
  have h3 : (-1 : ZMod p)^k = -1 :=
    Odd.neg_one_pow (show Odd k from ⟨k/2, by omega⟩)
  exact minus_ne_one (by omega : 2 < p) (h3.symm.trans h2)

lemma four_hit {p k : ℕ} (hp : p.Prime) (hr : p % 8 = 5)
    (h : (2 : ZMod p)^k = -1) : k % 4 = 2 := by
  have h1 := two_half hp (.inr hr)
  have h2 : (-1 : ZMod p)^k = 1 := by
    nth_rw 1 [← h1]
    rw [← pow_mul, mul_comm, pow_mul, h]
    exact Even.neg_one_pow (show Even (p/2) from ⟨p/4, by omega⟩)
  have hk : k % 2 = 0 := by
    by_contra hn
    have h3 : (-1 : ZMod p)^k = -1 :=
      Odd.neg_one_pow (show Odd k from ⟨k/2, by omega⟩)
    exact minus_ne_one (by omega : 2 < p) (h3.symm.trans h2)
  have h3 : (-1 : ZMod p)^(k/2) = -1 := by
    nth_rw 1 [← h1]
    rw [← pow_mul, show p/2*(k/2) = k*(p/4) from by
      conv => lhs; rw [show p / 2 = 2 * (p/4) by omega]
      conv => rhs; lhs; rw [show k = 2 * (k/2) by omega]
      ring, pow_mul, h]
    exact Odd.neg_one_pow (show Odd (p/4) from ⟨p/8, by omega⟩)
  by_contra hn
  have h4 : (-1 : ZMod p)^(k/2) = 1 :=
    Even.neg_one_pow (show Even (k/2) from ⟨k/4, by omega⟩)
  exact minus_ne_one (by omega : 2 < p) (h3.symm.trans h4)

lemma zero_m {p c k : ℕ} (hp : p.Prime) (h : 2 < p) (hc : c ≤ 1)
    (he : (-1:ZMod p) + c = 2^k) : c = 0 ∧ (2:ZMod p)^k = -1 := by
  interval_cases c
  · simpa using he.symm
  · let : Fact p.Prime := ⟨hp⟩
    exfalso
    exact (pow_ne_zero k (small_nonzero h)) (by simpa using he.symm)

/-! ## Finite field input -/

/-- Collision bound in the presence of an empty cell. -/
lemma empty_cell {α ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (f : α → ι) (i : ι) (hi : ∀ x ∈ s, f x ≠ i) :
    s.card^2 ≤ (Fintype.card ι - 1) *
      ((s ×ˢ s).filter (fun z => f z.1 = f z.2)).card := by
  let t := (univ : Finset ι).erase i
  let N := fun j => (s.filter (fun x => f x = j)).card
  let E := (s ×ˢ s).filter (fun z => f z.1 = f z.2)
  have ht (x : α) (hx : x ∈ s) : f x ∈ t :=
    mem_erase.mpr ⟨hi x hx,mem_univ _⟩
  have hsum : ∑ j ∈ t, N j = s.card := by
    unfold N
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem ht]
  have he (z : α × α) (hz : z ∈ E) : f z.1 ∈ t :=
    ht _ (mem_product.mp (mem_filter.mp hz).1).1
  have hsq : ∑ j ∈ t, N j ^ 2 = E.card := by
    conv => rhs; rw [← filter_true_of_mem he, ← sum_card_fiberwise_eq_card_filter
      (g:=fun z : α × α => f z.1)]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hj : E.filter (fun z => f z.1 = j) =
        (s.filter (fun x => f x = j)) ×ˢ (s.filter (fun x => f x = j)) := by
      ext z
      simp only [E,mem_filter,mem_product]
      grind
    rw [hj, card_product, sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => 1) N
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.cast_id, mul_one, hsum,
    hsq, show t.card = Fintype.card ι - 1 from by simp [t]] using h

lemma large_enough (p d q : ℕ) (hp : 2 < p) (hd : 0 < d)
    (hq : d*q = p-1) (h : d^4+4*d^2 < p) :
    (d*d-1)*((p-2)+q*q) < (p-2)^2 := by
  have hm : 1 ≤ d*d := Nat.mul_pos hd hd
  zify [show 2 ≤ p by omega, hm, show 1 ≤ p by omega] at hq h ⊢
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hx : (d:ℤ)^2 ≥ 1 := by nlinarith
  have hv := congrArg (fun a : ℤ => a^2) hq
  have hg : (d:ℤ)^2 * ((d*d-1)*((p-2)+q*q)) < d^2 * (p-2)^2 := by
    have hh : (0:ℤ) ≤ p - (d^4 + d^2 + 2) := by linarith
    have hu : (0:ℤ) ≤ p * (p - (d^4 + d^2 + 2)) :=
      mul_nonneg (by positivity) hh
    linear_combination (norm := ring_nf) (d^2-1)*hv + hu
    nlinarith [sq_nonneg ((d:ℤ)^2)]
  exact lt_of_mul_lt_mul_left hg (by positivity)

lemma ratio_unique {K : Type} [Field K] (x y a b : K) (h : x ≠ y)
    (hx : x ≠ 0) (hx' : x + 1 ≠ 0) (ha : a ≠ 0) (ha' : a+1 ≠ 0)
    (hr : y / x = b / a) (hs : (y+1)/(x+1) = (b+1)/(a+1)) :
    x = a ∧ y = b := by
  have h1 := (div_eq_div_iff hx ha).mp hr
  have h2 := (div_eq_div_iff hx' ha').mp hs
  have hm : (x-y)*(x-a) = 0 := by
    linear_combination (x+1)*h1 - x*h2
  have he := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h)
  have ha₀ := sub_eq_zero.mp he
  subst a
  exact ⟨rfl, mul_right_cancel₀ hx h1⟩

lemma collision_bound {K ι : Type} [Field K] [DecidableEq K] [DecidableEq ι]
    (s : Finset K) (f : K → ι) (G : Finset K)
    (hs : ∀ x ∈ s, x ≠ 0 ∧ x+1 ≠ 0)
    (hg : ∀ x y : K, x ≠ 0 → y ≠ 0 → f x = f y → y/x ∈ G) :
    let F := fun x => (f x, f (x+1))
    ((s ×ˢ s).filter (fun z => F z.1 = F z.2)).card ≤ s.card + G.card*G.card := by
  intro F
  let E := (s ×ˢ s).filter (fun z => F z.1 = F z.2)
  let D := E.filter (fun z => z.1 = z.2)
  let U := E.filter (fun z => ¬ z.1 = z.2)
  have hd : D.card ≤ s.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    · intro z hz w hw h
      exact Prod.ext h (by rw [← (mem_filter.mp hz).2, ← (mem_filter.mp hw).2]; exact h)
  have hU (z : K × K) (hz : z ∈ U) :
      z.1 ∈ s ∧ z.2 ∈ s ∧ f z.1 = f z.2 ∧ f (z.1+1) = f (z.2+1) ∧ z.1 ≠ z.2 := by
    simp only [U, E, F, mem_filter, mem_product, Prod.mk.injEq] at hz
    exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2.1,hz.1.2.2,hz.2⟩
  have hu : U.card ≤ (G ×ˢ G).card := by
    apply card_le_card_of_injOn (fun z => (z.2 / z.1,(z.2+1)/(z.1+1)))
    · intro z hz
      obtain ⟨hx,hy,ha,hb,_⟩ := hU z hz
      exact mem_product.mpr ⟨hg _ _ (hs _ hx).1 (hs _ hy).1 ha,
        hg _ _ (hs _ hx).2 (hs _ hy).2 hb⟩
    · intro z hz w hw he
      obtain ⟨hx,_,_,_,hn⟩ := hU z hz
      have ha := (hU w hw).1
      obtain ⟨h1,h2⟩ := ratio_unique _ _ _ _ hn (hs _ hx).1 (hs _ hx).2
        (hs _ ha).1 (hs _ ha).2 (congrArg Prod.fst he) (congrArg Prod.snd he)
      exact Prod.ext h1 h2
  rw [card_product] at hu
  exact (card_filter_add_card_filter_not (s:=E) (fun z => z.1 = z.2)).symm.le.trans
    (Nat.add_le_add hd hu)

lemma misses_both {p : ℕ} [Fact p.Prime] (h : 2 < p)
    (hne : orderOf (2:ZMod p) ≠ p-1) :
    ∃ x : ZMod p, (∀ k : ℕ, x ≠ 2^k) ∧ (∀ k : ℕ, x+1 ≠ 2^k) := by
  let t := orderOf (2:ZMod p)
  have hd : t ∣ p-1 := orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (small_nonzero h))
  have ht : 0 < t := Nat.pos_of_dvd_of_pos hd (by omega)
  have ht' : t + t ≤ p-1 := by
    obtain ⟨z,hz⟩ := hd
    have h1 : z ≠ 1 := by
      intro e
      apply hne
      change t = p-1
      rw [hz,e,mul_one]
    have h0 : z ≠ 0 := by
      rintro rfl
      simp at hz
      omega
    rw [hz, ← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  let S := (range t).image (fun k => (2:ZMod p)^k)
  let T := S.image (fun z => z-1)
  have hS : S.card ≤ t := card_image_le.trans (card_range _).le
  have hT : T.card ≤ t := card_image_le.trans hS
  have hh : (S ∪ T).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    exact lt_of_le_of_lt (card_union_le S T) (by omega)
  obtain ⟨x,hx⟩ : ∃ x : ZMod p, x ∉ S ∪ T := by
    by_contra! he
    exact hh.not_ge (card_le_card fun a _ => he a)
  have hm (k : ℕ) : (2:ZMod p)^k ∈ S :=
    mem_image.mpr ⟨k%t, mem_range.mpr (Nat.mod_lt _ ht),pow_mod_orderOf _ _⟩
  exact ⟨x,fun k he => hx (mem_union_left _ (he.symm ▸ hm k)),
    fun k he => hx (mem_union_right _ (mem_image.mpr ⟨x+1,he.symm ▸ hm k,
      add_sub_cancel_right _ _⟩))⟩

lemma exponent_classes {p d q : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hd : 0 < d) (hq : d*q = p-1) (hord : orderOf (2:ZMod p) = p-1) :
    ∃ f : ZMod p → Fin d,
      (∀ k : ℕ, (f (2^k)).val = k % d) ∧
      (∀ i, ((univ.erase (0 : ZMod p)).filter (fun x => f x = i)).card ≤ q) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → f x = f y →
        y/x ∈ ((univ.erase (0 : ZMod p)).filter (fun z => f z = ⟨0,hd⟩))) := by
  have h2 := small_nonzero hp
  have hs : Set.SurjOn (fun k : ℕ => (2:ZMod p)^k)
      ↑(range (p-1)) ↑(univ.erase (0 : ZMod p)) := by
    apply Finset.surjOn_of_injOn_of_card_le
    · intro k _
      exact mem_erase.mpr ⟨pow_ne_zero _ h2,mem_univ _⟩
    · intro a ha b hb he
      exact pow_injOn_Iio_orderOf (x:=(2:ZMod p))
        (show a < orderOf (2:ZMod p) by rw [hord]; exact mem_range.mp ha)
        (show b < orderOf (2:ZMod p) by rw [hord]; exact mem_range.mp hb) he
    · simp [ZMod.card]
  have he (x : ZMod p) (hx : x ≠ 0) : ∃ k : ℕ, k < p-1 ∧ (2:ZMod p)^k = x := by
    obtain ⟨k,hk,hx'⟩ := hs (mem_erase.mpr ⟨hx,mem_univ _⟩)
    exact ⟨k,mem_range.mp hk,hx'⟩
  choose! l hl using he
  let f : ZMod p → Fin d := fun x => ⟨l x % d, Nat.mod_lt _ hd⟩
  have hpow (k : ℕ) : (f (2^k)).val = k % d := by
    have hfin : IsOfFinOrder (2:ZMod p) := orderOf_pos_iff.mp (by rw [hord]; omega)
    have hmod := hfin.pow_inj_mod.mp (hl _ (pow_ne_zero k h2)).2
    rw [hord] at hmod
    exact Nat.ModEq.of_dvd (show d ∣ p-1 from ⟨q,hq.symm⟩) hmod
  refine ⟨f,hpow,?_,?_⟩
  · intro i
    let g := fun k : ℕ => (2:ZMod p)^(i.val+d*k)
    refine le_trans (card_le_card (t:=(range q).image g) ?_)
      (card_image_le.trans (card_range _).le)
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have hv : l x % d = i.val := congrArg Fin.val hi
    obtain ⟨hlt,hx'⟩ := hl x (mem_erase.mp hx).1
    refine mem_image.mpr ⟨l x / d,mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_),?_⟩
    · rwa [mul_comm,hq]
    · unfold g
      rw [← hv, Nat.mod_add_div,hx']
  · intro x y hx hy hxy
    have hz := div_ne_zero hy hx
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hz,mem_univ _⟩,Fin.ext ?_⟩
    have hm := hpow (l (y/x)+l x)
    rw [pow_add,(hl _ hz).2,(hl _ hx).2,div_mul_cancel₀ _ hx,← hxy] at hm
    have hh : l (y/x)+l x ≡ 0 + l x [MOD d] := by
      rw [zero_add]
      exact hm.symm
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (l x)) hh

lemma min_load (d : ℕ) (hd : 0 < d) (L : Fin d → ℝ) (V : ℝ) (hv : 0 ≤ V)
    (hl : ∑ i, L i ≤ V) {a : ℝ} (ha : 1 ≤ a) :
    ∃ i, L i ≤ a * V / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : ∑ i, L i ≤ ∑ _ : Fin d, a * V / d := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    exact hl.trans (le_mul_of_one_le_left hv ha)
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le
    (show (univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,mem_univ _⟩) h
  exact ⟨i,hi⟩

lemma weighted_array {p d q : ℕ} [Fact p.Prime] (f : ZMod p → Fin d)
    (hf : ∀ i, ((univ.erase (0 : ZMod p)).filter (fun x => f x = i)).card ≤ q)
    (L : Fin d → ℝ) (hl : ∀ i, 0 ≤ L i) (V : ℝ) (hV : ∑ i, L i ≤ V) :
    (∑ x : ZMod p, if x = 0 then 0 else L (f x)) ≤ q * V := by
  have h : (∑ x : ZMod p, if x = 0 then 0 else L (f x)) =
      ∑ x ∈ univ.erase (0:ZMod p), L (f x) := by
    rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),if_pos rfl,add_zero]
    refine sum_congr rfl fun x hx => ?_
    exact if_neg (mem_erase.mp hx).1
  rw [h, ← sum_fiberwise_of_maps_to (g:=f) (t:=univ) (fun _ _ => mem_univ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg q))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : ∑ x ∈ (univ.erase (0:ZMod p)).filter (fun x => f x = i), L (f x) =
      ∑ _x ∈ (univ.erase (0:ZMod p)).filter (fun x => f x = i), L i :=
    sum_congr rfl fun x hx => congrArg L (mem_filter.mp hx).2
  rw [he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf i) (hl i)

lemma average_choice {p d q : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hq : d*q = p-1)
    (f : ZMod p → Fin d)
    (hf : ∀ i, ((univ.erase (0 : ZMod p)).filter (fun x => f x = i)).card ≤ q)
    (L R : Fin d → ℝ) (V : ℝ) (hv : 0 ≤ V) (hl : ∀ i, 0 ≤ L i) (hr : ∀ i, 0 ≤ R i)
    (hL : ∑ i, L i ≤ V) (hR : ∑ i, R i ≤ V) :
    ∃ x : ZMod p, (if x = 0 then 0 else L (f x)) +
      (if x+1 = 0 then 0 else R (f (x+1))) ≤ 2 * V / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq' : (d:ℝ)*q ≤ p := by exact_mod_cast (hq.le.trans (Nat.sub_le _ _))
  have h : (∑ x : ZMod p, ((if x = 0 then 0 else L (f x)) +
      (if x+1 = 0 then 0 else R (f (x+1))))) ≤ ∑ _x : ZMod p, (2:ℝ)*V/d := by
    have hsum : (∑ x : ZMod p, if x+1 = 0 then 0 else R (f (x+1))) =
        ∑ x : ZMod p, if x = 0 then 0 else R (f x) :=
      Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun x => if x = 0 then 0 else R (f x))
    rw [sum_add_distrib, hsum, sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    refine le_trans (add_le_add (weighted_array f hf L hl V hL)
      (weighted_array f hf R hr V hR)) ?_
    rw [← mul_div_assoc, le_div_iff₀ hd']
    nlinarith [mul_le_mul_of_nonneg_right hq' hv]
  obtain ⟨x,_,hx⟩ := Finset.exists_le_of_sum_le univ_nonempty h
  exact ⟨x,hx⟩

lemma fill_cell {p d q : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hd : 0 < d) (hq : d*q = p-1) (h : d^4+4*d^2 < p)
    (f : ZMod p → Fin d) (G : Finset (ZMod p)) (hG : G.card ≤ q)
    (hg : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → f x = f y → y/x ∈ G)
    (i j : Fin d) : ∃ x, f x = i ∧ f (x+1) = j := by
  let s := (univ.erase (0:ZMod p)).erase (-1)
  have hs : s.card = p-2 := by
    have hmem : (-1:ZMod p) ∈ univ.erase (0:ZMod p) :=
      mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero,mem_univ _⟩
    unfold s
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ _),
        card_univ,ZMod.card]
    omega
  have hz : ∀ x ∈ s, x ≠ 0 ∧ x+1 ≠ 0 := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hx
    exact ⟨(mem_erase.mp h2).1, fun he => h1 (eq_neg_of_add_eq_zero_left he)⟩
  by_contra! hn
  have hmiss : ∀ x ∈ s, (f x,f (x+1)) ≠ (i,j) := by
    intro x _ he
    exact hn x (congrArg Prod.fst he) (congrArg Prod.snd he)
  have he := empty_cell s (fun x => (f x, f (x+1))) (i,j) hmiss
  have hb := collision_bound s f G hz hg
  rw [Fintype.card_prod, Fintype.card_fin, hs] at he
  apply (large_enough p d q hp hd hq h).not_ge
  exact he.trans (Nat.mul_le_mul_left _ (hb.trans (Nat.add_le_add hs.le (Nat.mul_le_mul hG hG))))

/-- One finite field, two prescribed arrays. Choose consecutive residues
whose hitting exponents lie in lightly loaded classes. For small p use
averaging, and for large p use the second moment of the cyclotomic numbers. -/
lemma local_selection :
  ∀ (p d : ℕ), Nat.Prime p → 2 < p → 0 < d → d ∣ p - 1 →
    ∀ (L R : Fin d → ℝ) (V : ℝ), (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ R i) →
    (∑ i, L i) ≤ V → (∑ i, R i) ≤ V →
    ∃ (x : ZMod p) (i j : Fin d),
      (∀ k : ℕ, x = 2^k → k % d = i.val) ∧
      (∀ k : ℕ, x + 1 = 2^k → k % d = j.val) ∧
      L i ≤ (if d^4 + 4*d^2 < p then 1 else 2) * V / d ∧
      R j ≤ (if d^4 + 4*d^2 < p then 1 else 2) * V / d := by
  intro p d hpp hp hd hdv L R V hl hr hL hR
  let : Fact p.Prime := ⟨hpp⟩
  have hv : 0 ≤ V := (sum_nonneg fun i _ => hl i).trans hL
  have hβ : (1:ℝ) ≤ (if d^4 + 4*d^2 < p then 1 else 2) := by split <;> norm_num
  obtain ⟨i,hi⟩ := min_load d hd L V hv hL hβ
  obtain ⟨j,hj⟩ := min_load d hd R V hv hR hβ
  by_cases ho : orderOf (2:ZMod p) = p-1
  case neg =>
    obtain ⟨x,hx,hy⟩ := misses_both hp ho
    exact ⟨x,i,j,fun k he => False.elim (hx k he),fun k he => False.elim (hy k he),hi,hj⟩
  obtain ⟨q,hq⟩ := hdv
  obtain ⟨f,hpow,hf,hg⟩ := exponent_classes hp hd hq.symm ho
  by_cases ht : d^4 + 4*d^2 < p
  · obtain ⟨x,hx,hy⟩ := fill_cell hp hd hq.symm ht f _ (hf ⟨0,hd⟩) hg i j
    refine ⟨x,i,j,?_,?_,hi,hj⟩
    · intro k he
      rw [← hx, he, hpow]
    · intro k he
      rw [← hy, he, hpow]
  · obtain ⟨x,hx⟩ := average_choice hd hq.symm f hf L R V hv hl hr hL hR
    rw [if_neg ht] at hi hj
    let u := if x = 0 then i else f x
    let v := if x+1 = 0 then j else f (x+1)
    refine ⟨x,u,v,?_,?_,?_,?_⟩
    · intro k he
      have hx' : x ≠ 0 := he.symm ▸ pow_ne_zero k (small_nonzero hp)
      unfold u
      rw [if_neg hx', he, hpow]
    · intro k he
      have hx' : x+1 ≠ 0 := by rw [he]; exact pow_ne_zero k (small_nonzero hp)
      unfold v
      rw [if_neg hx', he, hpow]
    · unfold u
      rw [if_neg ht]
      split
      · exact hi
      · rename_i hn
        rw [if_neg hn] at hx
        refine le_trans ?_ hx
        exact le_add_of_nonneg_right (by split; exact le_rfl; exact hr _)
    · unfold v
      rw [if_neg ht]
      split
      · exact hj
      · rename_i hn
        rw [if_neg hn] at hx
        refine le_trans ?_ hx
        exact le_add_of_nonneg_left (by split; exact le_rfl; exact hl _)

lemma exp_three_halves : (3:ℝ)/2 ≤ exp 0.406 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.406) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_five_fourths : (5:ℝ)/4 ≤ exp 0.224 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.224) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_seven_fourths : (7:ℝ)/4 ≤ exp 0.560 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.560) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma odd_factor (p j : ℕ) (hp : p.Prime) :
    (sigma 1 (p ^ j) : ℝ) ≤ (p:ℝ)^j *
      exp (if p = 3 then 0.406 else if p = 5 then 0.224 else 1 / ((p:ℝ)-1)) := by
  have ht : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  simp only [Nat.cast_pow]
  calc
    _ ≤ (p:ℝ)^j * ((p:ℝ) / (p - 1 : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
      linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      · subst p
        have hh := exp_three_halves
        norm_num at hh ⊢
        exact hh
      split
      · subst p
        have hh := exp_five_fourths
        norm_num at hh ⊢
        exact hh
      · refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (1 / ((p:ℝ)-1)))
        have hne : (p:ℝ)-1 ≠ 0 := by linarith
        field_simp
        ring

lemma two_factor (j e : ℕ) (h : j ≤ e) (he : e ≤ 2) :
    (sigma 1 (2 ^ j) : ℝ) ≤ (2:ℝ)^j *
      exp (if e = 0 then 0 else if e = 1 then 0.406 else 0.560) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  interval_cases e <;> interval_cases j <;>
    norm_num [Finset.sum_range_succ] <;> linarith [exp_three_halves, exp_seven_fourths]

lemma deficient_of_charge (x e : ℕ) (hx : 0 < x) (he : e ≤ 2)
    (hv : ¬ 2 ^ (e + 1) ∣ x)
    (hcost : (∑ p ∈ x.primeFactors, if p = 2 then
            (if e = 0 then 0 else if e = 1 then 0.406 else (0.560:ℝ))
          else if p = 3 then 0.406 else if p = 5 then 0.224 else 1 / ((p:ℝ)-1))
          < Real.log 2) :
    IsDeficient x := by
  let w := fun p : ℕ => if p = 2 then
            (if e = 0 then 0 else if e = 1 then 0.406 else (0.560:ℝ))
          else if p = 3 then 0.406 else if p = 5 then 0.224 else 1 / ((p:ℝ)-1)
  have hprod : (∏ p ∈ x.primeFactors, p ^ x.factorization p) = x := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hx.ne'
  have hsig : sigma 1 x =
      ∏ p ∈ x.primeFactors, sigma 1 (p ^ x.factorization p) := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hx.ne'
  have hmul : (sigma 1 x : ℝ) ≤ (x:ℝ) * exp (∑ p ∈ x.primeFactors, w p) := by
    rw [hsig, Nat.cast_prod, Real.exp_sum, ← show (∏ p ∈ x.primeFactors,
      (p:ℝ)^x.factorization p) = (x:ℝ) by exact_mod_cast hprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro p hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    by_cases h2 : p = 2
    · subst p
      simp only [Nat.cast_ofNat, w, if_true]
      rw [Nat.prime_two.pow_dvd_iff_le_factorization hx.ne'] at hv
      exact two_factor _ e (by omega) he
    · simp only [w, if_neg h2]
      exact odd_factor _ _ hprime
  have he' : exp (∑ p ∈ x.primeFactors, w p) < 2 :=
    by simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_lt_exp.mpr hcost
  have hres := hmul.trans_lt (mul_lt_mul_of_pos_left he' (Nat.cast_pos.mpr hx))
  rw [mul_comm] at hres
  unfold IsDeficient
  exact_mod_cast hres

lemma rough_tail (x Y : ℕ) (hx : 0 < x) (hY : 16^1000 ≤ Y) (hsize : x ≤ 16^Y) :
    ∑ p ∈ x.primeFactors with Y < p, (1:ℝ) / ((p:ℝ)-1) ≤ 0.001 := by
  let s := x.primeFactors.filter (Y < ·)
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hsub : s ⊆ x.primeFactors := filter_subset _ _
  have hprod : (16:ℕ)^(1000*s.card) ≤ 16^Y := by
    calc
      _ = ∏ _p ∈ s, (16:ℕ)^1000 := by rw [pow_mul, Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun p hp =>
        hY.trans (Finset.mem_filter.mp hp).2.le)
      _ ≤ ∏ p ∈ x.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun _ _ => Nat.zero_le _) (fun _ hp _ => (Nat.mem_primeFactors.mp hp).1.pos)
      _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd _)
      _ ≤ _ := hsize
  have hcard := (Nat.pow_le_pow_iff_right (by decide : 1 < 16)).mp hprod
  have hc : (1000:ℝ) * s.card ≤ Y := by exact_mod_cast hcard
  calc
    _ ≤ ∑ _p ∈ s, (1:ℝ) / Y := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp : (Y:ℝ)+1 ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

lemma positive_weight {p : ℕ} (h : 1 < p) : (0:ℝ) ≤ 1 / ((p:ℝ)-1) := by
  have hm : (1:ℝ) < p := by exact_mod_cast h
  exact one_div_nonneg.mpr (by linarith)

lemma next_load {d a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (i : ℕ → Fin d) (j : Fin d) (B : ℝ)
    (hold : ∀ l, (∑ p ∈ s with i p = l, (1:ℝ) / ((p:ℝ)-1)) ≤ B)
    (hnew : 1 / ((a:ℝ)-1) + (∑ p ∈ s with i p = j, (1:ℝ) / ((p:ℝ)-1)) ≤ B) :
    ∀ l, (∑ p ∈ insert a s with (if p = a then j else i p) = l,
        (1:ℝ) / ((p:ℝ)-1)) ≤ B := by
  intro l
  have hf : s.filter (fun p => (if p = a then j else i p) = l) =
      s.filter (fun p => i p = l) := by
    ext p
    by_cases hp : p = a
    · simp [hp, ha]
    · simp [hp]
  rw [Finset.filter_insert, hf, if_pos rfl]
  by_cases hj : j = l
  · subst l
    rw [if_pos rfl, sum_insert (by simp [ha])]
    exact hnew
  · rw [if_neg hj]
    exact hold l

set_option maxHeartbeats 800000 in
lemma fill_group (d : ℕ) (hd : 0 < d) (B : ℝ) (hB : 0 ≤ B)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ d ∣ p-1 ∧
        (1:ℝ) / ((p:ℝ)-1) + (if d^4 + 4*d^2 < p then 1 else 2) *
          (∑ q ∈ s with q < p, 1 / ((q:ℝ)-1)) / d ≤ B) :
    ∃ (x : (p : ℕ) → ZMod p) (i j : ℕ → Fin d),
      (∀ p ∈ s, ∀ k : ℕ, x p = 2^k → k % d = (i p).val) ∧
      (∀ p ∈ s, ∀ k : ℕ, x p + 1 = 2^k → k % d = (j p).val) ∧
      (∀ l, (∑ p ∈ s with i p = l, (1:ℝ) / ((p:ℝ)-1)) ≤ B) ∧
      (∀ l, (∑ p ∈ s with j p = l, (1:ℝ) / ((p:ℝ)-1)) ≤ B) := by
  induction s using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => 0, fun _ => ⟨0,hd⟩, fun _ => ⟨0,hd⟩, by simp [hB]⟩
  | insert a s hmax ih =>
    have ha : a ∉ s := fun ha => (lt_irrefl a) (hmax _ ha)
    obtain ⟨hp, hpa, hv, hb⟩ := hs a (mem_insert_self _ _)
    rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hmax] at hb
    have hs' : ∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ d ∣ p-1 ∧
        (1:ℝ) / ((p:ℝ)-1) + (if d^4 + 4*d^2 < p then 1 else 2) *
          (∑ q ∈ s with q < p, 1 / ((q:ℝ)-1)) / d ≤ B := by
      intro p h
      have hp' := hs p (mem_insert_of_mem h)
      rw [filter_insert, if_neg (not_lt_of_ge (hmax _ h).le)] at hp'
      exact hp'
    obtain ⟨x, i, j, hi, hj, hi', hj'⟩ := ih hs'
    let V := ∑ q ∈ s, (1:ℝ) / ((q:ℝ)-1)
    let L := fun l => ∑ p ∈ s with i p = l, (1:ℝ) / ((p:ℝ)-1)
    let R := fun l => ∑ p ∈ s with j p = l, (1:ℝ) / ((p:ℝ)-1)
    have hpos (q : ℕ) (hq : q ∈ s) : (0:ℝ) ≤ 1 / ((q:ℝ)-1) :=
      positive_weight (hs' q hq).1.one_lt
    obtain ⟨y, u, v, hu, hv', hu', hv''⟩ := local_selection a d hp hpa hd hv L R V
      (fun _ => sum_nonneg fun q hq => hpos q (mem_filter.mp hq).1)
      (fun _ => sum_nonneg fun q hq => hpos q (mem_filter.mp hq).1)
      (sum_fiberwise_of_maps_to (g:=i) (s:=s) (t:=univ)
        (fun _ _ => mem_univ _) (fun p => (1:ℝ) / ((p:ℝ)-1))).le
      (sum_fiberwise_of_maps_to (g:=j) (s:=s) (t:=univ)
        (fun _ _ => mem_univ _) (fun p => (1:ℝ) / ((p:ℝ)-1))).le
    refine ⟨Function.update x a y, (fun p => if p = a then u else i p),
      (fun p => if p = a then v else j p), ?_, ?_,
      next_load ha i u B hi' ((add_le_add_right hu' _).trans hb),
      next_load ha j v B hj' ((add_le_add_right hv'' _).trans hb)⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | h
      · simpa only [Function.update_self, if_true] using hu
      · simpa only [Function.update_of_ne (hmax _ h).ne, if_neg (hmax _ h).ne] using hi p h
    · intro p hp
      rcases mem_insert.mp hp with rfl | h
      · simpa only [Function.update_self, if_true] using hv'
      · simpa only [Function.update_of_ne (hmax _ h).ne, if_neg (hmax _ h).ne] using hj p h

lemma combine_residues {s t : Finset ℕ} (w : ℕ → ℝ) (C D : ℕ → ℕ → ℝ)
    (ht : t ⊆ s)
    (h1 : ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ t with x p + (c:ZMod p) = 2^k, w p) ≤ C c k)
    (h2 : ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s \ t with x p + (c:ZMod p) = 2^k, w p) ≤ D c k) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, w p) ≤ C c k + D c k := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  refine ⟨fun p => if p ∈ t then x p else y p, ?_⟩
  intro c hc k
  rw [sum_filter, ← sum_sdiff ht, add_comm (C c k)]
  apply add_le_add
  · rw [← sum_filter]
    refine le_trans (le_of_eq ?_) (hy c hc k)
    apply congrArg (fun z : Finset ℕ => ∑ p ∈ z, w p)
    ext p
    by_cases hp : p ∈ t <;> simp [hp]
  · rw [← sum_filter]
    refine le_trans (le_of_eq ?_) (hx c hc k)
    apply congrArg (fun z : Finset ℕ => ∑ p ∈ z, w p)
    ext p
    by_cases hp : p ∈ t <;> simp [hp]

lemma constant_cost {s : Finset ℕ} {w : ℕ → ℝ} (P : ℕ → ℕ → Prop)
    [∀ c k, Decidable (P c k)] {C : ℝ}
    (hw : ∀ p ∈ s, 0 ≤ w p) (hc : (∑ p ∈ s, w p) ≤ C)
    (x : (p : ℕ) → ZMod p)
    (hx : ∀ p ∈ s, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ, x p + (c:ZMod p) = 2^k → P c k) :
    ∃ y : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with y p + (c:ZMod p) = 2^k, w p) ≤ if P c k then C else 0 := by
  refine ⟨x, fun c h k => ?_⟩
  split
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p hp _ => hw p hp)).trans hc
  · rename_i hn
    have : s.filter (fun p => x p + (c:ZMod p) = 2^k) = ∅ := by
      ext p
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hp,he⟩
      exact hn (hx p hp c h k he)
    rw [this, sum_empty]

lemma group_bound (d : ℕ) (hd : 0 < d) (B : ℝ) (hB : 0 ≤ B)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ d ∣ p-1 ∧
        (1:ℝ) / ((p:ℝ)-1) + (if d^4 + 4*d^2 < p then 1 else 2) *
          (∑ q ∈ s with q < p, 1 / ((q:ℝ)-1)) / d ≤ B) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ) / ((p:ℝ)-1)) ≤ B := by
  obtain ⟨x, i, j, hi, hj, hi', hj'⟩ := fill_group d hd B hB s hs
  refine ⟨x, fun c hc k => ?_⟩
  let l : Fin d := ⟨k % d, Nat.mod_lt _ hd⟩
  have hw (p : ℕ) (hp : p ∈ s) := positive_weight (hs p hp).1.one_lt
  interval_cases c
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun p hp _ => hw p (mem_filter.mp hp).1)) (hi' l)
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, Fin.ext (hi p h k (by simpa using he)).symm⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun p hp _ => hw p (mem_filter.mp hp).1)) (hj' l)
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, Fin.ext (hj p h k (by simpa using he)).symm⟩

set_option maxHeartbeats 800000 in
lemma remaining_cost (hpack : H2) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 < p ∧ p ∉ ({11,19,59,83,211} : Finset ℕ) ∧
      ¬ (p % 8 = 3 ∧ (Nat.Prime ((p-1)/2) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) ∧
      ¬ (p % 8 = 5 ∧ (Nat.Prime ((p-1)/4) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ)))) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ) / ((p:ℝ)-1)) ≤ 0.095 := by
  classical
  let t := s.filter (fun p => ∀ x : ZMod p, ∃ k : ℕ, x = 2^k ∨ x+1 = 2^k)
  have ht : t ⊆ s := filter_subset _ _
  have ht' : ∀ p ∈ s \ t, ∃ x : ZMod p, ∀ k : ℕ, x ≠ 2^k ∧ x+1 ≠ 2^k := by
    intro p hp
    obtain ⟨hp, hnt⟩ := mem_sdiff.mp hp
    simp only [t, mem_filter, hp, true_and] at hnt
    push Not at hnt
    exact hnt
  choose! y hy using ht'
  obtain ⟨I, f, d, B, hb, hd, hf⟩ := hpack t (by
    intro p hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs p (ht hp)
    exact ⟨h1,h2,h3,h4,h5,(mem_filter.mp hp).2⟩)
  have hex (i : ℕ) (hi : i ∈ I) :
      ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ t.filter (fun p => f p = i) with x p + (c:ZMod p) = 2^k,
          (1:ℝ) / ((p:ℝ)-1)) ≤ B i := by
    refine group_bound (d i) (hd i hi).1 _ (hd i hi).2 _ ?_
    intro p hp
    obtain ⟨hpt, rfl⟩ := mem_filter.mp hp
    obtain ⟨hp', h5, _⟩ := hs p (ht hpt)
    rw [filter_filter]
    exact ⟨hp', by omega, (hf p hpt).2⟩
  choose! x hx using hex
  refine ⟨fun p => if p ∈ t then x (f p) p else y p, ?_⟩
  intro c hc k
  have he : s.filter (fun p =>
      (if p ∈ t then x (f p) p else y p) + (c:ZMod p) = 2^k) =
      t.filter (fun p => x (f p) p + (c:ZMod p) = 2^k) := by
    ext p
    by_cases hp : p ∈ t
    · simp [hp, ht hp]
    by_cases hp' : p ∈ s
    · obtain ⟨hy₁,hy₂⟩ := hy p (mem_sdiff.mpr ⟨hp',hp⟩) k
      interval_cases c <;> simp [hp,hy₁,hy₂]
    · simp [hp,hp']
  rw [he, ← sum_fiberwise_of_maps_to (t:=I) (g:=f)
    (fun p hp => (hf p (mem_filter.mp hp).1).1)]
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro i hi
  refine le_trans (le_of_eq ?_) (hx i hi c hc k)
  apply congrArg (fun z : Finset ℕ => ∑ p ∈ z, (1:ℝ) / ((p:ℝ)-1))
  ext p
  by_cases h : f p = i <;> simp [h]

lemma allocate_pool (s : Finset ℕ) (A D : ℝ)
    (hD : 0 ≤ D)
    (hall : (∑ p ∈ s, (1:ℝ) / ((p:ℝ)-1)) ≤ A + D - 0.001)
    (hbase : (∑ p ∈ s with p ≤ 1000, (1:ℝ) / ((p:ℝ)-1)) ≤ A) :
    ∃ t ⊆ s, (∑ p ∈ t, (1:ℝ) / ((p:ℝ)-1)) ≤ A ∧
      (∑ p ∈ s \ t, (1:ℝ) / ((p:ℝ)-1)) ≤ D ∧
      ∀ p ∈ s \ t, 1000 < p := by
  let u := s.filter (· ≤ 1000)
  let w := fun p : ℕ => (1:ℝ) / ((p:ℝ)-1)
  let F := s.powerset.filter (fun t => u ⊆ t ∧ (∑ p ∈ t, w p) ≤ A)
  have hu : u ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (filter_subset _ _), Finset.Subset.refl _, hbase⟩
  obtain ⟨t,ht,hmax⟩ := F.exists_max_image Finset.card ⟨u,hu⟩
  obtain ⟨hts,hut,hw⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hts
  have hbig : ∀ p ∈ s \ t, 1000 < p := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h => hn (hut (mem_filter.mpr ⟨hp,h⟩))
  refine ⟨t,ht',hw,?_,hbig⟩
  rcases (s \ t).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h, sum_empty]
    exact hD
  have hp' : (1000:ℝ)+1 ≤ p := by exact_mod_cast hbig p hp
  have wp : w p ≤ 0.001 := by
    unfold w
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have hlarge : A < w p + ∑ q ∈ t, w q := by
    by_contra! hc
    have hi : insert p t ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hp ht'), hut.trans (subset_insert _ _),
        by rw [sum_insert hn]; exact hc⟩
    have := hmax _ hi
    rw [card_insert_of_notMem hn] at this
    omega
  change (∑ p ∈ s, w p) ≤ _ at hall
  change (∑ p ∈ s \ t, w p) ≤ _
  rw [← sum_sdiff ht'] at hall
  linarith

lemma minus_one_m {p c k : ℕ} (hp : p.Prime) (h : 5 < p) (hr : p % 8 = 3)
    (hc : c ≤ 1) (he : (-2:ZMod p) + c = 2^k) :
    (c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3:ZMod p) ≠ 0 := by
    have hnd : ¬ p ∣ 3 := fun hh => (by have := Nat.le_of_dvd (by decide) hh; omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp hnd
  interval_cases c
  · left
    simp only [Nat.cast_zero, add_zero] at he
    cases k with
    | zero =>
      rw [pow_zero] at he
      exfalso
      apply h3
      linear_combination -he
    | succ k =>
      have hh : (2:ZMod p)^k = -1 := by
        apply mul_right_cancel₀ (small_nonzero (by omega : 2 < p))
        rw [← pow_succ, ← he]
        ring
      have := parity_hit hp hr hh
      exact ⟨rfl, by omega, by omega⟩
  · right
    simp only [Nat.cast_one] at he
    have hh : (2:ZMod p)^k = -1 := by linear_combination -he
    refine ⟨rfl,?_,parity_hit hp hr hh⟩
    rintro rfl
    rw [pow_one] at hh
    apply h3
    linear_combination hh

lemma prescribed_four {p : ℕ} (hp : p.Prime)
    (h : 1000 < p) (hr : p % 8 = 5) :
    ∃ x : ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ, x + c = 2^k →
      (c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3) := by
  let L := fun i : Fin 4 => if i = 0 then (0:ℝ) else 1
  let R := fun i : Fin 4 => if i = 3 then (0:ℝ) else 1
  obtain ⟨x,i,j,hi,hj,hi',hj'⟩ := local_selection p 4 hp (by omega) (by decide)
    (by omega) L R 3
    (by intro l; unfold L; split <;> norm_num)
    (by intro l; unfold R; split <;> norm_num)
    (by norm_num [L, Fin.sum_univ_succ]) (by
      norm_num [R, Fin.sum_univ_succ, show (0:Fin 4) ≠ 3 by decide,
        show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 3 by decide,
        show (2:Fin 3).succ = 3 by decide])
  have hgt : 4 ^ 4 + 4 * 4 ^ 2 < p := by omega
  rw [if_pos hgt] at hi' hj'
  have hi0 : i = 0 := by
    by_contra hn
    norm_num [L, hn] at hi'
  have hj3 : j = 3 := by
    by_contra hn
    norm_num [R, hn] at hj'
  subst i
  subst j
  refine ⟨x, fun c hc k he => ?_⟩
  interval_cases c
  · left
    simp only [Nat.cast_zero, add_zero] at he
    refine ⟨rfl,?_,hi k he⟩
    rintro rfl
    rw [pow_zero] at he
    have hh := hj 1 (by rw [he, pow_one]; ring)
    norm_num at hh
  · right
    exact ⟨rfl, hj k (by simpa using he)⟩

lemma special_cost (s : Finset ℕ) (hs : s ⊆ ({11,19,59,83,211} : Finset ℕ)) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ)/((p:ℝ)-1)) ≤
      (if (c = 0 ∧ k % 2 = 1) then 0.190 else 0) := by
  have h (p : ℕ) (hp : p ∈ ({11,19,59,83,211} : Finset ℕ)) :
      p.Prime ∧ 5 < p ∧ p % 8 = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine constant_cost (fun c k => (c = 0 ∧ k % 2 = 1)) (fun p hp =>
    positive_weight (h p (hs hp)).1.one_lt) ?_ (fun _ => -1) ?_
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hs
      (fun p hp _ => positive_weight (h p hp).1.one_lt)) ?_
    norm_num
  · intro p hp c hc k he
    obtain ⟨hp',h5,hr⟩ := h p (hs hp)
    obtain ⟨h0,hk⟩ := zero_m hp' (by omega) hc he
    exact ⟨h0, parity_hit hp' hr hk⟩

lemma first_cost (hpool : H1) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 < p ∧ p % 8 = 3 ∧
      p ∉ ({11,19,59,83,211} : Finset ℕ) ∧
      (Nat.Prime ((p-1)/2) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ)/((p:ℝ)-1)) ≤
        (if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0) := by
  obtain ⟨ha,hb⟩ := hpool 2 s (.inl rfl) hs
  rw [if_pos rfl] at ha hb
  obtain ⟨t, ht, hw, hw', _⟩ := allocate_pool s 0.190 0.051 (by norm_num)
    (by linarith) hb
  refine combine_residues _ (fun c k => (if (c = 1 ∧ k % 2 = 0) then 0.190 else 0))
    (fun c k => (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0)) ht ?_ ?_
  · refine constant_cost (fun c k => (c = 1 ∧ k % 2 = 0)) (fun p hp =>
      positive_weight (hs p (ht hp)).1.one_lt) hw (fun _ => 0) ?_
    intro p hp c hc k he
    obtain ⟨hp', h5, hr, _⟩ := hs p (ht hp)
    let : Fact p.Prime := ⟨hp'⟩
    interval_cases c
    · exfalso
      exact pow_ne_zero k (small_nonzero (by omega : 2 < p)) (by simpa using he.symm)
    · exact ⟨rfl, even_hit hp' hr (by simpa using he.symm)⟩
  · refine constant_cost (fun c k => ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1))) (fun p hp =>
      positive_weight (hs p (mem_sdiff.mp hp).1).1.one_lt) hw' (fun _ => -2) ?_
    intro p hp c hc k he
    obtain ⟨hp',h5,hr,_⟩ := hs p (mem_sdiff.mp hp).1
    exact minus_one_m hp' h5 hr hc he

lemma second_cost (hpool : H1) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 < p ∧ p % 8 = 5 ∧
      p ∉ ({11,19,59,83,211} : Finset ℕ) ∧
      (Nat.Prime ((p-1)/4) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ))) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ)/((p:ℝ)-1)) ≤
        (if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0) := by
  obtain ⟨ha,hb⟩ := hpool 4 s (.inr rfl) hs
  rw [if_neg (by decide : ¬(4:ℕ) = 2)] at ha hb
  obtain ⟨t,ht,hw,hw',hbig⟩ := allocate_pool s 0.320 0.131 (by norm_num)
    (by linarith) hb
  refine combine_residues _ (fun c k => (if (c = 0 ∧ k % 4 = 2) then 0.320 else 0))
    (fun c k => (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) ht ?_ ?_
  · refine constant_cost (fun c k => (c = 0 ∧ k % 4 = 2)) (fun p hp =>
      positive_weight (hs p (ht hp)).1.one_lt) hw (fun _ => -1) ?_
    intro p hp c hc k he
    obtain ⟨hp',h5,hr,_⟩ := hs p (ht hp)
    obtain ⟨h0,hk⟩ := zero_m hp' (by omega) hc he
    exact ⟨h0, four_hit hp' hr hk⟩
  · have hex (p : ℕ) (hp : p ∈ s \ t) := prescribed_four
      (hs p (mem_sdiff.mp hp).1).1 (hbig p hp) (hs p (mem_sdiff.mp hp).1).2.2.1
    choose! x hx using hex
    exact constant_cost (fun c k => ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)))
      (fun p hp => positive_weight (hs p (mem_sdiff.mp hp).1).1.one_lt) hw' x hx

set_option maxHeartbeats 900000 in
lemma assemble (hpool : H1) (hpack : H2) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 < p) :
    ∃ x : (p : ℕ) → ZMod p, ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ)/((p:ℝ)-1)) ≤
      (if (c = 0 ∧ k % 2 = 1) then 0.190 else 0) +
      (((if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0)) +
      (((if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) + 0.095)) := by
  let u := s ∩ ({11,19,59,83,211} : Finset ℕ)
  let a := (s \ u).filter (fun p =>
      p % 8 = 3 ∧ (Nat.Prime ((p-1)/2) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ)))
  let b := ((s \ u) \ a).filter (fun p =>
      p % 8 = 5 ∧ (Nat.Prime ((p-1)/4) ∨ p ∈ ({19,37,61,101,163,181,197,211,419,421,541,613,661,677,701,883} : Finset ℕ)))
  have hu (p : ℕ) (hp : p ∈ s \ u) :
      Nat.Prime p ∧ 5 < p ∧ p ∉ ({11,19,59,83,211} : Finset ℕ) := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    exact ⟨(hs p h).1, (hs p h).2, fun ht => hn (mem_inter.mpr ⟨h,ht⟩)⟩
  have ha : a ⊆ s \ u := filter_subset _ _
  have hb : b ⊆ (s \ u) \ a := filter_subset _ _
  refine combine_residues _ (fun c k => (if (c = 0 ∧ k % 2 = 1) then 0.190 else 0))
    (fun c k => ((if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0)) + (((if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) + 0.095))
    (show u ⊆ s from inter_subset_left) (special_cost _ inter_subset_right) ?_
  refine combine_residues _ (fun c k => (if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0))
    (fun c k => ((if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) + 0.095) ha (first_cost hpool _ ?_) ?_
  · intro p hp
    obtain ⟨hp', h5, hn⟩ := hu p (ha hp)
    obtain ⟨_, h3, hq⟩ := mem_filter.mp hp
    exact ⟨hp',h5,h3,hn,hq⟩
  refine combine_residues _ (fun c k => (if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0))
    (fun _ _ => 0.095) hb (second_cost hpool _ ?_) (remaining_cost hpack _ ?_)
  · intro p hp
    obtain ⟨hp', h5, hn⟩ := hu p (mem_sdiff.mp (hb hp)).1
    obtain ⟨_, hr, hq⟩ := mem_filter.mp hp
    exact ⟨hp',h5,hr,hn,hq⟩
  · intro p hp
    obtain ⟨ht,hnb⟩ := mem_sdiff.mp hp
    obtain ⟨hf,hna⟩ := mem_sdiff.mp ht
    obtain ⟨hp', h5, hn⟩ := hu p hf
    exact ⟨hp',h5,hn,fun h => hna (mem_filter.mpr ⟨hf,h⟩),
      fun h => hnb (mem_filter.mpr ⟨ht,h⟩)⟩

set_option maxHeartbeats 500000 in
lemma choose_integer (Y : ℕ) (hY : 5 ≤ Y) (x : (p : ℕ) → ZMod p) :
    ∃ n : ℕ, Y ≤ n ∧ n ≤ 16^Y ∧ n % 8 = 5 ∧
      (∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ Y →
       (n : ZMod p) = if p = 3 ∨ p = 5 then -1 else x p) := by
  let s := (range (Y+1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  let t := insert 8 s
  have hs (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
  have h8 : 8 ∉ s := fun h => (by decide : ¬Nat.Prime 8) (hs _ h).1
  have hco (p : ℕ) (hp : p ∈ s) : Nat.Coprime p 8 := by
    have h2 : Nat.Coprime p 2 :=
      (Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr (hs p hp).2.ne'
    exact h2.pow_right 3
  have hne : ∀ p ∈ t, id p ≠ (0:ℕ) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · decide
    · exact (hs p h).1.ne_zero
  have hpair : (↑t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hn
    rcases mem_insert.mp hp with rfl | h
    · rcases mem_insert.mp hq with rfl | h'
      · exact False.elim (hn rfl)
      · exact (hco _ h').symm
    · rcases mem_insert.mp hq with rfl | h'
      · exact hco _ h
      · exact (Nat.coprime_primes (hs p h).1 (hs q h').1).mpr hn
  let a := fun p : ℕ => if p = 8 then 5 else
    (if p = 3 ∨ p = 5 then (-1:ZMod p) else x p).val
  let r := Nat.chineseRemainderOfFinset a id t hne hpair
  let P := ∏ p ∈ t, p
  have hr : r.val < P := Nat.chineseRemainderOfFinset_lt_prod a id hne hpair
  have hP : P ≤ 8 * 4^Y := by
    unfold P t
    rw [prod_insert h8]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (primorial_le_four_pow Y)
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(hs p hp).1⟩)
      (fun _ _ => Nat.zero_le _) (fun _ hp _ => (mem_filter.mp hp).2.pos)
  let n := r.val + Y * P
  have hmod (p : ℕ) (hp : p ∈ t) : n ≡ a p [MOD p] := by
    have hd : p ∣ P := dvd_prod_of_mem (fun i => i) hp
    apply Nat.ModEq.trans _ (show r.val ≡ a p [MOD p] from r.property _ hp)
    change (r.val + Y * P) % p = r.val % p
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _), add_zero, Nat.mod_mod]
  refine ⟨n,?_,?_,?_,?_⟩
  · exact (Nat.le_mul_of_pos_right Y (by omega : 0 < P)).trans (Nat.le_add_left _ _)
  · have hpow : 8 ≤ 2^Y :=
      le_trans (by decide : 8 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hY)
    calc
      n ≤ (Y+1)*P := by unfold n; rw [Nat.succ_mul]; omega
      _ ≤ 2^Y * (2^Y * 4^Y) := Nat.mul_le_mul (Nat.lt_two_pow_self)
        (hP.trans (Nat.mul_le_mul_right _ hpow))
      _ = 16^Y := by rw [← mul_pow, ← mul_pow]; norm_num
  · have hm := hmod 8 (mem_insert_self _ _)
    simpa [Nat.ModEq, a] using hm
  · intro p hp h2 hle
    let : NeZero p := ⟨hp.ne_zero⟩
    have hps : p ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h2⟩
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod p (mem_insert_of_mem hps))
    have hn8 : p ≠ 8 := by rintro rfl; contradiction
    simpa only [a, if_neg hn8, ZMod.natCast_zmod_val] using hm

lemma two_adic (n : ℕ) (hn : n % 8 = 5) (c k : ℕ) (hc : c ≤ 1)
    (hk : 2^k < n+c) :
    ¬ 2^((if c = 0 then (if k = 0 then 2 else 0) else
      (if k = 1 then 2 else 1)) + 1) ∣ n+c-2^k := by
  rcases k with _ | _ | k
  · interval_cases c <;> norm_num <;> omega
  · interval_cases c <;> norm_num <;> omega
  · have hd : 4 ∣ 2^(k+2) := by rw [pow_add]; exact dvd_mul_left _ _
    interval_cases c <;> norm_num <;> omega

lemma budget (c k : ℕ) (hc : c ≤ 1) :
    let e : ℕ := if c = 0 then (if k = 0 then 2 else 0) else
      (if k = 1 then 2 else 1)
    (if e = 0 then 0 else if e = 1 then 0.406 else (0.560:ℝ)) +
    (if c = 0 ∧ k % 2 = 1 then 0.406 else 0) +
    (if c = 0 ∧ k % 4 = 2 then 0.224 else 0) +
    ((if (c = 0 ∧ k % 2 = 1) then 0.190 else 0) +
      (((if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0)) +
      (((if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) + 0.095))) + 0.001 < Real.log 2 := by
  refine lt_of_le_of_lt ?_ Real.log_two_gt_d9
  by_cases h0 : k = 0
  · subst k
    interval_cases c <;> norm_num
  by_cases h1 : k = 1
  · subst k
    interval_cases c <;> norm_num
  have hr : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  rcases hr with h|h|h|h
  · have he : k%2 = 0 := by omega
    interval_cases c <;> norm_num [h0,h1,h,he]
  · have he : k%2 = 1 := by omega
    interval_cases c <;> norm_num [h0,h1,h,he]
  · have he : k%2 = 0 := by omega
    interval_cases c <;> norm_num [h0,h1,h,he]
  · have he : k%2 = 1 := by omega
    interval_cases c <;> norm_num [h0,h1,h,he]

lemma sum_cost_if (s : Finset ℕ) (p : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (P : Prop) [Decidable P] (hp : p ∈ s → P) :
    (∑ q ∈ s, if q = p then w else 0) ≤ if P then w else 0 := by
  rw [sum_ite_eq']
  split
  · rename_i h
    rw [if_pos (hp h)]
  · split <;> first | exact hw | exact le_rfl

set_option maxHeartbeats 1200000 in
lemma all_deficient (Y n : ℕ) (hY : 16^1000 ≤ Y) (hY' : 5 ≤ Y) (hsize : n ≤ 16^Y)
    (hn : n % 8 = 5) (s : Finset ℕ)
    (hs : ∀ p : ℕ, Nat.Prime p → 5 < p → p ≤ Y → p ∈ s)
    (x : (p : ℕ) → ZMod p)
    (hmod : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ Y →
      (n : ZMod p) = if p = 3 ∨ p = 5 then -1 else x p)
    (hx : ∀ c : ℕ, c ≤ 1 → ∀ k : ℕ,
      (∑ p ∈ s with x p + (c:ZMod p) = 2^k, (1:ℝ)/((p:ℝ)-1)) ≤
      (if (c = 0 ∧ k % 2 = 1) then 0.190 else 0) +
      (((if (c = 1 ∧ k % 2 = 0) then 0.190 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 2 = 0) ∨ (c = 1 ∧ k ≠ 1 ∧ k % 2 = 1)) then 0.051 else 0)) +
      (((if (c = 0 ∧ k % 4 = 2) then 0.320 else 0) +
        (if ((c = 0 ∧ k ≠ 0 ∧ k % 4 = 0) ∨ (c = 1 ∧ k % 4 = 3)) then 0.131 else 0)) + 0.095)))
    (hsp : ∀ p ∈ s, Nat.Prime p)
    (c k : ℕ) (hc : c ≤ 1) (hk : 2^k < n+c) :
    IsDeficient (n+c-2^k) := by
  let z := n+c-2^k
  let t := z.primeFactors
  have hz : 0 < z := Nat.sub_pos_of_lt hk
  have ht (p : ℕ) (hp : p ∈ t) := Nat.mem_primeFactors.mp hp
  have hd (p : ℕ) (hp : p ∈ t) : (n : ZMod p) + c = 2^k := by
    have he := ((Nat.modEq_iff_dvd' hk.le).mpr (ht p hp).2.1).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have h3 (hp : 3 ∈ t) : c = 0 ∧ k % 2 = 1 := by
    have he := hd 3 hp
    rw [hmod _ Nat.prime_three (by decide) (by omega), if_pos (.inl rfl)] at he
    obtain ⟨h0,hr⟩ := zero_m Nat.prime_three (by decide) hc he
    exact ⟨h0, parity_hit Nat.prime_three rfl hr⟩
  have h5 (hp : 5 ∈ t) : c = 0 ∧ k % 4 = 2 := by
    have he := hd 5 hp
    rw [hmod _ (by decide) (by decide) hY', if_pos (.inr rfl)] at he
    obtain ⟨h0,hr⟩ := zero_m (by decide : Nat.Prime 5) (by decide) hc he
    exact ⟨h0, four_hit (by decide : Nat.Prime 5) rfl hr⟩
  have hrest : t.filter (fun p => 5 < p ∧ p ≤ Y) ⊆
      s.filter (fun p => x p + (c:ZMod p) = 2^k) := by
    intro p hp
    obtain ⟨h,h5',hle⟩ := mem_filter.mp hp
    have he := hd p h
    rw [hmod _ (ht p h).1 (by omega) hle, if_neg (by omega)] at he
    exact mem_filter.mpr ⟨hs _ (ht p h).1 h5' hle,he⟩
  let e : ℕ := if c = 0 then (if k = 0 then 2 else 0) else
      (if k = 1 then 2 else 1)
  let v : ℝ := if e = 0 then 0 else if e = 1 then 0.406 else 0.560
  have hv : 0 ≤ v := by unfold v; split_ifs <;> norm_num
  have htail := rough_tail z Y hz hY (by
    have : 0 < (2:ℕ)^k := by positivity
    unfold z
    omega)
  have h2 : (∑ p ∈ t, if p = 2 then v else 0) ≤ v := by
    rw [sum_ite_eq']
    split <;> first | exact hv | exact le_rfl
  have hu := sum_cost_if t 3 0.406 (by norm_num) (c = 0 ∧ k % 2 = 1) h3
  have hw := sum_cost_if t 5 0.224 (by norm_num) (c = 0 ∧ k % 4 = 2) h5
  have hl := (sum_le_sum_of_subset_of_nonneg hrest
    (f:=fun p : ℕ => (1:ℝ) / ((p:ℝ)-1))
    (fun p h _ => positive_weight (hsp p (mem_filter.mp h).1).one_lt)).trans (hx c hc k)
  apply deficient_of_charge z e hz (by unfold e; split_ifs <;> decide)
      (two_adic n hn c k hc hk)
  apply lt_of_le_of_lt _ (budget c k hc)
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add
    (add_le_add h2 hu) hw) hl) htail)
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hpp := (ht p hp).1
  have hlarge := hpp.two_le
  have h4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hpp)
  change (if p = 2 then v else _) = _
  split_ifs <;> first | omega | ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108957.main := by
  intro hpool hpack
  have hh : {n : ℕ | n ∈ a108957Set ∧ n + 1 ∈ a108957Set}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    let Y := max (16^1000) (N+5)
    have hY : 16^1000 ≤ Y := le_max_left _ _
    have hN : N+5 ≤ Y := le_max_right _ _
    let s := (range (Y+1)).filter (fun p => Nat.Prime p ∧ 5 < p)
    have hs (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
    obtain ⟨x,hx⟩ := assemble hpool hpack s hs
    obtain ⟨n,hn,hsize,h8,hmod⟩ := choose_integer Y (by omega) x
    have ha := all_deficient Y n hY (by omega) hsize h8 s
      (fun p hp h5 hle => mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h5⟩)
      x hmod hx (fun p hp => (hs p hp).1)
    exact ⟨n,⟨⟨by omega, fun k hk => ha 0 k (by decide) hk⟩,
      ⟨by omega, fun k hk => ha 1 k (by decide) hk⟩⟩, by omega⟩
  exact ⟨hh.mono fun _ h => h.1, hh⟩

end OMA.R_oeis_a108957_R2
