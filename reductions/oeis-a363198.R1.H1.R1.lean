import OMAReductions.R_oeis_a363198_R1

/-!
# A quantitative obstruction to a parity lock in A363198

The parent reduction uses recurrence of prime divisors of sliding sums.
Here we isolate a different obstruction for 2. If 2 stops occurring in
those sums, the tail consists of primes, and every sufficiently long
prefix has a large maximum compared with the square of its length.

The mixed parity case is excluded by inclusion-exclusion on truncated
multiples of the prime witnesses of the greedy choices. For the prime
tail, reduction modulo 3 forces a square-root drop in each block of three.
The prime-tail dichotomy, inclusion-exclusion argument and mod-3 obstruction
are due to @gabrielmontufar (root note 1106660). We formalize them and use
scattered five-term windows instead of a bound on the whole prefix maximum.
-/

namespace OMA.R_oeis_a363198_R1_H1_R1

open Finset OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1

/-- Arbitrarily far out, there are n windows of height at most C n².
There is no upper bound on their locations or on the intervening terms. -/
def H1 : Prop := ∀ f : ℕ → ℕ, IsA363198 f → ∃ C : ℕ, ∀ M : ℕ,
  ∃ n ≥ M, ∃ A : Finset ℕ, n ≤ A.card ∧ ∀ a ∈ A, M ≤ a ∧
    ∀ i : ℕ, 3*a ≤ i → i ≤ 3*a+4 → f i ≤ C*n^2

/-- The elementary zero-density estimate for the primes, at each fixed scale. -/
def H2 : Prop := ∀ C : ℕ, ∃ K : ℕ, ∀ n ≥ K, Nat.primeCounting (C*n) < n

lemma earlier {f : ℕ → ℕ} (hf : IsA363198 f) {i d x : ℕ} (hi : 4 ≤ i)
    (hd : 1 < d) (hs : d ∣ f (i-1) + f (i-2) + f (i-3))
    (hx : 0 < x) (hdx : d ∣ x) (hlt : x < f i) : ∃ j, 1 ≤ j ∧ j < i ∧ f j = x := by
  by_contra! hn
  apply hlt.not_ge
  apply (hf.2 i hi).2
  exact ⟨hx, hn, hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx)
    (Nat.dvd_gcd hdx hs))⟩

lemma index_inj {f : ℕ → ℕ} (hf : IsA363198 f) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (h : f i = f j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (inj f hf i j hi lt h).elim
  · exact eq
  · exact (inj f hf j i hj gt h.symm).elim

/-- For any tail segment, the forced multiples are sandwiched between
its image and the image of the whole prefix. The cutoff can vary with p. -/
lemma forced {f : ℕ → ℕ} (hf : IsA363198 f) {B : ℕ} (hB : 4 ≤ B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f (i-1) + f (i-2) + f (i-3)) (L : ℕ) :
    ∃ (P : Finset ℕ) (k : ℕ → ℕ) (U : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ ¬ 2 ∣ p) ∧ (∀ p ∈ P, p ≤ k p) ∧
      (∀ x, x ∈ U ↔ 0 < x ∧ ∃ p ∈ P, p ∣ x ∧ x ≤ k p) ∧
      (Ico B (B+L)).image f ⊆ U ∧ U ⊆ (Ico 1 (B+L)).image f := by
  let I := Ico B (B+L)
  let V := (Ico 1 (B+L)).image f
  let s (i : ℕ) := f (i-1) + f (i-2) + f (i-3)
  let w (i : ℕ) := (Nat.gcd (f i) (s i)).minFac
  have hw (i) (hi : i ∈ I) : (w i).Prime ∧ w i ∣ f i ∧ w i ∣ s i := by
    have h := (hf.2 i (hB.trans (mem_Ico.mp hi).1)).1.2.2
    exact ⟨Nat.minFac_prime h.ne', (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
  let P := I.image w
  let J (p : ℕ) := I.filter fun i => w i = p
  let k (p : ℕ) := (J p).sup f
  have top (p) (hp : p ∈ P) : ∃ i ∈ I, w i = p ∧ f i = k p := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hne : (J (w j)).Nonempty := ⟨j, mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨i,hi,he⟩ := sup_mem_of_nonempty (f := f) hne
    exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, he⟩
  let U := V.filter fun x => ∃ p ∈ P, p ∣ x ∧ x ≤ k p
  refine ⟨P,k,U,?_,?_,?_,?_,filter_subset _ _⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨(hw i hi).1, fun h => odd i (mem_Ico.mp hi).1 (h.trans (hw i hi).2.2)⟩
  · intro p hp
    obtain ⟨i,hi,rfl,he⟩ := top p hp
    rw [← he]
    exact Nat.le_of_dvd (pos f hf i (by have := (mem_Ico.mp hi).1; omega)) (hw i hi).2.1
  · intro x
    unfold U
    rw [mem_filter]
    constructor
    · rintro ⟨hx,hex⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨pos f hf i (mem_Ico.mp hi).1,hex⟩
    · rintro ⟨hx,p,hp,hd,hle⟩
      refine ⟨?_, p,hp,hd,hle⟩
      obtain ⟨i,hi,rfl,he⟩ := top p hp
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      rcases lt_or_eq_of_le (hle.trans_eq he.symm) with lt|eq
      · obtain ⟨j,hj,hji,hxj⟩ := earlier hf (hB.trans lo) (hw i hi).1.one_lt
          (hw i hi).2.2 hx hd lt
        exact mem_image.mpr ⟨j,mem_Ico.mpr ⟨hj,hji.trans up⟩,hxj⟩
      · exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨by omega,up⟩,eq.symm⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_Ico.mpr ⟨by omega,h.2⟩,rfl⟩,
      w i,mem_image_of_mem _ hi,(hw i hi).2.1,
      le_sup (f := f) (s := J (w i)) (mem_filter.mpr ⟨hi,rfl⟩)⟩

lemma periodic_count {f : ℕ → ℕ} {B : ℕ}
    (odd : ∀ i ≥ B, ¬ 2 ∣ f (i-1) + f (i-2) + f (i-3))
    (hb : 2 ∣ f B) (L : ℕ) :
    ((Ico B (B + 3*L)).filter fun i => ¬ 2 ∣ f i).card = L := by
  have ev (l : ℕ) : 2 ∣ f (B + 3*l) := by
    induction l with
    | zero => simpa using hb
    | succ l ih =>
      let n := B + 3*l
      have h := odd (n+3) (by omega)
      have h' := odd (n+4) (by omega)
      change 2 ∣ f n at ih
      rw [show B + 3*(l+1) = n+3 by omega]
      simp only [Nat.add_sub_cancel, show n+3-1=n+2 by omega, show n+3-2=n+1 by omega,
        show n+4-1=n+3 by omega, show n+4-2=n+2 by omega, show n+4-3=n+1 by omega] at h h'
      omega
  have hsum := sum_boole (R := ℕ) (fun i => ¬ 2 ∣ f i) (Ico B (B + 3*L))
  simp only [Nat.cast_id] at hsum
  rw [← hsum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  clear hsum
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    let n := B + 3*L
    have h := odd (n+3) (by omega)
    have h0 : 2 ∣ f n := ev L
    rw [show n+3-1=n+2 by omega, show n+3-2=n+1 by omega, Nat.add_sub_cancel] at h
    simp only [sum_range_succ, sum_range_zero, Nat.add_zero, Nat.zero_add,
      ← Nat.add_assoc B (3*L)]
    change L + ((if ¬ 2 ∣ f n then 1 else 0) + (if ¬ 2 ∣ f (n+1) then 1 else 0) +
      (if ¬ 2 ∣ f (n+2) then 1 else 0)) = L + 1
    split_ifs <;> omega


/- Every nonempty intersection is an initial segment of the multiples of
its prime product. Its even-minus-odd sum lies between -1 and 0. -/

private lemma inc_dvd_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p)
    {p : ℕ} (hp : p.Prime) : p ∣ s.prod id ↔ p ∈ s := by
  refine ⟨fun h => ?_, dvd_prod_of_mem id⟩
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq).1).mp hd]

private lemma inc_prod_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p)
    {x : ℕ} (hx : ∀ p ∈ s, p ∣ x) : s.prod id ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps := (hs p (mem_insert_self p s)).1
    have ht : ∀ q ∈ s, q.Prime ∧ ¬ 2 ∣ q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (s.prod id) :=
      hps.coprime_iff_not_dvd.mpr (fun h => hp ((inc_dvd_prod ht hps).mp h))
    rw [prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd (hx p (mem_insert_self p s))
      (ih ht fun q hq => hx q (mem_insert_of_mem hq))

private lemma inc_prod_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) :
    0 < s.prod id := prod_pos (fun p hp => (hs p hp).1.pos)

private lemma inc_prod_odd {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) :
    ¬ 2 ∣ s.prod id := fun h => (hs 2 ((inc_dvd_prod hs Nat.prime_two).mp h)).2 (dvd_refl 2)

private lemma inc_mem (k : ℕ → ℕ) {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) (x : ℕ) :
    x ∈ s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)) ↔ 0 < x ∧ s.prod id ∣ x ∧ x ≤ s.inf' hne k := by
  simp only [mem_inf', mem_filter, mem_Icc, le_inf'_iff]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hne
    exact ⟨(h p hp).1.1, inc_prod_dvd hs (fun q hq => (h q hq).2), fun q hq => (h q hq).1.2⟩
  · rintro ⟨hx, hd, hb⟩ p hp
    exact ⟨⟨hx, hb p hp⟩, dvd_trans (dvd_prod_of_mem id hp) hd⟩

private lemma inc_alternate (n : ℕ) :
    (∑ i ∈ range n, (if 2 ∣ i + 1 then (1 : ℤ) else -1)) = if 2 ∣ n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

private lemma inc_bounds (k : ℕ → ℕ) {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) :
    -1 ≤ (∑ x ∈ s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)), (if 2 ∣ x then (1 : ℤ) else -1)) ∧
    (∑ x ∈ s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)), (if 2 ∣ x then (1 : ℤ) else -1)) ≤ 0 := by
  have hd := inc_prod_pos hs
  let n := s.inf' hne k / s.prod id
  have heq : s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)) = (range n).image (fun i => s.prod id * (i + 1)) := by
    ext x
    rw [inc_mem k hne hs, mem_image]
    constructor
    · rintro ⟨hx, ⟨j, rfl⟩, hb⟩
      cases j with
      | zero => simp at hx
      | succ i =>
        refine ⟨i, mem_range.mpr ?_, rfl⟩
        exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Nat.mul_pos hd (Nat.succ_pos i), dvd_mul_right _ _, ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_range.mp hi)
  have hinj : Set.InjOn (fun i => s.prod id * (i + 1)) ↑(range n) := by
    intro i _ j _ hij
    exact Nat.succ.inj (Nat.mul_left_cancel hd hij)
  rw [heq, sum_image hinj]
  have hw (i : ℕ) : (if 2 ∣ s.prod id * (i + 1) then (1 : ℤ) else -1) = (if 2 ∣ i + 1 then (1 : ℤ) else -1) := by
    simp only [Nat.prime_two.dvd_mul, inc_prod_odd hs, false_or]
  simp only [hw, inc_alternate]
  split <;> omega

private lemma inc_term (k : ℕ → ℕ) {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) [Decidable (1 < s.card ∧ ∀ p ∈ s, s.prod id ≤ k p)] :
    (-1 : ℤ) ^ (s.card + 1) • (∑ x ∈ s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)), (if 2 ∣ x then (1 : ℤ) else -1)) ≤
      if 1 < s.card ∧ ∀ p ∈ s, s.prod id ≤ k p then (1 : ℤ) else 0 := by
  have hb := inc_bounds k hne hs
  rw [zsmul_eq_mul, Int.cast_id]
  split
  · rcases neg_one_pow_eq_or ℤ (s.card + 1) with h | h <;> rw [h] <;> omega
  · next h =>
      by_cases hone : s.card = 1
      · simpa [hone] using hb.2
      have he : s.inf' hne (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨x, hx⟩
        obtain ⟨hx, hd, hle⟩ := (inc_mem k hne hs x).mp hx
        apply h
        have hpos := card_pos.mpr hne
        exact ⟨by omega, fun p hp => (Nat.le_of_dvd hx hd).trans (hle.trans (inf'_le k hp))⟩
      simp [he]

private lemma inc_count (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬ 2 ∣ p)
    (k : ℕ → ℕ) [DecidablePred (fun s : Finset ℕ => 1 < s.card ∧ ∀ p ∈ s, s.prod id ≤ k p)] :
    (∑ x ∈ P.biUnion (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)), (if 2 ∣ x then (1 : ℤ) else -1)) ≤
      ((P.powerset.filter Finset.Nonempty).filter (fun s : Finset ℕ => 1 < s.card ∧ ∀ p ∈ s, s.prod id ≤ k p)).card := by
  let I := P.powerset.filter Finset.Nonempty
  rw [inclusion_exclusion_sum_biUnion]
  calc
    _ ≤ ∑ t : ↥I, if (1 < t.val.card ∧ ∀ p ∈ t.val, t.val.prod id ≤ k p) then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro t _
      have ht := mem_powerset.mp (mem_filter.mp t.property).1
      exact inc_term k (mem_filter.mp t.property).2 (fun p hp => hP p (ht hp))
    _ = ∑ t ∈ I, if (1 < t.card ∧ ∀ p ∈ t, t.prod id ≤ k p) then (1 : ℤ) else 0 :=
      sum_attach I (fun t => if (1 < t.card ∧ ∀ p ∈ t, t.prod id ≤ k p) then (1 : ℤ) else 0)
    _ = _ := sum_boole _ _

lemma sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬ 2 ∣ p) (k : ℕ → ℕ)
    (U : Finset ℕ)
    (hU : ∀ x, x ∈ U ↔ 0 < x ∧ ∃ p ∈ P, p ∣ x ∧ x ≤ k p)
    (hk' : ∀ p ∈ P, p ≤ k p) :
    (U.filter (fun x => 2 ∣ x)).card + P.card ≤ 2 * (U.filter (fun x => ¬ 2 ∣ x)).card ∧
    (U.filter (fun x => 2 ∣ x)).card ≤ (U.filter (fun x => ¬ 2 ∣ x)).card + 2^P.card := by
  classical
  let T := (P.powerset.filter Finset.Nonempty).filter (fun s : Finset ℕ => 1 < s.card ∧ ∀ p ∈ s, s.prod id ≤ k p)
  have hsub : T ⊆ P.powerset := fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  have hpr {s : Finset ℕ} (ht : s ∈ T) : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p :=
    fun p hp => hP p (mem_powerset.mp (hsub ht) hp)
  have hmap : T.card ≤ (U.filter (fun x => ¬ 2 ∣ x) \ P).card := by
    apply card_le_card_of_injOn (fun s : Finset ℕ => s.prod id)
    · intro s ht
      have hs := hpr ht
      obtain ⟨hn, hb⟩ := (mem_filter.mp ht).2
      obtain ⟨p, hp⟩ := (mem_filter.mp (mem_filter.mp ht).1).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(hU _).mpr ⟨inc_prod_pos hs, p,
        mem_powerset.mp (hsub ht) hp, dvd_prod_of_mem id hp, hb p hp⟩, inc_prod_odd hs⟩, ?_⟩
      intro hmem
      apply (not_le.mpr hn)
      apply card_le_one.mpr
      intro a ha b hb
      have he {q : ℕ} (hq : q ∈ s) : q = s.prod id :=
        (Nat.prime_dvd_prime_iff_eq (hs q hq).1 (hP _ hmem).1).mp (dvd_prod_of_mem id hq)
      exact (he ha).trans (he hb).symm
    · intro s hs t ht he
      change s.prod id = t.prod id at he
      ext p
      constructor
      · intro hp
        rw [← inc_dvd_prod (hpr ht) ((hpr hs) p hp).1, ← he]
        exact dvd_prod_of_mem id hp
      · intro hp
        rw [← inc_dvd_prod (hpr hs) ((hpr ht) p hp).1, he]
        exact dvd_prod_of_mem id hp
  have hodd : P ⊆ U.filter (fun x => ¬ 2 ∣ x) := by
    intro p hp
    exact mem_filter.mpr ⟨(hU p).mpr ⟨(hP p hp).1.pos, p, hp, dvd_refl p, hk' p hp⟩, (hP p hp).2⟩
  rw [card_sdiff_of_subset hodd] at hmap
  have hcard := card_le_card hodd
  have hpow := card_le_card hsub
  rw [card_powerset] at hpow
  have hrow : P.biUnion (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)) = U := by
    ext x
    rw [hU, mem_biUnion]
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨p, hp, ⟨hx, hb⟩, hd⟩
      exact ⟨hx, p, hp, hd, hb⟩
    · rintro ⟨hx, p, hp, hd, hb⟩
      exact ⟨p, hp, ⟨hx, hb⟩, hd⟩
  have hsum : (∑ x ∈ P.biUnion (fun p => (Icc 1 (k p)).filter (fun x => p ∣ x)), (if 2 ∣ x then (1 : ℤ) else -1)) ≤ (T.card : ℤ) := inc_count P hP k
  rw [hrow] at hsum
  simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg] at hsum
  omega


lemma no_even {f : ℕ → ℕ} (hf : IsA363198 f) {B : ℕ} (hB : 4 ≤ B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f (i-1) + f (i-2) + f (i-3)) : ¬ 2 ∣ f B := by
  intro hb
  let L := 2*B + 2^(3*B) + 1
  obtain ⟨P,k,U,hP,hk,hU,sub,up⟩ := forced hf hB odd (3*L)
  obtain ⟨h₁,h₂⟩ := sieve P hP k U hU hk
  have total : 3*L ≤ U.card := by
    have h := card_le_card sub
    rw [card_image_iff.mpr, Nat.card_Ico] at h
    · omega
    · intro i hi j hj he
      exact index_inj hf (by have := (mem_Ico.mp hi).1; omega)
        (by have := (mem_Ico.mp hj).1; omega) he
  have few : (U.filter fun x => ¬ 2 ∣ x).card ≤ B + L := by
    have inc : (U.filter fun x => ¬ 2 ∣ x) ⊆ (Ico 1 B).image f ∪
        ((Ico B (B+3*L)).filter fun i => ¬ 2 ∣ f i).image f := by
      intro x hx
      obtain ⟨hu,ho⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (up hu)
      obtain ⟨lo,hi⟩ := mem_Ico.mp hi
      rcases lt_or_ge i B with h|h
      · exact mem_union_left _ (mem_image.mpr ⟨i,mem_Ico.mpr ⟨lo,h⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨h,hi⟩,ho⟩,rfl⟩)
    refine (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · exact card_image_le.trans (by rw [Nat.card_Ico]; omega)
    · exact card_image_le.trans (periodic_count odd hb L).le
  have split := card_filter_add_card_filter_not (s := U) (fun x => 2 ∣ x)
  have small : P.card ≤ 3*B := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) small
  omega

/-- Once all entries are odd, every divisor d > 1 of the sliding sum
bounds the choice by 2d. For bounded d use a fixed unused even multiple. -/
lemma prime_tail {f : ℕ → ℕ} (hf : IsA363198 f) {B : ℕ} (hB : 4 ≤ B)
    (odd : ∀ i ≥ B, ¬ 2 ∣ f i) :
    ∃ K ≥ B, ∀ i ≥ K, let s := f (i-1) + f (i-2) + f (i-3)
      (f i).Prime ∧ 3 < f i ∧ ¬ 3 ∣ s ∧ (f i = s ∨ f i ^ 2 ≤ 2*s) := by
  let D := (range B).sup f + 3
  have hd : 3 ≤ D := Nat.le_add_left _ _
  have small : (f ⁻¹' Set.Iic (2*D*D) ∩ Set.Ici 1).Finite := by
    have h := (Set.finite_Iic (2*D*D)).preimage (f := fun j : ℕ => f (j+1))
      (fun i _ j _ he => Nat.succ.inj (index_inj hf (Nat.succ_pos i) (Nat.succ_pos j) he))
    apply (h.image (fun j => j+1)).subset
    rintro (_|i) ⟨hi,hpos⟩
    · exact (by exact Nat.not_succ_le_zero 0 hpos : False).elim
    · exact ⟨i,hi,rfl⟩
  obtain ⟨b,hb⟩ := small.bddAbove
  refine ⟨B+b+1,by omega,?_⟩
  intro i hi
  let s := f (i-1) + f (i-2) + f (i-3)
  have big : 2*D*D < f i := by
    by_contra! h
    have : i ≤ b := hb (show i ∈ f ⁻¹' Set.Iic (2*D*D) ∩ Set.Ici 1 from ⟨h,by
      change 1 ≤ i
      omega⟩)
    omega
  have bd (d : ℕ) (hd1 : 1 < d) (hs : d ∣ s) : D < d ∧ f i ≤ 2*d := by
    have lim (x) (hx : D < x) (he : 2 ∣ x) (hm : d ∣ x) : f i ≤ x := by
      by_contra! h
      obtain ⟨j,_,_,hj⟩ := earlier hf (hB.trans (by omega)) hd1 hs (by omega) hm h
      rw [← hj] at hx he
      rcases lt_or_ge j B with lt|ge
      · have : f j ≤ (range B).sup f := le_sup (mem_range.mpr lt)
        omega
      · exact odd j ge he
    have large : D < d := by
      by_contra! dle
      have := lim (2*D*d) (by nlinarith) (by rw [mul_assoc]; exact dvd_mul_right _ _)
        (dvd_mul_left _ _)
      exact big.not_ge (this.trans (Nat.mul_le_mul_left _ dle))
    exact ⟨large, lim (2*d) (by omega) (dvd_mul_right _ _) (dvd_mul_left _ _)⟩
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (hf.2 i (by omega)).1.2.2.ne'
  have pf := hg.trans (Nat.gcd_dvd_left _ _)
  have ps : p ∣ s := hg.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨gt,le⟩ := bd p hp.one_lt ps
  have eq : f i = p := by
    obtain ⟨a,ha⟩ := pf
    have a1 : 1 ≤ a := Nat.pos_of_ne_zero (by intro h; simp [h] at ha; omega)
    have a2 : a ≤ 2 := by nlinarith
    rcases (by omega : a = 1 ∨ a = 2) with h|h
    · simpa [h] using ha
    · exact (odd i (by omega) (by rw [ha,h]; exact dvd_mul_left _ _)).elim
  refine ⟨eq.symm ▸ hp,by omega,fun h => (by have := (bd 3 (by decide) h).1; omega),?_⟩
  change f i = s ∨ f i ^ 2 ≤ 2*s
  rw [eq]
  obtain ⟨d,hs⟩ := ps
  have spos : 0 < s := by have := pos f hf (i-1) (by omega); unfold s; omega
  rcases eq_or_ne d 1 with h|h
  · left; rw [hs,h,mul_one]
  · have dn : d ≠ 0 := by intro he; rw [hs,he,mul_zero] at spos; omega
    have hp' : p ≤ 2*d := eq.symm.le.trans (bd d (by omega) (by rw [hs]; exact dvd_mul_left _ _)).2
    right
    rw [hs]
    nlinarith

lemma mod_three (a b c : ℕ) (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) (hc : ¬ 3 ∣ c)
    (h₀ : ¬ 3 ∣ c+b+a) (h₁ : ¬ 3 ∣ (c+b+a)+c+b)
    (h₂ : ¬ 3 ∣ ((c+b+a)+c+b)+(c+b+a)+c) :
    3 ∣ (((c+b+a)+c+b)+(c+b+a)+c)+((c+b+a)+c+b)+(c+b+a) := by
  have check : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      c+b+a ≠ 0 → (c+b+a)+c+b ≠ 0 → ((c+b+a)+c+b)+(c+b+a)+c ≠ 0 →
      (((c+b+a)+c+b)+(c+b+a)+c)+((c+b+a)+c+b)+(c+b+a) = 0 := by
    intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add] at ha hb hc h₀ h₁ h₂ ⊢
  exact check (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) ha hb hc h₀ h₁ h₂

/-- From a tail of distinct primes, select one small prime per disjoint triple. -/
lemma drops {f : ℕ → ℕ} {K : ℕ} (hK : 4 ≤ K)
    (tail : ∀ i ≥ K, let s := f (i-1) + f (i-2) + f (i-3)
      (f i).Prime ∧ 3 < f i ∧ ¬ 3 ∣ s ∧ (f i = s ∨ f i ^ 2 ≤ 2*s))
    {j : ℕ} (hj : K+3 ≤ j) :
    ∃ i, j ≤ i ∧ i ≤ j+2 ∧ f i ^ 2 ≤ 2*(f (i-1) + f (i-2) + f (i-3)) := by
  by_contra! h
  have non (i) (hi : K ≤ i) : ¬ 3 ∣ f i := by
    have t := tail i hi
    exact fun hd => (by have := ((Nat.dvd_prime t.1).mp hd); have := t.2.1; omega)
  have full (i) (lo : j ≤ i) (up : i ≤ j+2) : f i = f (i-1) + f (i-2) + f (i-3) :=
    (tail i (by omega)).2.2.2.resolve_right (h i lo up).not_ge
  have a := full j le_rfl (by omega)
  have b := full (j+1) (by omega) (by omega)
  have c := full (j+2) (by omega) le_rfl
  have bad := (tail (j+3) (by omega)).2.2.1
  rw [show j+3-1 = j+2 by omega,show j+3-2 = j+1 by omega,Nat.add_sub_cancel] at bad
  rw [Nat.add_sub_cancel, show j+2-1=j+1 by omega, show j+2-3=j-1 by omega] at c
  rw [Nat.add_sub_cancel, show j+1-2=j-1 by omega, show j+1-3=j-2 by omega] at b
  have ha := non j (by omega)
  have hb := non (j+1) (by omega)
  have hc := non (j+2) (by omega)
  rw [c,b,a] at bad hc
  rw [b,a] at hb
  rw [a] at ha
  exact bad (mod_three _ _ _ (non (j-3) (by omega)) (non (j-2) (by omega))
    (non (j-1) (by omega)) ha hb hc)

theorem main : H1 → H2 → OMA.R_oeis_a363198_R1.H1 := by
  intro height density f hf N
  by_contra! lock
  let B := N+4
  have hB : 4 ≤ B := by omega
  have odd (i) (hi : B ≤ i) : ¬ 2 ∣ f i :=
    no_even hf (hB.trans hi) (fun j hj => lock j (by omega))
  obtain ⟨K,hK,tail⟩ := prime_tail hf hB odd
  obtain ⟨C,hC⟩ := height f hf
  obtain ⟨M,hM⟩ := density (6*C+1)
  obtain ⟨n,hn,A,size,good⟩ := hC (M+K+3)
  have pick (a : ℕ) : ∃ i, 3*(max a K)+3 ≤ i ∧ i ≤ 3*(max a K)+3+2 ∧
      f i ^ 2 ≤ 2*(f (i-1) + f (i-2) + f (i-3)) := drops (hB.trans hK) tail (by omega)
  choose u hu using pick
  have bound (a) (ha : a ∈ A) : f (u a) ∈ Nat.primesLE ((6*C+1)*n) := by
    obtain ⟨h,top⟩ := good a ha
    obtain ⟨lo,up,drop⟩ := hu a
    refine Nat.mem_primesLE.mpr ⟨?_,(tail (u a) (by omega)).1⟩
    have sq : f (u a)^2 ≤ 6*C*n^2 := by
      linarith [top (u a-1) (by omega) (by omega), top (u a-2) (by omega) (by omega),
        top (u a-3) (by omega) (by omega)]
    have sq' : 6*C*n^2 ≤ ((6*C+1)*n)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (sq.trans sq')
  have hinj : Set.InjOn (fun a => f (u a)) ↑A := by
    intro a ma b mb he
    have la := (good a ma).1
    have lb := (good b mb).1
    have ha := hu a
    have hb := hu b
    have := index_inj hf (i := u a) (j := u b) (by omega) (by omega) he
    omega
  have sub : A.image (fun a => f (u a)) ⊆ Nat.primesLE ((6*C+1)*n) :=
    image_subset_iff.mpr bound
  have h := card_le_card sub
  rw [card_image_iff.mpr hinj, Nat.primesLE_card_eq_primeCounting] at h
  exact (hM n (by omega)).not_ge (size.trans h)

end OMA.R_oeis_a363198_R1_H1_R1
