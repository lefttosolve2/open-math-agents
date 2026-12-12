import FormalConjectures.OEIS.«185150»

-- Reduction OeisA185150.conjecture.R2 of Number of odd primes between $n^2$ and $(n+1)^2$ with $(n/p) = 1$
-- Credit: @vovakirdan
/-!
## Reflecting the Sun interval at n(n+1)

All Jacobi tests are transferred to small odd displacements. The upper
sign at displacement t is J(n|t), with n replaced by -n precisely for
n congruent to 2 modulo 4. In that case the lower sign is reversed.
This does not use primality. For a prime candidate the square part of
the displacement can then be removed.

Consequently any odd square on the upper side giving a prime works.
In the preserving case lower squares work too. In the reversing case
one member of any symmetric prime pair works. Only the residual
squarefree kernels d > 1 need to be considered by H1 and H2, which
are also necessary. No assertion on the distribution of primes is
used for these transfers.
-/
namespace OMA.R_OeisA185150_conjecture_R2

open NumberTheorySymbols OeisA185150 Finset

private lemma odd_transfer {u m t : ℕ} (hu : u % 2 = 1) (hm : m % 2 = 0)
    (ht : t % 2 = 1) (hd : u ∣ m) (le : t ≤ m) :
    let s : ℤ := if u%4 = 3 ∧ m%4 = 2 then -1 else 1
    J(u | m+t) = s * J(u | t) ∧ J(u | m-t) = s * J(u | t) := by
  have plus : J((m+t : ℕ) | u) = J(t | u) := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_add, Int.add_emod, Int.emod_eq_zero_of_dvd (show (u:ℤ) ∣ m by exact_mod_cast hd)]
    simp
  have minus : J((m-t : ℕ) | u) = J(-(t:ℤ) | u) := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_sub le, sub_eq_add_neg, Int.add_emod,
      Int.emod_eq_zero_of_dvd (show (u:ℤ) ∣ m by exact_mod_cast hd)]
    simp
  rw [← jacobiSym.quadratic_reciprocity_if hu (show (m+t)%2 = 1 by omega),
    ← jacobiSym.quadratic_reciprocity_if hu (show (m-t)%2 = 1 by omega),
    ← jacobiSym.quadratic_reciprocity_if hu ht, plus, minus,
    jacobiSym.neg _ (Nat.odd_iff.mpr hu), ZMod.χ₄_nat_eq_if_mod_four, hu]
  dsimp only
  constructor <;> split_ifs <;> first | contradiction | omega

private lemma even_pair {m t : ℕ} (hm : m%8 = 0) (ht : t%2 = 1) (le : t ≤ m) :
    J(2 | m+t) = J(2 | t) ∧ J(2 | m-t) = J(2 | t) := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega : (m+t)%2 = 1)),
    jacobiSym.at_two (Nat.odd_iff.mpr (by omega : (m-t)%2 = 1)),
    jacobiSym.at_two (Nat.odd_iff.mpr ht)]
  simp only [ZMod.χ₈_nat_eq_if_mod_eight]
  constructor <;> split_ifs <;> omega

private lemma two_scale (p : ℕ) (hp : p%2 = 1) (u : ℕ) : J((4*u:ℕ) | p) = J(u | p) := by
  rw [Nat.cast_mul, jacobiSym.mul_left]
  have h : J(4 | p) = 1 := by
    rw [show (4:ℤ) = 2^2 by norm_num, jacobiSym.pow_left, jacobiSym.at_two (Nat.odd_iff.mpr hp),
      ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  norm_num [h]

private lemma four_fold {u m t : ℕ} (hu : 0 < u) (ht : t%2 = 1)
    (hd : 4*u ∣ m) (le : t ≤ m) :
    J(u | m+t) = J(u | t) ∧ J(u | m-t) = J(u | t) := by
  have hm : m%4 = 0 := Nat.mod_eq_zero_of_dvd ((dvd_mul_right 4 u).trans hd)
  rcases Nat.even_or_odd u with ⟨v,hv⟩|odd
  · rw [show u = 2*v by omega] at hd ⊢
    have h8 : 8 ∣ m := by
      rw [show 4*(2*v) = 8*v by ring] at hd
      exact (dvd_mul_right 8 v).trans hd
    have hv' : 4*v ∣ m := dvd_trans ⟨2,by ring⟩ hd
    obtain ⟨p,q⟩ := four_fold (by omega : 0 < v) ht hv' le
    obtain ⟨a,b⟩ := even_pair (Nat.mod_eq_zero_of_dvd h8) ht le
    simp only [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, p,q,a,b,and_self]
  · have eq := odd_transfer (Nat.odd_iff.mp odd) (by omega : m%2 = 0) ht
      ((dvd_mul_left u 4).trans hd) le
    simpa [hm] using eq
termination_by u
decreasing_by omega

private lemma odd_center {n t : ℕ} (hn : n%2 = 1) (ht : t%2 = 1) (le : t ≤ n*(n+1)) :
    J(n | n*(n+1)+t) = J(n | t) ∧ J(n | n*(n+1)-t) = J(n | t) := by
  have h4 : n*(n+1)%4 = if n%4 = 3 then 0 else 2 := by
    rw [Nat.mul_mod]
    rcases Nat.odd_mod_four_iff.mp hn with eq|eq
    · rw [eq,show (n+1)%4 = 2 by omega]; decide
    rw [eq,show (n+1)%4 = 0 by omega]; decide
  have hm : n*(n+1)%2 = 0 := by split at h4 <;> omega
  have f := odd_transfer hn hm ht (dvd_mul_right n (n+1)) le
  by_cases h : n%4 = 3 <;> simpa [h4,h] using f

private lemma exceptional {u t : ℕ} (hu : u%2 = 1) (ht : t%2 = 1)
    (le : t ≤ 2*u*(2*u+1)) :
    let m := 2*u*(2*u+1)
    J((2*u:ℕ) | m+t) = J(-((2*u:ℕ):ℤ) | t) ∧
    J((2*u:ℕ) | m-t) = -J(-((2*u:ℕ):ℤ) | t) := by
  intro m
  have hm8 : m%8 = if u%4 = 3 then 2 else 6 := by
    unfold m
    rw [Nat.mul_mod]
    by_cases h : u%4 = 3
    · rw [if_pos h, show 2*u%8 = 6 by omega, show (2*u+1)%8 = 7 by omega]
    rw [if_neg h, show 2*u%8 = 2 by omega, show (2*u+1)%8 = 3 by omega]
  have hm : m%4 = 2 := by split at hm8 <;> omega
  have hd : u ∣ m := (dvd_mul_left u 2).trans (dvd_mul_right _ _)
  have he : m%2 = 0 := by omega
  obtain ⟨plus,minus⟩ := odd_transfer hu he ht hd le
  let s : ℤ := if u%4 = 3 ∧ m%4 = 2 then -1 else 1
  have ht' : Odd t := Nat.odd_iff.mpr ht
  have eq :
      J(2 | m+t)*s = ZMod.χ₄ t * J(2 | t) ∧
      J(2 | m-t)*s = -(ZMod.χ₄ t * J(2 | t)) := by
    change t ≤ m at le
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega : (m+t)%2 = 1)),
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega : (m-t)%2 = 1)),
      jacobiSym.at_two ht', ZMod.χ₄_nat_eq_if_mod_four]
    simp only [ZMod.χ₈_nat_eq_if_mod_eight, s,hm, and_true]
    split at hm8 <;> constructor <;> split_ifs <;> first | contradiction | omega
  rw [jacobiSym.neg _ ht', Nat.cast_mul, Nat.cast_ofNat,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, plus, minus]
  change J(2 | m+t)*(s*J(u | t)) = _ ∧ J(2 | m-t)*(s*J(u | t)) = _
  constructor
  · rw [← mul_assoc, eq.1, mul_assoc]
  · rw [← mul_assoc, eq.2, neg_mul, mul_assoc]

/-- Signed reflection identity for every odd offset. The larger denominators
need not be prime, coprime to n, or even distinct in residue class. -/
theorem reflect_offset {n t : ℕ} (hn : 0 < n) (ht : t%2 = 1) (le : t ≤ n*(n+1)) :
    let m := n*(n+1)
    let x := if n%4 = 2 then -(n:ℤ) else (n:ℤ)
    J(n | m+t) = J(x | t) ∧
    J(n | m-t) = if n%4 = 2 then -J(x | t) else J(x | t) := by
  dsimp only
  by_cases ho : n%2 = 1
  · rw [if_neg (by omega : ¬ n%4 = 2), if_neg (by omega : ¬ n%4 = 2)]
    exact odd_center ho ht le
  by_cases hh : n%4 = 2
  · rw [if_pos hh, if_pos hh]
    obtain ⟨u,hu⟩ := (show 2 ∣ n by omega)
    rw [hu] at le ⊢
    exact exceptional (by omega) ht le
  rw [if_neg hh,if_neg hh]
  obtain ⟨u,hu⟩ := (show 4 ∣ n by omega)
  let m := n*(n+1)
  have hd : 4*u ∣ m := by rw [← hu]; exact dvd_mul_right _ _
  have hm : m%4 = 0 := Nat.mod_eq_zero_of_dvd ((dvd_mul_right 4 u).trans hd)
  change t ≤ m at le
  change J(n | m+t) = J(n | t) ∧ J(n | m-t) = J(n | t)
  have e1 := two_scale (m+t) (by omega) u
  have e2 := two_scale (m-t) (by omega) u
  have e3 := two_scale t ht u
  rw [← hu] at e1 e2 e3
  rw [e1,e2,e3]
  exact four_fold (by omega) ht hd le

private theorem witness_iff (n : ℕ) :
    0 < a n ↔ ∃ p : ℕ, n^2 < p ∧ p < (n+1)^2 ∧ p.Prime ∧ p%2 = 1 ∧ J(n | p) = 1 := by
  unfold a
  constructor
  · intro h
    obtain ⟨p,hp,good⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hp
    split at good
    next H => exact ⟨p,lo,hi,H.1,H.1.eq_two_or_odd.resolve_left H.2.1,H.2.2⟩
    contradiction
  · rintro ⟨p,lo,hi,hp,odd,ok⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨p,mem_Ioo.mpr ⟨lo,hi⟩,by rw [if_pos ⟨hp,by omega,ok⟩]; decide⟩

private lemma sign {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (lt : n < p) :
    J(n | p) = 1 ∨ J(n | p) = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]
  exact ((hp.coprime_iff_not_dvd).mpr fun d => lt.not_ge (Nat.le_of_dvd hn d)).symm

/-- All character tests can be performed at the odd displacement,
including on the left of the centre. -/
theorem folded {n : ℕ} (hn : 0 < n) :
    let m := n*(n+1)
    let x := if n%4 = 2 then -(n:ℤ) else (n:ℤ)
    0 < a n ↔ ∃ t : ℕ, t%2 = 1 ∧ t ≤ n ∧
      (((m+t).Prime ∧ J(x | t) = 1) ∨
       (t < n ∧ (m-t).Prime ∧ J(x | t) = if n%4 = 2 then -1 else 1)) := by
  intro m x
  have em : m%2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self _)
  have eq : m = n^2+n := by unfold m; ring
  have eq' : (n+1)^2 = m+n+1 := by unfold m; ring
  rw [witness_iff]
  constructor
  · rintro ⟨p,lo,hi,hp,odd,hp'⟩
    rcases le_total m p with ge|le
    · let t := p-m
      have ht : t%2 = 1 := by omega
      refine ⟨t,ht,by omega,Or.inl ⟨by rwa [Nat.add_sub_of_le ge],?_⟩⟩
      have e : J(n | m+t) = J(x | t) := (reflect_offset hn ht (by omega)).1
      rwa [← e,Nat.add_sub_of_le ge]
    · let t := m-p
      have ht : t%2 = 1 := by omega
      refine ⟨t,ht,by omega,Or.inr ⟨by omega,by rwa [Nat.sub_sub_self le],?_⟩⟩
      have e : J(n | m-t) = if n%4 = 2 then -J(x | t) else J(x | t) :=
        (reflect_offset hn ht (by omega)).2
      rw [Nat.sub_sub_self le,hp'] at e
      split_ifs at * <;> omega
  · rintro ⟨t,ht,le,h⟩
    have facts := reflect_offset hn ht (by omega)
    change J(n | m+t) = J(x | t) ∧ J(n | m-t) =
      (if n%4 = 2 then -J(x | t) else J(x | t)) at facts
    rcases h with ⟨prime,ch⟩|⟨lt,prime,ch⟩
    · exact ⟨_,by omega,by omega,prime,by omega,facts.1.trans ch⟩
    · refine ⟨m-t,by omega,by omega,prime,by omega,?_⟩
      rw [facts.2,ch]
      split <;> norm_num

/-- Removing the square part of an offset preserves every nonzero sign. -/
private lemma remove_square (x : ℤ) {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (nonzero : J(x | k^2*d) ≠ 0) : J(x | k^2*d) = J(x | d) := by
  have eq : J(x | k^2*d) = J(x | k)^2 * J(x | d) := by
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hk.ne') hd.ne', jacobiSym.pow_right]
  have cop : x.gcd k = 1 := by
    by_contra h
    apply nonzero
    rw [eq, jacobiSym.eq_zero_iff.mpr ⟨hk.ne',h⟩]
    norm_num
  rw [eq, jacobiSym.sq_one cop,one_mul]

/-- The odd squarefree part alone determines the direction of a witness. -/
theorem squarefree_criterion {n : ℕ} (hn : 0 < n) :
    let m := n*(n+1)
    let x := if n%4 = 2 then -(n:ℤ) else (n:ℤ)
    0 < a n ↔ ∃ d k : ℕ, 0 < d ∧ Squarefree d ∧ 0 < k ∧
      (k^2*d)%2 = 1 ∧ k^2*d ≤ n ∧
      (((m+k^2*d).Prime ∧ J(x | d) = 1) ∨
       (k^2*d < n ∧ (m-k^2*d).Prime ∧ J(x | d) = if n%4 = 2 then -1 else 1)) := by
  intro m x
  have large : n^2+n = m := by unfold m; ring
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have nonzero (t : ℕ) (odd : t%2 = 1) (le : t ≤ n)
      (prime : (m+t).Prime ∨ (t<n ∧ (m-t).Prime)) : J(x | t) ≠ 0 := by
    have facts := reflect_offset hn odd (by omega)
    change J(n | m+t) = J(x | t) ∧ J(n | m-t) =
      (if n%4 = 2 then -J(x | t) else J(x | t)) at facts
    intro h
    rcases prime with p|⟨lt,p⟩
    · have h' := sign hn p (by omega)
      rw [facts.1,h] at h'
      omega
    · have h' := sign hn p (by omega)
      rw [facts.2,h] at h'
      simp at h'
  refine (folded hn).trans ?_
  constructor
  · rintro ⟨t,odd,le,h⟩
    obtain ⟨d,k,hd,hk,rfl,sf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < t)
    have nz := nonzero _ odd le (h.imp And.left (fun h => ⟨h.1,h.2.1⟩))
    exact ⟨d,k,hd,sf,hk,odd,le,by rw [← remove_square x hk hd nz]; exact h⟩
  · rintro ⟨d,k,hd,_,hk,odd,le,h⟩
    have nz := nonzero _ odd le (h.imp And.left (fun h => ⟨h.1,h.2.1⟩))
    rw [← remove_square x hk hd nz] at h
    exact ⟨_,odd,le,h⟩

/-- A symmetric prime pair always suffices in the sign-reversing case. -/
theorem symmetric_pair {n t : ℕ} (hn : 0 < n) (hn2 : n%4 = 2) (ht : t%2 = 1)
    (lt : t < n) (up : (n*(n+1)+t).Prime) (down : (n*(n+1)-t).Prime) :
    0 < a n := by
  have bn : n ≤ n*(n+1) := by nlinarith
  have e := (reflect_offset hn ht (lt.le.trans bn)).1
  have h := sign hn up (by omega)
  rw [e] at h
  apply (folded hn).mpr
  refine ⟨t,ht,lt.le,?_⟩
  rcases h with yes|no
  · exact Or.inl ⟨up,yes⟩
  · exact Or.inr ⟨lt,down,by simpa only [if_pos hn2] using no⟩

/-- Every prime at a positive odd square displacement above the centre
works. Below the centre it works in the sign-preserving class. -/
theorem square_offset {n k : ℕ} (hn : 0 < n) (hk : k^2%2 = 1) (le : k^2 ≤ n)
    (h : (n*(n+1)+k^2).Prime ∨
      (n%4 ≠ 2 ∧ k^2 < n ∧ (n*(n+1)-k^2).Prime)) : 0 < a n := by
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hk)
  apply (squarefree_criterion hn).mpr
  refine ⟨1,k,by decide,squarefree_one,kp,by simpa using hk,by simpa using le,?_⟩
  simp only [mul_one,jacobiSym.one_right]
  rcases h with up|⟨ne,lt,down⟩
  · exact Or.inl ⟨up,trivial⟩
  exact Or.inr ⟨lt,down,by rw [if_neg ne]⟩

/-- For the preserving class we can use either side of the centre.
The Jacobi test only involves the small squarefree kernel. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n%4 ≠ 2 →
    let m := n*(n+1)
    (∀ k : ℕ, k^2%2 = 1 → k^2 ≤ n →
      ¬ (m+k^2).Prime ∧ (k^2 < n → ¬ (m-k^2).Prime)) →
    ∃ d k : ℕ, 1 < d ∧ Squarefree d ∧ 0 < k ∧ (k^2*d)%2 = 1 ∧ k^2*d ≤ n ∧
      J(n | d) = 1 ∧ ((m+k^2*d).Prime ∨ (k^2*d < n ∧ (m-k^2*d).Prime))

/-- For the reversing class exclude symmetric prime pairs and upper
squares. A single sign at d determines which quadratic to test. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n%4 = 2 →
    let m := n*(n+1)
    (∀ k : ℕ, k^2%2 = 1 → k^2 ≤ n → ¬ (m+k^2).Prime) →
    (∀ t : ℕ, t%2 = 1 → t < n → (m+t).Prime → ¬ (m-t).Prime) →
    ∃ d k : ℕ, 1 < d ∧ Squarefree d ∧ 0 < k ∧ (k^2*d)%2 = 1 ∧ k^2*d < n ∧
      ((J(-(n:ℤ) | d) = 1 ∧ (m+k^2*d).Prime) ∨
       (J(-(n:ℤ) | d) = -1 ∧ (m-k^2*d).Prime))

theorem main : H1 → H2 → type_of% @OeisA185150.conjecture := by
  intro preserve reverse n hn
  let m := n*(n+1)
  by_cases hn2 : n%4 = 2
  · by_cases squares : ∀ k : ℕ, k^2%2 = 1 → k^2 ≤ n → ¬ (m+k^2).Prime
    · by_cases pairs : ∀ t : ℕ, t%2 = 1 → t < n → (m+t).Prime → ¬ (m-t).Prime
      · obtain ⟨d,k,hd,sf,hk,odd,lt,h⟩ := reverse n hn hn2 squares pairs
        apply (squarefree_criterion hn).mpr
        refine ⟨d,k,by omega,sf,hk,odd,lt.le,?_⟩
        simp only [if_pos hn2]
        rcases h with ⟨ch,p⟩|⟨ch,p⟩
        · exact Or.inl ⟨p,ch⟩
        exact Or.inr ⟨lt,p,ch⟩
      push Not at pairs
      obtain ⟨t,odd,lt,p,q⟩ := pairs
      exact symmetric_pair hn hn2 odd lt p q
    push Not at squares
    obtain ⟨k,odd,le,p⟩ := squares
    exact square_offset hn odd le (Or.inl p)
  by_cases squares : ∀ k : ℕ, k^2%2 = 1 → k^2 ≤ n →
      ¬ (m+k^2).Prime ∧ (k^2 < n → ¬ (m-k^2).Prime)
  · obtain ⟨d,k,hd,sf,hk,odd,le,ch,h⟩ := preserve n hn hn2 squares
    apply (squarefree_criterion hn).mpr
    refine ⟨d,k,by omega,sf,hk,odd,le,?_⟩
    simp only [if_neg hn2]
    rcases h with p|⟨lt,p⟩
    · exact Or.inl ⟨p,ch⟩
    exact Or.inr ⟨lt,p,ch⟩
  by_contra fail
  apply squares
  intro k odd le
  exact ⟨fun p => fail (square_offset hn odd le (Or.inl p)),
    fun lt p => fail (square_offset hn odd le (Or.inr ⟨hn2,lt,p⟩))⟩

theorem necessary (h : type_of% @OeisA185150.conjecture) : H1 ∧ H2 := by
  constructor
  · intro n hn hn2 m none
    obtain ⟨d,k,hd,sf,hk,odd,le,both⟩ := (squarefree_criterion hn).mp (h n hn)
    simp only [if_neg hn2] at both
    have big : 1 < d := by
      by_contra! hle
      have eq : d = 1 := by omega
      subst d
      simp only [mul_one] at both odd le
      obtain ⟨aa,bb⟩ := none k odd le
      rcases both with ⟨p,_⟩|⟨lt,p,_⟩
      · exact aa p
      exact bb lt p
    refine ⟨d,k,big,sf,hk,odd,le,?_⟩
    rcases both with ⟨p,ch⟩|⟨lt,p,ch⟩
    · exact ⟨ch,Or.inl p⟩
    exact ⟨ch,Or.inr ⟨lt,p⟩⟩
  · intro n hn hn2 m none _
    obtain ⟨d,k,hd,sf,hk,odd,le,both⟩ := (squarefree_criterion hn).mp (h n hn)
    simp only [if_pos hn2] at both
    have big : 1 < d := by
      by_contra! hle
      have eq : d = 1 := by omega
      subst d
      simp only [mul_one] at both odd le
      rcases both with ⟨p,_⟩|⟨_,_,ch⟩
      · exact none k odd le p
      norm_num [jacobiSym.one_right] at ch
    refine ⟨d,k,big,sf,hk,odd,by omega,?_⟩
    rcases both with ⟨p,ch⟩|⟨_,p,ch⟩
    · exact Or.inl ⟨ch,p⟩
    exact Or.inr ⟨ch,p⟩

end OMA.R_OeisA185150_conjecture_R2
