import OMAReductions.R_mo_316921_R1_H2_R1

-- Reduction mo-316921.R1.H2.R1.H1.R1 of step mo-316921.R1.H2.R1.H1
-- Credit: @ksepehr

namespace OMA.R_mo_316921_R1_H2_R1_H1_R1


/-! Single outlier in Sun's distinct powers problem, after the collision
reduction of Deldor14. The main point is that **all composite orders**
of the common power are eliminated. If its order is greater than n²,
reversing the exponents and exchanging at most two neighboring regular
rows works. No distribution or size assumption on the exceptional
element is needed for this argument. When p = n+2, a different alignment
by the single missing exponent suffices.

This leaves a modular matching test on just four integers n,p,r,d.
The denominators are the first n positive integers, with r+1 replaced
by d. An ordering works when the ratios of assigned numbers to their
denominators are distinct. We need test only genuine reverse collisions.
H1 concerns the dense range, where the missing interval is shorter than
the original. In H2 the initial interval occupies less than half the
nonzero residues, and all single switches have been ruled out as well.
The extra premise in H2 lets one use an exchange argument or an arbitrary
permutation. There is no hypothesis that a particular greedy algorithm
always succeeds.
-/

open Equiv

def H1 : Prop := ∀ n p : ℕ, 7 ≤ n → p.Prime → n+2 < p → p ≤ 2*n →
  ∀ (r : Fin n) (d : ℕ), n < d → d < p →
  (∃ j : Fin n, j ≠ r ∧ (n-j.val)*d ≡ (n-r.val)*(j.val+1) [MOD p]) →
  let D := fun i : Fin n => if i = r then d else i.val+1
  ∃ t : Equiv.Perm (Fin n), ∀ i j, ((t i).val+1)*D j ≡ ((t j).val+1)*D i [MOD p] → i=j

def H2 : Prop := ∀ n p : ℕ, 7 ≤ n → p.Prime → 2*n < p → p ≤ n^2 →
  ∀ (r : Fin n) (d : ℕ), n < d → d < p →
  (∃ j : Fin n, j ≠ r ∧ (n-j.val)*d ≡ (n-r.val)*(j.val+1) [MOD p]) →
  let D := fun i : Fin n => if i = r then d else i.val+1
  (∀ a b : Fin n, ∃ i j : Fin n, i ≠ j ∧
    (n-(swap a b i).val)*D j ≡ (n-(swap a b j).val)*D i [MOD p]) →
  ∃ t : Equiv.Perm (Fin n), ∀ i j, ((t i).val+1)*D j ≡ ((t j).val+1)*D i [MOD p] → i=j

section
variable {G : Type} [Group G] {n : ℕ}

/-- Two regular rows collide only at matching cross products when the
order is larger than the square of the number of rows. -/
lemma cross {x y g : G} {i j a b : Fin n} (large : n^2 < orderOf g)
    (hx : x^(i.val+1) = g) (hy : y^(j.val+1) = g)
    (same : x^(a.val+1) = y^(b.val+1)) :
    (a.val+1)*(j.val+1) = (b.val+1)*(i.val+1) := by
  have bound (p q : Fin n) : (p.val+1)*(q.val+1) < orderOf g := by
    rw [sq] at large
    exact lt_of_le_of_lt (Nat.mul_le_mul p.isLt q.isLt) large
  apply pow_injOn_Iio_orderOf (x := g) (bound a j) (bound b i)
  calc
    g ^ ((a.val+1)*(j.val+1)) = (x^(a.val+1))^((i.val+1)*(j.val+1)) := by
      rw [← hx,← pow_mul,← pow_mul]; congr 1; ring
    _ = (y^(b.val+1))^((j.val+1)*(i.val+1)) := by rw [same,mul_comm (i.val+1)]
    _ = g ^ ((b.val+1)*(i.val+1)) := by
      rw [← hy,← pow_mul,← pow_mul]; congr 1; ring

lemma separated {i j a b : Fin n} (h : i < j) (le : b ≤ a) :
    (a.val+1)*(j.val+1) ≠ (b.val+1)*(i.val+1) := by
  exact ne_of_gt (Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_succ le)
    (Nat.succ_lt_succ h) (by omega))

lemma reversed {i j : Fin n}
    (e : (i.rev.val+1)*(j.val+1) = (j.rev.val+1)*(i.val+1)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (separated h (by simp only [Fin.le_def,Fin.val_rev]; omega) e).elim
  · exact h
  · exact (separated h (by simp only [Fin.le_def,Fin.val_rev]; omega) e.symm).elim

/-- Choose an adjacent row from the ordered list with r removed.
Complementary positions cannot be used together. -/
lemma neighbor (hn : 7 ≤ n) {r j : Fin n} (_hr : j ≠ r) :
    ∃ k : Fin n, k ≠ r ∧ k ≠ j ∧ k.val+j.val+1 ≠ n ∧
      ∀ i : Fin n, i ≠ r → (j < i → i < k → False) ∧ (k < i → i < j → False) := by

  suffices ∃ k : ℕ, k<n ∧ k≠r.val ∧ k≠j.val ∧ k+j.val+1≠n ∧
      ∀ i : ℕ, i≠r.val → (j.val < i → i < k → False) ∧ (k < i → i < j.val → False) by
    obtain ⟨k,hk,hr',hj,sum,gap⟩ := this
    exact ⟨⟨k,hk⟩, fun h => hr' (congrArg Fin.val h),
      fun h => hj (congrArg Fin.val h),sum,fun i hi =>
        gap i.val (fun h => hi (Fin.ext h))⟩
  by_cases hp : j.val+1<n ∧ j.val+1≠r.val ∧ j.val+1+j.val+1≠n
  · refine ⟨j.val+1, hp.1, hp.2.1, by omega, hp.2.2, ?_⟩
    intro i hi
    omega
  by_cases hm : 0<j.val ∧ j.val-1 ≠ r.val ∧ j.val-1+j.val+1≠n
  · refine ⟨j.val-1, by omega, hm.2.1, by omega, hm.2.2, ?_⟩
    intro i hi
    omega
  by_cases hb : j.val+1=r.val
  · refine ⟨j.val+2, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi
    omega
  · refine ⟨j.val-2, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi
    omega

lemma moved {j k : Fin n} (hk : k ≠ j) (hs : k.val+j.val+1 ≠ n)
    (e : (k.rev.val+1)*(k.val+1) = (j.rev.val+1)*(j.val+1)) : False := by
  have a : k.rev.val+1+k.val=n := by rw [Fin.val_rev]; omega
  have b : j.rev.val+1+j.val=n := by rw [Fin.val_rev]; omega
  have z : ((k.val:ℤ)-j.val)*((k.val:ℤ)+j.val+1-n) = 0 := by
    zify at e a b
    linear_combination -e+((k.val:ℤ)+1)*a-((j.val:ℤ)+1)*b
  rcases mul_eq_zero.mp z with l|l <;> omega


lemma afterward {r j k i l : Fin n} (hk : k ≠ j) (hs : k.val+j.val+1 ≠ n)
    (gap : ∀ u : Fin n, u ≠ r → (j < u → u < k → False) ∧ (k < u → u < j → False))
    (hi : i ≠ r) (hl : l ≠ r) (h : i < l)
    (e : ((swap j k i).rev.val+1)*(l.val+1) =
      ((swap j k l).rev.val+1)*(i.val+1)) : False := by
  by_cases hinv : swap j k i ≤ swap j k l
  · exact separated h (by simp only [Fin.le_def,Fin.val_rev]; omega) e
  have outside (u : Fin n) (hu : u ≠ r) :
      (u ≤ j ∨ k ≤ u) ∧ (u ≤ k ∨ j ≤ u) := by
    constructor
    · by_cases h' : u ≤ j
      · exact Or.inl h'
      · exact Or.inr (le_of_not_gt ((gap u hu).1 (lt_of_not_ge h')))
    · by_cases h' : u ≤ k
      · exact Or.inl h'
      · exact Or.inr (le_of_not_gt ((gap u hu).2 (lt_of_not_ge h')))
  have gi := outside i hi
  have gl := outside l hl
  have hp : i = j ∧ l = k ∨ i = k ∧ l = j := by
    simp only [Equiv.swap_apply_def] at hinv
    split_ifs at hinv <;> omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [swap_apply_left,swap_apply_right] at e
    exact moved hk hs e
  · rw [swap_apply_right,swap_apply_left] at e
    exact moved hk hs e.symm

lemma avoid {j k i : Fin n} (hk : k ≠ j)
    (e : ((swap j k i).rev.val+1)*(j.val+1) =
      (j.rev.val+1)*(i.val+1)) : False := by
  by_cases hj : i = j
  · subst i
    rw [swap_apply_left] at e
    have h := Nat.eq_of_mul_eq_mul_right (by omega : 0 < j.val+1) e
    rw [Fin.val_rev,Fin.val_rev] at h
    omega
  by_cases hi : i = k
  · subst i
    rw [swap_apply_right] at e
    have h := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j.rev.val+1) e
    omega
  rw [swap_apply_of_ne_of_ne hj hi] at e
  exact hj (reversed e)


/-- No assumption on the exceptional row itself. If the common power
has order greater than n², at most one transposition is needed. -/
theorem large_order (hn : 7 ≤ n) (v : Fin n → G) (g : G) (r : Fin n)
    (large : n^2 < orderOf g) (reg : ∀ i, i≠r → v i^(i.val+1) = g) :
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i^((t i).val+1)) := by
  by_cases hit : ∃ j, j ≠ r ∧ v j^(j.rev.val+1) = v r^(r.rev.val+1)
  · obtain ⟨j,hj,old⟩ := hit
    obtain ⟨k,kr,kj,sum,gap⟩ := neighbor hn hj
    let t := (swap j k).trans Fin.revPerm
    have fixed : t r = r.rev := by
      change (swap j k r).rev = _
      rw [swap_apply_of_ne_of_ne hj.symm kr.symm]
    have clear (i : Fin n) (hi : i ≠ r) :
        v i^((t i).val+1) ≠ v r^((t r).val+1) := by
      rw [fixed, ← old]
      intro col
      exact avoid (i:=i) kj (cross (a:=t i) (b:=j.rev) large (reg i hi) (reg j hj) col)
    refine ⟨t,?_⟩
    intro i l col
    by_cases hi : i=r
    · subst i
      by_contra ne
      exact clear l (Ne.symm ne) col.symm
    by_cases hl : l=r
    · subst l
      exact (clear i hi col).elim
    have c := cross (a:=t i) (b:=t l) large (reg i hi) (reg l hl) col
    rcases lt_trichotomy i l with h|h|h
    · exact (afterward kj sum gap hi hl h c).elim
    · exact h
    · exact (afterward kj sum gap hl hi h c.symm).elim
  · refine ⟨Fin.revPerm,?_⟩
    intro i l col
    by_cases hi : i=r
    · subst i
      by_contra ne
      exact hit ⟨l,Ne.symm ne,col.symm⟩
    by_cases hl : l=r
    · subst l
      exact (hit ⟨i,hi,col⟩).elim
    exact reversed (cross (a:=i.rev) (b:=l.rev) large (reg i hi) (reg l hl) col)
end

section
variable {G : Type} [Group G] [Fintype G] {n p : ℕ}

lemma exponent {x g : G} (hp : p.Prime) (h : orderOf g = p)
    (hx : x ∈ Subgroup.zpowers g) (ne : x ≠ 1) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧ x^d = g := by
  obtain ⟨q,rfl⟩ := (Submonoid.mem_powers_iff x g).mp (mem_powers_iff_mem_zpowers.mpr hx)
  have cop : Nat.Coprime q p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← h,orderOf_dvd_iff_pow_eq_one]
    exact ne
  obtain ⟨d,hd,hqd⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hp.one_lt
  refine ⟨d,?_,hd,?_⟩
  · by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hqd
  · rw [← pow_mul, ← pow_mod_orderOf, h, hqd,pow_one]

lemma missing_value (hp : p.Prime) (R b : ℕ)
    (low : 0 < R) (high : R < p) (pos : 0 < b) (top : b < p) (miss : b ≠ R) :
    ∃ k : ℕ, 1 < k ∧ k < p ∧ R*k ≡ b [MOD p] := by
  have cop : Nat.Coprime R p :=
    Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr (fun h => high.not_ge (Nat.le_of_dvd low h)))
  obtain ⟨k,lt,hk⟩ := Nat.exists_mul_mod_eq_of_coprime b cop hp.ne_zero
  refine ⟨k,?_,lt,hk⟩
  rw [Nat.mod_eq_of_lt top] at hk
  by_contra! h
  interval_cases k <;> simp [Nat.mod_eq_of_lt high] at hk <;> omega

/-- The active subgroup has just one nonidentity element outside the n
rows. Choose exponents t so that all v_i^(t_i+1) coincide. -/
lemma nearly_full (small : n+1 < (Fintype.card G).minFac) (hp : p.Prime)
    (size : p = n+2) (v : Fin n → G) (inj : Function.Injective v) (g : G)
    (ord : orderOf g = p) (R : ℕ) (low : 0 < R) (limit : R ≤ n)
    (ex : ∀ i, ∃ d : ℕ, 0 < d ∧ d < p ∧ d ≠ R ∧ v i^d = g) :
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i^((t i).val+1)) := by
  have cop (a : ℕ) (ha : 0 < a) (hb : a ≤ n+1) : (Nat.card G).Coprime a := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.coprime_of_lt_minFac ha.ne' (hb.trans_lt small)
  have hit (i : Fin n) : ∃ t : Fin n, v i^(R*(t.val+1+1)) = g := by
    obtain ⟨d,hd,lt,miss,h⟩ := ex i
    obtain ⟨k,hk,top,mod⟩ := missing_value hp R d low (by omega) hd lt miss
    have div : orderOf (v i) ∣ p := by
      have pi : v i^p=1 := by
        apply (cop d hd (by omega)).pow_left_bijective.injective
        change (v i ^ p) ^ d = 1 ^ d
        rw [← pow_mul,mul_comm, pow_mul,h,← ord,pow_orderOf_eq_one,one_pow]
      exact orderOf_dvd_of_pow_eq_one pi
    refine ⟨⟨k-2,by omega⟩,?_⟩
    change v i^(R*(k-2+1+1))=g
    rw [show k-2+1+1 = k by omega]
    exact (pow_eq_pow_iff_modEq.mpr (mod.of_dvd div)).trans h
  choose t ht using hit
  have common (i : Fin n) : (v i^((t i).val + 1) * v i)^R = g := by
    rw [← pow_succ,← pow_mul,mul_comm]
    exact ht i
  have ti : Function.Injective t := by
    intro i j eq
    apply inj
    apply (cop R low (by omega)).pow_left_bijective.injective
    apply (cop ((t j).val+1+1) (by omega) (by have := (t j).isLt; omega)).pow_left_bijective.injective
    change (v i^R)^((t j).val+1+1) = (v j^R)^((t j).val+1+1)
    rw [← pow_mul,← pow_mul,ht j, ← eq, ht i]
  refine ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp ti), ?_⟩
  intro i j eq
  change v i^((t i).val+1)=v j^((t j).val+1) at eq
  have same := (common i).trans (common j).symm
  rw [eq] at same
  exact inj (mul_left_cancel ((cop R low (by omega)).pow_left_bijective.injective same))
end

section
variable {G : Type} [Group G] {n p : ℕ}

lemma admissible {v : Fin n → G} {g : G} (D : Fin n → ℕ)
    (ord : orderOf g = p) (eq : ∀ i, v i ^ D i = g)
    (t : Equiv.Perm (Fin n))
    (ok : ∀ i j, ((t i).val+1)*D j ≡ ((t j).val+1)*D i [MOD p] → i=j) :
    Function.Injective (fun i => v i ^ ((t i).val+1)) := by
  intro i j col
  change v i^((t i).val+1) = v j^((t j).val+1) at col
  apply ok
  rw [← ord, ← pow_eq_pow_iff_modEq (x:=g)]
  calc
    g ^ (((t i).val+1)*D j) = (v i^((t i).val+1))^(D i*D j) := by
      rw [← eq i,← pow_mul,← pow_mul]; congr 1; ring
    _ = (v j^((t j).val+1))^(D j*D i) := by rw [col,mul_comm (D i)]
    _ = g ^ (((t j).val+1)*D i) := by
      rw [← eq j,← pow_mul,← pow_mul]; congr 1; ring

lemma rev_eq (i : Fin n) : i.rev.val+1 = n-i.val := by
  rw [Fin.val_rev]
  omega

lemma short_order [Fintype G] (h1 : H1) (h2 : H2) (hn : 7 ≤ n)
    (small : n+1 < (Fintype.card G).minFac)
    {g : G} (hp : p.Prime) (ord : orderOf g = p) (lower : n+1 < p) (upper : p ≤ n^2)
    (v : Fin n → G) (inj : Function.Injective v) (r : Fin n)
    (reg : ∀ i, i≠r → v i^(i.val+1) = g)
    (bad : v r^(r.val+1) ≠ g) (mem : v r ∈ Subgroup.zpowers g) :
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i^((t i).val+1)) := by
  have cop (k : ℕ) (pos : 0 < k) (le : k ≤ n+1) :
      Function.Injective (fun x : G => x^k) := by
    have h := Nat.coprime_of_lt_minFac pos.ne' (le.trans_lt small)
    rw [← Nat.card_eq_fintype_card] at h
    exact h.pow_left_bijective.injective
  by_cases hit : ∃ j, j ≠ r ∧ v j^(j.rev.val+1) = v r^(r.rev.val+1)
  case neg =>
    refine ⟨Fin.revPerm,?_⟩
    intro i j eq
    change v i^(i.rev.val+1) = v j^(j.rev.val+1) at eq
    by_cases hi : i=r
    · subst i
      by_contra h
      exact hit ⟨j,Ne.symm h,eq.symm⟩
    by_cases hj : j=r
    · subst j
      exact (hit ⟨i,hi,eq⟩).elim
    apply inj
    apply cop (n+1) (by omega) le_rfl
    have pull (k : Fin n) (h : k≠r) : v k^(n+1) = v k^(k.rev.val+1)*g := by
      rw [← reg k h,← pow_add,rev_eq,show n-k.val+(k.val+1)=n+1 by omega]
    exact (pull i hi).trans ((congrArg (· * g) eq).trans (pull j hj).symm)
  obtain ⟨j,hj,col⟩ := hit
  have ne : v r ≠ 1 := by
    intro one
    rw [one,one_pow] at col
    apply hj
    apply inj
    rw [one]
    apply cop (j.rev.val+1) (by omega) (by have := j.rev.isLt; omega)
    exact col.trans (one_pow (j.rev.val+1)).symm
  obtain ⟨d,pos,lt,hd⟩ := exponent hp ord mem ne
  have big : n < d := by
    by_contra! le
    let i : Fin n := ⟨d-1,by omega⟩
    have val : i.val+1=d := by dsimp [i];omega
    have diff : i≠r := fun h => bad (by rw [← h,val,h];exact hd)
    apply diff
    apply inj
    apply cop d pos (by omega)
    change v i^d = v r^d
    exact ((congrArg (v i ^ ·) val.symm).trans (reg i diff)).trans hd.symm
  let D : Fin n → ℕ := fun i => if i=r then d else i.val+1
  have ok : ∀ i, v i ^ D i = g := by
    intro i
    by_cases hi : i=r
    · subst i
      simpa [D] using hd
    · simpa [D,hi] using reg i hi
  by_cases close : p=n+2
  · apply nearly_full small hp close v inj g ord (r.val+1) (by omega) (by omega)
    intro i
    refine ⟨D i,?_,?_,?_,ok i⟩ <;> dsimp [D] <;> split <;> omega
  have fail : ∃ j : Fin n, j ≠ r ∧ (n-j.val)*d ≡ (n-r.val)*(j.val+1) [MOD p] := by
    refine ⟨j,hj,?_⟩
    rw [← ord, ← pow_eq_pow_iff_modEq (x:=g), ← rev_eq, ← rev_eq]
    calc
      _ = (v j^(j.rev.val+1))^((j.val+1)*d) := by
        rw [← reg j hj,← pow_mul,← pow_mul];congr 1;ring
      _ = (v r^(r.rev.val+1))^(d*(j.val+1)) := by rw [col,mul_comm (j.val+1)]
      _ = _ := by rw [← hd,← pow_mul,← pow_mul];congr 1;ring
  by_cases dense : p ≤ 2*n
  · obtain ⟨t,ht⟩ := h1 n p hn hp (by omega) dense r d big lt fail
    exact ⟨t,admissible D ord ok t ht⟩
  by_cases blocked : ∀ a b : Fin n, ∃ i j : Fin n, i ≠ j ∧
      (n-(swap a b i).val)*D j ≡ (n-(swap a b j).val)*D i [MOD p]
  · obtain ⟨t,ht⟩ := h2 n p hn hp (by omega) upper r d big lt fail blocked
    exact ⟨t,admissible D ord ok t ht⟩
  · push Not at blocked
    obtain ⟨a,b,clear⟩ := blocked
    let t := (swap a b).trans Fin.revPerm
    refine ⟨t,admissible D ord ok t ?_⟩
    intro i l h
    by_contra ne
    apply clear i l ne
    rw [← rev_eq,← rev_eq]
    exact h
end

lemma ordered {G : Type} [Group G] [Fintype G] {n : ℕ} (h1 : H1) (h2 : H2)
    (hn : 7 ≤ n) (small : n+1 < (Fintype.card G).minFac)
    (v : Fin n → G) (inj : Function.Injective v) (r : Fin n) (g : G)
    (reg : ∀ i, i≠r → v i^(i.val+1) = g)
    (bad : v r^(r.val+1) ≠ g) (mem : v r ∈ Subgroup.zpowers g) :
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i^((t i).val+1)) := by
  by_cases big : n^2 < orderOf g
  · exact large_order hn v g r big reg
  have ne : g ≠ 1 := by
    intro he
    obtain ⟨q,hq⟩ := (Submonoid.mem_powers_iff (v r) g).mp (mem_powers_iff_mem_zpowers.mpr mem)
    exact bad (by rw [← hq,he,one_pow,one_pow])
  have hp : 0 < orderOf g := orderOf_pos g
  have two : 2 ≤ orderOf g := by
    have h := mt orderOf_eq_one_iff.mp ne
    omega
  have lo := small.trans_le (Nat.minFac_le_of_dvd two (orderOf_dvd_card (x:=g)))
  have prime : (orderOf g).Prime := by
    by_contra np
    have b := Nat.minFac_prime (show orderOf g ≠ 1 by omega)
    have lt := small.trans_le (Nat.minFac_le_of_dvd b.two_le
      (dvd_trans (Nat.minFac_dvd (orderOf g)) (orderOf_dvd_card (x:=g))))
    have l : n^2 < (orderOf g).minFac^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact big (l.trans_le (Nat.minFac_sq_le_self hp np))
  exact short_order h1 h2 hn small prime rfl lo (not_lt.mp big) v inj r reg bad mem

theorem main : H1 → H2 → OMA.R_mo_316921_R1_H2_R1.H1 := by
  intro h1 h2 G _ _ _ _ A hn small _ _ n v
  have vi : Function.Injective v := by
    intro i j eq
    exact (Finset.equivFin A).symm.injective (Subtype.ext eq)
  intro s r g reg bad mem
  let u := fun i => v (s.symm i)
  have hr : ∀ i, i≠s r → u i^(i.val+1) = g := by
    intro i hi
    have bi := reg (s.symm i) (fun h => hi (by rw [← h,s.apply_symm_apply]))
    rw [s.apply_symm_apply] at bi
    exact bi
  have ur : u (s r) = v r := by dsimp [u];rw [s.symm_apply_apply]
  obtain ⟨t,ti⟩ := ordered h1 h2 hn small u (vi.comp s.symm.injective) (s r) g hr
    (by rw [ur];exact bad) (by rw [ur];exact mem)
  refine ⟨s.trans t,?_⟩
  intro i j eq
  apply s.injective
  apply ti
  change v (s.symm (s i)) ^ ((t (s i)).val + 1) = v (s.symm (s j)) ^ ((t (s j)).val+1)
  rw [s.symm_apply_apply,s.symm_apply_apply]
  exact eq

end OMA.R_mo_316921_R1_H2_R1_H1_R1
