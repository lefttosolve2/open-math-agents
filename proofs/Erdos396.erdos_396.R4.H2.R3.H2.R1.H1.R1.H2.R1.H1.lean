import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1

/- Adapted from the progression digit count and factorial estimate in the
Erdos396 reductions. The two-thirds digit bound includes every prime. -/
open Finset
open scoped Classical BigOperators

private theorem digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

private theorem digits :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ {p n r : ℕ} (hn : nocarry p n),
  2*((n / p^(r+1)) % p) < p := by
  intro nocarry p n r hn
  have h := hn (r+2) (by omega)
  have e := Nat.mod_mul (x := n) (a := p^(r+1)) (b := p)
  rw [show p^(r+2) = p^(r+1)*p by ring] at h
  rw [e] at h
  by_contra! bad
  have t := Nat.mul_le_mul_left (p^(r+1)) bad
  rw [two_mul, Nat.mul_add] at t
  exact (not_le_of_gt h) (t.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)))

private theorem progressive_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p s : ℕ) (hp : p.Prime) (hc : p.Coprime A),
  ((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card ≤
        ((p+1)/2)^s * (X/p^(s+1)+1) := by
  intro nocarry X A D i p s hp hc
  classical
  let q := p^(s+1)
  have hq : 0 < q := pow_pos hp.pos _
  let Box := (range q).filter fun c => c%p=i ∧ ∀ r ∈ range s, 2*((c/p^(r+1))%p)<p
  have hb : Box.card ≤ ((p+1)/2)^s := box_card p i hp.pos s
  trans (Box ×ˢ range (X/q+1)).card
  · apply card_le_card_of_injOn (fun u => ((A*u+D)%q,u/q))
    · intro u hu
      obtain ⟨hlt,hres,hn⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_,?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hlt).le))⟩
      · exact (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : s+1 ≠ 0))).trans hres
      · intro r hr
        rw [show q=p^(s+1) by rfl, digit_mod p _ s (r+1) (by simpa using mem_range.mp hr)]
        exact digits hn
    · intro u _ v _ he
      have hr : A*u+D ≡ A*v+D [MOD q] := congrArg Prod.fst he
      have ht : u/q = v/q := congrArg Prod.snd he
      have ha : A*u ≡ A*v [MOD q] := Nat.ModEq.add_right_cancel' D hr
      have hres := Nat.ModEq.cancel_left_of_coprime (hc.pow_left (s+1)) ha
      have hu := Nat.mod_add_div u q
      have hv := Nat.mod_add_div v q
      change u%q = v%q at hres
      rw [hres,ht] at hu
      exact hu.symm.trans hv
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hb

private theorem factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 1 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 1 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

private theorem progression_shell_term :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p j : ℕ) (hp : p.Prime) (hb : 1 < p)
      (cop : p.Coprime A) (hj : 2 ≤ j) (hc : p^j ≤ X),
  (((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card : ℝ) ≤
        (2*(X:ℝ)/p)*(2/3:ℝ)^(j-1) := by
  intro nocarry X A D i p j hp hb cop hj hc
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat := progressive_bound X A D i p s hp cop
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have hbaseN : 3*((p+1)/2) ≤ 2*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (2/3:ℝ)*p := by
    have : (3:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 2*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((2/3:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((2/3:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((2/3:ℝ)^s / p) := by gcongr
    _ = _ := by ring

private theorem progression_tail_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let progressionTail (X h A D i : ℕ) := (range X).filter fun u => ∃ p : ℕ,
    p.Prime ∧ 1 < p ∧ p^h ≤ X ∧ p.Coprime A ∧ (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let M : ℕ := 2431 * Nat.factorial 18
  ∀ (X h A D i : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h),
  ((progressionTail X h A D i).card : ℝ) ≤ (24:ℝ)*X*(2/3:ℝ)^(h-1) := by
  intro nocarry progressionTail M X h A D i hX hh
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 1 < p ∧ Nat.log p X = j ∧ p.Coprime A
  let M := fun p => (range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : progressionTail X h A D i ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,cop,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega,cop⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 2/3
  have ps (j : ℕ) (hj : 2 ≤ j) : ∑ p ∈ P j, (1:ℝ)/(p:ℝ) ≤ 4 := by
    apply le_trans _ (prime_shell X j hX hj)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,pr,b,hlog,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,pr,b,hlog⟩
    · intro p _ _
      positivity
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he,cop⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := progression_shell_term X A D i p j hp hb cop hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (ps j hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((progressionTail X h A D i).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro D
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (24 * (D + 1 : ℝ)) by positivity)
    (by norm_num : (2/3 : ℝ) < 1)
  let k := s + 2
  refine ⟨k, by dsimp [k]; omega, 2, fun N hN => ?_⟩
  let E := (range N).filter fun m => ∃ p : ℕ, p.Prime ∧ 1 < p ∧ p^k ≤ N ∧
    p.Coprime 1 ∧ m%p=0 ∧ ∀ a : ℕ, 2 ≤ a → m%p^a + m%p^a < p^a
  have bound := progression_tail_bound N k 1 0 0 hN (by dsimp [k]; omega)
  have he : (E.card : ℝ) ≤ 24*N*(2/3:ℝ)^(k-1) := by simpa [E] using bound
  have hpow : (2/3:ℝ)^(k-1) ≤ (2/3:ℝ)^s :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k]; omega)
  have coeff := (lt_div_iff₀ (by positivity : (0:ℝ) < 24*(D+1))).mp (hpow.trans_lt hs)
  refine ⟨E, ?_, ?_⟩
  · have c : (D:ℝ) * (24*(2/3:ℝ)^(k-1)) ≤ 1 := by
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (k-1)]
    exact_mod_cast (show (D:ℝ)*E.card ≤ N by
      nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D),
        mul_le_mul_of_nonneg_right c (Nat.cast_nonneg N)])
  · intro m hm hout p hp hk hd
    by_contra! hn
    apply hout
    refine mem_filter.mpr ⟨mem_range.mpr hm,p,hp,hp.one_lt,hk,by simp,Nat.mod_eq_zero_of_dvd hd,?_⟩
    intro a ha
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨q,rfl⟩ := hd
    have h := hn t
    simp [hp.pos] at h
    rw [pow_succ', Nat.mul_mod_mul_left]
    nlinarith only [Nat.mul_lt_mul_of_pos_left h hp.pos]
