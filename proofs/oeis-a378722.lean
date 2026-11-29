import OMAStatements.S_oeis_a378722

-- Problem: oeis-a378722
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a378722.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A378722

open OMA.S_oeis_a378722

theorem first_value : a 0 = 1 := rfl

theorem hist_succ (n : ℕ) : history (n+1) = a (n+1) :: history n := rfl

theorem hist_mem (n y : ℕ) : y ∈ history n ↔ ∃ i ≤ n, a i = y := by
  induction n with
  | zero => simp [history, first_value, eq_comm]
  | succ n ih =>
    rw [hist_succ, List.mem_cons, ih]
    constructor
    · rintro (e | ⟨i, hi, e⟩)
      · exact ⟨n+1, le_rfl, e.symm⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      by_cases h : i ≤ n
      · exact Or.inr ⟨i, h, e⟩
      · have : i = n+1 := by omega
        exact Or.inl (this ▸ e.symm)

theorem mod_sq (x : ℕ) : Squarefree (modulus x) :=
  UniqueFactorizationMonoid.squarefree_radical

theorem mod_pos (x : ℕ) : 0 < modulus x := Nat.radical_pos _

theorem mod_dvd (x : ℕ) : modulus x ∣ x :=
  dvd_trans UniqueFactorizationMonoid.radical_dvd_self (Nat.div_dvd_of_dvd (Nat.minFac_dvd x))

theorem bound_list (l : List ℕ) {y : ℕ} (hy : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    rcases List.mem_cons.mp hy with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem greedy_spec (n : ℕ) :
    0 < a (n+1) ∧ modulus (a n) ∣ a (n+1) ∧ a (n+1) ∉ history n := by
  let d := modulus (a n)
  let b := (history n).foldr max 0
  have hd : 0 < d := mod_pos _
  have hb : b < d * (b+1) :=
    lt_of_lt_of_le (Nat.lt_succ_self b) (by simpa using Nat.mul_le_mul_right (b+1) hd)
  apply Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ d ∣ y ∧ y ∉ history n})
  exact ⟨d*(b+1), by omega, dvd_mul_right _ _, fun h => (not_le.mpr hb) (bound_list _ h)⟩

theorem term_pos (n : ℕ) : 0 < a n := by
  cases n with
  | zero => decide
  | succ n => exact (greedy_spec n).1

theorem next_dvd (n : ℕ) : modulus (a n) ∣ a (n+1) := (greedy_spec n).2.1

theorem next_le (n y : ℕ) (hy : 0 < y) (hd : modulus (a n) ∣ y)
    (hf : ∀ k, k ≤ n → a k ≠ y) : a (n+1) ≤ y := by
  apply Nat.sInf_le (s := {u : ℕ | 0 < u ∧ modulus (a n) ∣ u ∧ u ∉ history n})
  refine ⟨hy, hd, ?_⟩
  intro h
  obtain ⟨k,hk,e⟩ := (hist_mem n y).mp h
  exact hf k hk e

theorem ordered_distinct {i j : ℕ} (h : i < j) : a i ≠ a j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro e
  exact (greedy_spec n).2.2 ((hist_mem n _).mpr ⟨i, by omega, e⟩)

theorem term_inj : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (ordered_distinct h e).elim
  · exact h
  · exact (ordered_distinct h e.symm).elim

theorem mod_prime {p : ℕ} (hp : p.Prime) : modulus p = 1 := by
  simp [modulus, hp.minFac_eq, Nat.div_self hp.pos]

theorem second_value : a 1 = 2 := by
  have hmod : modulus (a 0) = 1 := by simp [first_value, modulus]
  have hle := next_le 0 2 (by decide) (by simp [hmod]) (by
    intro k hk
    have : k = 0 := by omega
    simp [this, first_value])
  change a 1 ≤ 2 at hle
  have hne := ordered_distinct (by decide : 0 < 1)
  rw [first_value] at hne
  have hp := term_pos 1
  omega

theorem late_large (b : ℕ) : ∃ K, ∀ n, K < n → b < a n := by
  induction b with
  | zero => exact ⟨0, fun n _ => term_pos n⟩
  | succ b ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hx : ∃ i, a i = b+1
    · obtain ⟨i,hi⟩ := hx
      refine ⟨max K i, ?_⟩
      intro n hn
      have hb := hK n (lt_of_le_of_lt (le_max_left _ _) hn)
      have hne : a n ≠ b+1 := by
        intro e
        have := term_inj (e.trans hi.symm)
        have := le_max_right K i
        omega
      omega
    · exact ⟨K, fun n hn => by
        have := hK n hn
        have hne : a n ≠ b+1 := fun e => hx ⟨n,e⟩
        omega⟩

def Seen (p : ℕ) : Prop := ∃ i, p ∣ a i

theorem unbounded_factors (B : ℕ) : ∃ q, B < q ∧ q.Prime ∧ Seen q := by
  classical
  by_contra h
  have cap (p i : ℕ) (hp : p.Prime) (hd : p ∣ a i) : p ≤ B := by
    by_contra! hh
    exact h ⟨p, hh, hp, i, hd⟩
  let S := (Finset.range (B+1)).filter Nat.Prime
  let D := ∏ p ∈ S, p
  have hD : 0 < D := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (B+1)
  have bound (n : ℕ) : a (n+1) ≤ D*q := by
    let d := modulus (a n)
    have hsub : d.primeFactors ⊆ S := by
      intro p hp
      have hmem := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := cap p n hmem.1 (dvd_trans hmem.2.1 (mod_dvd _))
        omega), hmem.1⟩
    have hdiv : d ∣ D := by
      calc
        d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (mod_sq (a n))).symm
        _ ∣ D := Finset.prod_dvd_prod_of_subset d.primeFactors S id hsub
    have hy := next_le n (d*q) (Nat.mul_pos (mod_pos _) hprime.pos) (dvd_mul_right _ _) (by
      intro k hk e
      have hdq : q ∣ a k := e ▸ dvd_mul_left _ _
      have := cap q k hprime hdq
      omega)
    exact hy.trans (Nat.mul_le_mul_right q (Nat.le_of_dvd hD hdiv))
  obtain ⟨K,hK⟩ := late_large (D*q)
  exact (not_le.mpr (hK (K+1) (by omega))) (bound K)

end A378722

open OMA.S_oeis_a378722

namespace A378722

lemma radical_of_squarefree_nat {x : ℕ} (hx : Squarefree x) :
    UniqueFactorizationMonoid.radical x = x := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hx]

lemma smaller_factor_step {p u : ℕ} (hp : p.Prime) (hu : 1 < u)
    (hsq : Squarefree u) (hsmall : ∀ q : ℕ, q.Prime → q ∣ u → q < p) :
    ∃ v : ℕ, v ∣ u ∧ 0 < v ∧ v < u ∧ modulus (u * p) = v * p := by
  have hl := Nat.minFac_prime (ne_of_gt hu)
  have hld := Nat.minFac_dvd u
  have hlp := hsmall _ hl hld
  have hupl : 1 < u * p := lt_of_lt_of_le hu (Nat.le_mul_of_pos_right u hp.pos)
  have hr := Nat.minFac_prime (ne_of_gt hupl)
  have hm : (u * p).minFac = u.minFac := by
    apply le_antisymm (Nat.minFac_le_of_dvd hl.two_le (hld.trans (dvd_mul_right u p)))
    rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with hru | hrp
    · exact Nat.minFac_le_of_dvd hr.two_le hru
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp]
      exact hlp.le
  obtain ⟨v, hv⟩ := hld
  have hvd : v ∣ u := ⟨u.minFac, hv.trans (Nat.mul_comm _ _)⟩
  have hvpos : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at hv
    omega
  have hvlt : v < u := by
    calc
      v = 1 * v := by simp
      _ < u.minFac * v := Nat.mul_lt_mul_of_pos_right hl.one_lt hvpos
      _ = u := hv.symm
  have hnv : ¬p ∣ v := fun h => (lt_irrefl p) (hsmall p hp (h.trans hvd))
  have hsq' : Squarefree (v * p) := Nat.squarefree_mul_iff.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr hnv).symm, hsq.squarefree_of_dvd hvd, hp.squarefree⟩
  have he : u * p = u.minFac * (v * p) := (congrArg (· * p) hv).trans (Nat.mul_assoc _ _ _)
  refine ⟨v, hvd, hvpos, hvlt, ?_⟩
  unfold modulus
  rw [hm, he, Nat.mul_div_cancel_left _ (Nat.minFac_pos u), radical_of_squarefree_nat hsq']

lemma descend (p d f : ℕ) (hp : p.Prime) (hd : Squarefree d)
    (hstart : a f = d * p) (hsmall : ∀ q : ℕ, q.Prime → q ∣ d → q < p)
    (hfirst : ∀ j, j < f → ¬p ∣ a j) (hpos : ∀ j, 0 < a j)
    (hdvd : ∀ j, modulus (a j) ∣ a (j+1))
    (hle : ∀ j y, 0 < y → modulus (a j) ∣ y →
      (∀ k, k ≤ j → a k ≠ y) → a (j+1) ≤ y) :
    ∃ t, f ≤ t ∧ a t = p ∧ ∀ k, f ≤ k → k ≤ t → a k ∣ d * p := by
  have walk (u : ℕ) : ∀ n, u ∣ d → f ≤ n → a n = u * p →
      (∀ k, f ≤ k → k ≤ n → u * p ≤ a k ∧ a k ∣ d * p) →
      ∃ t, f ≤ t ∧ a t = p ∧ ∀ k, f ≤ k → k ≤ t → a k ∣ d * p := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro n hud hfn hcur hprev
      by_cases h1 : u = 1
      · exact ⟨n, hfn, by simpa only [h1, one_mul] using hcur,
          fun k hf hk => (hprev k hf hk).2⟩
      have hupos : 0 < u := Nat.pos_of_ne_zero (hd.squarefree_of_dvd hud).ne_zero
      obtain ⟨v, hvd, hvpos, hvlt, hmod⟩ := smaller_factor_step hp (by omega : 1 < u)
        (hd.squarefree_of_dvd hud) (fun q hq hqu => hsmall q hq (hqu.trans hud))
      rw [← hcur] at hmod
      have hlt : v * p < u * p := Nat.mul_lt_mul_of_pos_right hvlt hp.pos
      have hnew : ∀ k, k ≤ n → a k ≠ v * p := by
        intro k hk heq
        by_cases hbefore : k < f
        · exact hfirst k hbefore (heq ▸ dvd_mul_left p v)
        · have hge := (hprev k (by omega) hk).1
          omega
      have hnext : a (n+1) = v*p := by
        apply le_antisymm (hle n _ (Nat.mul_pos hvpos hp.pos) (by rw [hmod]) hnew)
        exact Nat.le_of_dvd (hpos _) (hmod ▸ hdvd n)
      refine ih v hvlt (n+1) (hvd.trans hud) (by omega) hnext ?_
      intro k hf hk
      rcases Nat.lt_or_ge n k with hnk | hkn
      · have he : k = n+1 := by omega
        rw [he, hnext]
        exact ⟨le_rfl, mul_dvd_mul_right (hvd.trans hud) p⟩
      · exact ⟨hlt.le.trans (hprev k hf hkn).1, (hprev k hf hkn).2⟩
  apply walk d f dvd_rfl le_rfl hstart
  intro k hf hk
  have he : k = f := by omega
  rw [he, hstart]
  exact ⟨le_rfl, dvd_rfl⟩

end A378722

namespace A378722

open OMA.S_oeis_a378722

noncomputable def firstIndex (p : ℕ) := sInf {i : ℕ | p ∣ a i}

theorem first_le {p i : ℕ} (hi : p ∣ a i) : firstIndex p ≤ i :=
  Nat.sInf_le (s := {k : ℕ | p ∣ a k}) hi

theorem first_dvd {p : ℕ} (h : Seen p) : p ∣ a (firstIndex p) :=
  Nat.sInf_mem (s := {i : ℕ | p ∣ a i}) h

theorem before_first {p i : ℕ} (hi : i < firstIndex p) : ¬ p ∣ a i :=
  fun h => (not_le.mpr hi) (first_le h)

theorem first_step {p : ℕ} (hp : p.Prime) (hs : Seen p) :
    ∃ n, firstIndex p = n+1 ∧ a (firstIndex p) = modulus (a n)*p ∧
      ∀ q, 0 < q → q < p → ∃ k ≤ n, a k = modulus (a n)*q := by
  have hpd := first_dvd hs
  have hnz : firstIndex p ≠ 0 := by
    intro he
    rw [he, first_value] at hpd
    exact hp.not_dvd_one hpd
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  let d := modulus (a n)
  have hnf : ∀ k, k ≤ n → ¬ p ∣ a k := fun k hk => before_first (by omega)
  have hcop : p.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (fun hd => hnf n le_rfl (hd.trans (mod_dvd _)))
  have hprod : d*p ∣ a (n+1) :=
    hcop.symm.mul_dvd_of_dvd_of_dvd (next_dvd n) (by simpa only [hn] using hpd)
  have he : a (n+1) = d*p := by
    apply le_antisymm _ (Nat.le_of_dvd (term_pos _) hprod)
    exact next_le n _ (Nat.mul_pos (mod_pos _) hp.pos) (dvd_mul_right _ _) (by
      intro k hk e
      exact hnf k hk (e ▸ dvd_mul_left _ _))
  refine ⟨n,hn,by simpa only [hn] using he, ?_⟩
  intro q hq hqp
  by_contra! miss
  have hle := next_le n (d*q) (Nat.mul_pos (mod_pos _) hq) (dvd_mul_right _ _) miss
  rw [he] at hle
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_left hqp (mod_pos _))) hle

theorem smaller_seen {q p : ℕ} (hqp : q < p) (hq : q.Prime) (hp : p.Prime) (hs : Seen p) :
    Seen q ∧ firstIndex q < firstIndex p := by
  obtain ⟨n,hn,_,hm⟩ := first_step hp hs
  obtain ⟨k,hk,he⟩ := hm q hq.pos hqp
  have hd : q ∣ a k := he ▸ dvd_mul_left _ _
  have := first_le hd
  exact ⟨⟨k,hd⟩, by omega⟩

theorem all_seen {p : ℕ} (hp : p.Prime) : Seen p := by
  obtain ⟨q,hpq,hq,hs⟩ := unbounded_factors p
  exact (smaller_seen hpq hp hq hs).1

theorem first_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    firstIndex p < firstIndex q := (smaller_seen hpq hp hq (all_seen hq)).2

theorem prime_block {p : ℕ} (hp : p.Prime) :
    ∃ t, a t = p ∧ ∀ q, q.Prime → p < q → t < firstIndex q := by
  obtain ⟨n,hn,he,_⟩ := first_step hp (all_seen hp)
  let d := modulus (a n)
  have hsmall (q : ℕ) (hq : q.Prime) (hdq : q ∣ d) : q < p := by
    have hb := first_le (hdq.trans (mod_dvd (a n)))
    rcases lt_trichotomy q p with h | h | h
    · exact h
    · subst q
      omega
    · have := first_order hp hq h
      omega
  obtain ⟨t,hft,ht,hseg⟩ := descend p d (firstIndex p) hp (mod_sq _) he hsmall
    (fun _ hi => before_first hi) term_pos next_dvd next_le
  refine ⟨t,ht,?_⟩
  intro q hq hpq
  have ho := first_order hp hq hpq
  by_contra! hqt
  have hdq := (first_dvd (all_seen hq)).trans (hseg (firstIndex q) ho.le hqt)
  rcases hq.dvd_mul.mp hdq with hd | hqp
  · have := hsmall q hq hd
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega

theorem primes_unbounded (M : ℕ) : ∃ i, M < a i ∧ (a i).Prime := by
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨i,hi,_⟩ := prime_block hp
  exact ⟨i, by omega, by simpa only [hi] using hp⟩

theorem primes_ordered {i j : ℕ} (hij : i < j) (hi : (a i).Prime) (hj : (a j).Prime) :
    a i < a j := by
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · exact h
  · exact (ordered_distinct hij h).elim
  · obtain ⟨t,ht,hb⟩ := prime_block hj
    have et : t = j := term_inj ht
    have hti := hb (a i) hi h
    have hfi : firstIndex (a i) ≤ i := first_le dvd_rfl
    omega

theorem all_values (x : ℕ) (hx : 0 < x) : ∃ i, a i = x := by
  by_contra! miss
  obtain ⟨K,hK⟩ := late_large x
  obtain ⟨j,hbig,hprime⟩ := primes_unbounded ((history K).foldr max 0)
  have hlate : K < j := by
    by_contra! hj
    exact (not_le.mpr hbig) (bound_list _ ((hist_mem K _).mpr ⟨j,hj,rfl⟩))
  have hle := next_le j x hx (by simp [mod_prime hprime]) (fun k _ => miss k)
  exact (not_le.mpr (hK (j+1) (by omega))) hle

end A378722

theorem OMA.solution : type_of% @OMA.S_oeis_a378722.main := by
  exact ⟨A378722.first_value, A378722.second_value, A378722.term_pos, A378722.term_inj,
    A378722.all_values, A378722.primes_unbounded, fun _ _ => A378722.primes_ordered⟩
