import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1

/-! This is the case of @mkahugu's reduction splitting by 47/61/103 in which 61 lies in the set
and 47 does not. The supply here is 3²·13·37·43·61, with every remaining prime above 43 and
other than 47 and 61. A least remaining prime
consumes the odd part of its successor from the supply (with multiplicity) and joins it.
Each state is closed by the cutoff, path and Mersenne bounds, or split over its possible least
primes. Candidates below the cutoff come from a finite table of rows indexed by odd part:
a discarded multiple is shown composite by a gcd with the primorial up to 4093 or by a failed
base-3 Fermat test, and kept ones store their exponent. All table rows and all search branches
are checked in the kernel.

The framework (resource budget, chain weights, sealed search, and the row tables) follows the
accepted proof of the nearby leaf ending R1.H1.R1.H2 and the work credited there:
@adammcarter's parent reduction, @nocluetoday's resource view, @alanaut24's Bernoulli cutoff,
and @ruben-deev's note 348709. Here the budget allows repeated supply primes, and the tables and
traversal are specific to this leaf.
-/
-- uses note #348709

namespace Supply43H2
open Finset
open scoped BigOperators

private def fixed : Finset ℕ := {47, 61, 137, 547}

private theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

private theorem listFactor : ∀ (O : List ℕ), (∀ q ∈ O, q.Prime) → ∀ r : ℕ,
    O.prod.factorization r = O.count r
  | [], _, r => by simp
  | c :: cs, pr, r => by
    have pc := pr c List.mem_cons_self
    have rest : ∀ q ∈ cs, q.Prime := fun q h => pr q (List.mem_cons_of_mem _ h)
    have nz : cs.prod ≠ 0 := List.prod_ne_zero (fun h => Nat.not_prime_zero (rest 0 h))
    rw [List.prod_cons, Nat.factorization_mul pc.ne_zero nz, Finsupp.add_apply, listFactor cs rest r,
      pc.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : c = r
    · subst h; simp; omega
    · simp [h]

private theorem factorBudgetL {R : Finset ℕ} {O : List ℕ} (primeR : ∀ q ∈ R, q.Prime)
    (primeO : ∀ q ∈ O, q.Prime) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0 := by
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (primeR q hq).ne_zero)
  have opos : O.prod ≠ 0 := List.prod_ne_zero (fun h => Nat.not_prime_zero (primeO 0 h))
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have bp : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have tp : 2^a * O.prod * (∏ q ∈ R,q) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero bp opos) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr ledger r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero bp opos) npos, Nat.factorization_mul bp opos,
    Finsupp.add_apply, zero, zero_add, listFactor O primeO r, factorProduct R primeR r] using val

private theorem fiber_count {R V : Finset ℕ} {O : List ℕ} (g : ℕ → ℕ) (sub : V ⊆ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0)
    (hg : ∀ p ∈ V, (g p).Prime ∧ g p ≠ 2 ∧ g p ∣ p+1 ∧ g p ∉ R) : V.card ≤ O.length := by
  classical
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have mem : ∀ p ∈ V, g p ∈ O.toFinset := by
    intro p hp
    obtain ⟨hr,h2,hd,hn⟩ := hg p hp
    have b := budget (g p) hr h2
    rw [if_neg hn] at b
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p))
      (fun q _ => Nat.zero_le _) (sub hp)
    have pos : 0 < O.count (g p) := by omega
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp pos)
  rw [Finset.card_eq_sum_card_fiberwise mem]
  calc ∑ r ∈ O.toFinset, (V.filter (fun p => g p = r)).card
      ≤ ∑ r ∈ O.toFinset, O.count r := by
        apply Finset.sum_le_sum
        intro r _
        rcases (V.filter (fun p => g p = r)).eq_empty_or_nonempty with h|⟨p0,hp0⟩
        · rw [h, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨hv0,e0⟩ := Finset.mem_filter.mp hp0
        obtain ⟨hr,h2,_,hn⟩ := hg p0 hv0
        rw [e0] at hr h2 hn
        have b := budget r hr h2
        rw [if_neg hn] at b
        calc (V.filter (fun p => g p = r)).card = ∑ p ∈ V.filter (fun p => g p = r), 1 := by simp
          _ ≤ ∑ p ∈ V.filter (fun p => g p = r), (p+1).factorization r := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hv,e⟩ := Finset.mem_filter.mp hp
            have hd := (hg p hv).2.2.1
            rw [e] at hd
            exact demand hd hr
          _ ≤ ∑ q ∈ R, (q+1).factorization r :=
            Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub)
              (fun _ _ _ => Nat.zero_le _)
          _ ≤ O.count r := by omega
    _ = O.length := by
        have h := Multiset.toFinset_sum_count_eq (O : Multiset ℕ)
        simpa using h

private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

private theorem tailEstimate {R : Finset ℕ} {O : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (primeR : ∀ q ∈ R, q.Prime) (free : ∀ q ∈ O, q ∉ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ O.count r + if r ∈ R then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ O.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := primeR p hp
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    exact ⟨hr,h2,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (hin : g p ∈ R)
      (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hin, List.count_eq_zero_of_not_mem (fun h => free _ h hin)] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) h eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ O.length := fiber_count g
    (fun p hp => inR (Finset.mem_filter.mp hp).1) budget (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := info p (inR hb) hne
      exact ⟨hr,h2,(hg p).1,(Finset.mem_filter.mp hb).2⟩)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

private theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

private theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

private structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^64 * A * (∏ q ∈ R,q) ≤ (2^64+1) * B * ∏ q ∈ R,(q+1)

private theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
private def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^64*A / (A*2^64-B*(2^64+1))
private def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^64+1)*B*(U+1)^(E+1) < 2^64*A*(U-1)^E*(U-3))
private theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

private theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^64+1) < A*2^64) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^64
  let b := B*(2^64+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^64*A = (2*e+4)*(A*2^64) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

private theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have tail := tailEstimate h5 no (fun q hq => (s.primes q hq).1) s.free
    (fun r hr h2 => factorBudgetL (fun q hq => (s.primes q hq).1) s.reserves hled hr h2)
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^64+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^64*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

private theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
private def smallP : ℕ := 1203914594293071947027859878588534472710996843355561850008714936932493122716058548993681173695214007103209640253414271055512275013812954973284983748123889548756867132787002962025393760304108479036240027207974200954446015030713121721243894717674810318073260170091267295656918827216831511361604639538713700822981636245151463207541784909327485329149774091398436645530969812113940049385388758729878655956582822688730136895519226934682254377010799453120336612037247767859331311284957451163389106480393405712715976385749209909249159316540861734793182311253035165594833153385348300441152504290832724153505048124175621107035375435262770194816302091434597711666798897674364261583030107119033138212110956062888666113566783294152431824045531848558046621648807342973220362317375323219496422314824084846622503125154821026247955026662525482755381826272358269469160145068062455724356876533304403463637906391633612222610863145441779899494959630077492123499253599733489847429144788640200992682192404085835653560292502805178604325584812465701837943420761452535692233224879813968943516869212625984782664303785176111487814414757602918732692756244537976752509560706440586112581760113922696175340682657545311951868927766672143299915528080417165822902526811292288168986895072939171876177359720739881760245963313420929915871477959173502859145145471669357495827273283672758028500165371848642604827171256762148357097918430088955731073776960447076634186306738209760103349302030423090436147097180660135306558298332952255202815029248435980640982412467393370803158427382465041038794618973312066730307466724656856504254334276221965307101039125575493234571983245748615492409025401499971934486222185720070988132252215199568024119074497556388084447761509381108623156788854266062940790

private def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

private theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

private def pm (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ acc => acc)
    (fun _ ih b e m acc => cond (Nat.beq e 0) acc
      (ih (b*b % m) (e/2) m (cond (Nat.beq (e % 2) 1) (acc*b % m) acc))) f

private theorem pm_spec : ∀ (f b e m acc : ℕ), e < 2^f → pm f b e m acc ≡ acc * b^e [MOD m]
  | 0, b, e, m, acc, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]; rfl
  | f+1, b, e, m, acc, h => by
    change cond (Nat.beq e 0) acc (pm f (b*b % m) (e/2) m (cond (Nat.beq (e % 2) 1) (acc*b % m) acc)) ≡ _ [MOD m]
    by_cases h0 : e = 0
    · subst h0; simp; rfl
    · have hb : Nat.beq e 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
      rw [hb, cond_false]
      have hlt : e/2 < 2^f := by rw [pow_succ] at h; omega
      refine (pm_spec f _ _ m _ hlt).trans ?_
      have he : e = 2*(e/2) + e%2 := (Nat.div_add_mod e 2).symm
      have hb2 : (b*b % m)^(e/2) ≡ b^(2*(e/2)) [MOD m] := by
        rw [pow_mul, sq]; exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · have : Nat.beq (e % 2) 1 = true := by rw [Nat.beq_eq]; exact h1
        rw [this, cond_true]
        refine ((Nat.mod_modEq (acc*b) m).mul hb2).trans ?_
        conv_rhs => rw [he, h1, pow_add, pow_one]
        rw [show acc * b * b ^ (2 * (e / 2)) = acc * (b ^ (2 * (e / 2)) * b) by ring]
      · have : Nat.beq (e % 2) 1 = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
        rw [this, cond_false]
        have h0' : e % 2 = 0 := by omega
        conv_rhs => rw [he, h0', add_zero]
        exact (Nat.ModEq.refl acc).mul hb2

private def fermatComposite (p : ℕ) : Bool :=
  Nat.blt 3 p && Nat.blt (p-1) (2^128) && !(Nat.beq (pm 128 3 (p-1) p 1 % p) 1)

private theorem fermat_sound {p : ℕ} (hp : p.Prime) : fermatComposite p = false := by
  unfold fermatComposite
  by_cases h3 : 3 < p
  · by_cases hb : p - 1 < 2^128
    · have key := pm_spec 128 3 (p-1) p 1 hb
      have cop : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
      have ft := Nat.ModEq.pow_totient cop
      rw [Nat.totient_prime hp] at ft
      unfold Nat.ModEq at key ft
      have h1 : pm 128 3 (p-1) p 1 % p = 1 := by
        rw [key, one_mul, ft]; exact Nat.mod_eq_of_lt hp.one_lt
      simp [h1]
    · have : Nat.blt (p-1) (2^128) = false := Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
      rw [this, Bool.and_false, Bool.false_and]
  · have : Nat.blt 3 p = false := Bool.eq_false_iff.mpr (fun h => h3 (Nat.blt_eq.mp h))
    simp [this]

private def splitPs : List ℕ := [213024218009657140194894352145309509928251045510374718991321928485968816931813876637756262536707354254646085441218750813923341654744557002865103048532218179186913397638720019524913981757694952988054942480071991465385944425626127154259679836945849867301046886231990908523423368443393866969219449948793469041205406195163542342612810763223844780358981201516907926348672783045037129101589739049060306548653525153364394621621203484002412812274012415447907349095052596802765675051168210919966431737451915277135649204622449325302747283318510315318974518831650146203436802058015573421569493564069004007079185314164290675231895722507555442842320272547421072538651887557748408182519059571308414255090719050203909189681645343310752015685967587503165338480381696594506759049986446797339286742741781704670775816090654420659286042488049590244566802940053081769760486580524477933172611934801,1968870477277063616074675931449023942748488776336375238546867491189145818178643432994445544436708312572323932645477380660629579340261395971883662748417122544394061078787811754399373562094248514698371451335583482639560020072170253215181212558887315858323783644327327304195130512982212688944926667379251745706590876708694791871822337901055203621596013496801703055117270857434500002507873297815088341466585360499312613153235669169910311485645889266745052382075281179994164082983243920279438490451642387079887050485153145276866015834082180495979887462997810563426773744126118065922842777267000974338451123287144109457433263762326337823654316456143826050881725448662115874881313019319745624328623680695642939163351459172127633772284496126948925183543567503169106425021864642755156399708516337946486162901356018920950884480556014549356953700445396910499418005235038500181162243575435,4817668818409622905532499484918249941451340372411947558413131252323010553040573644575410530496410545301583400715357794290267483116159192125174857182994041390405384976008843694414304991959711417341250113245245525199513088866161271373958354837500717843787749539626899931432473126348437846214299785339670225952523065916416000001367744546314232209445966242619827242704727166674764139387245965607401982728031652981885641389395289792868999816942858181874503780645832118062175279311156496168865684627542751079233390687934248635841652078672538030608890297426752073850526925844647423717305649421841375825521338884173354519404321198397817480652818618999757375273682919788101457737466982812836616181237006676592482819335513479604747743059205992352763626081594981845103560350553389750313447505709634114141422309357380262819126611721026913538104625029836147774239987335962970996132493,5976095785700165235489928522624466932346975525207342250804838726212361387258571099264559866184777600502636350573146550982849596974679471383749343576802497184521531783893144124730994302525963814089413431893193376964981420012269430919148321303039354539270778917325119697594552475262161357304446067420570881204759867789717486590848476741841348419600960863910873586287961723407935206527083936472512079743822750475377823089055791451726591327008554744479309817902060836364200718041779759479706241862857773120099143889203557193355024687990775803568624430177844856283779102424483746358940809169829672229910283015685723208887009984729274719577698538268062967333911671215329061452124750149229469187493896811416222341655373125245543860583928996531148953785426781599515241715950491105594919182244610288253527752246312966576350808457579973236838744188118942995380855919190246583715026817,3233384704229264635942133314331333083602291949076296740669098294547880042217649426588640636262856797270163424183760101138096263837051967224260414258295428186607023462254723420027802729923461920180271623558202896658696024974113351125035437096151102762442786777386219608776112995335750008236605888913899101483438171762491812070101888312088650824214379757397608212339529215163903545701455608606388994943029527744077134829068261793857446070737568787776960556794684477492401370952097224123138032994227048867029188928333204790229469877074434579585276716050549249369212127307716675023827111778180691641981093312079824465559125968624050474572127980869027122080955026425485122424401249999010688290704410794451652369753229899578499118703253132709196549640317985666600417534686865405377158654079435228067036409095548647357612926873928684330882748201150436489368926553802358463,5176996761856300860584399577603686876223102054544702707489960717358603895857493537283545315452647251127340860780729409977281484358866705381122049850967991815745456957382995510459873093816603897182504580297256340516440847318663597547296365882884949707302861544860927321867772761837273396871988867559573976367042269190867607594630754180070098867198000929563738224097068988411215656197405815812105192794579004436177762175253232966609245103597835503641092423833744870686315945813754175785967494712791676625234487036397963499131931796329083877780987618054595895259340847922727068970926657537940739847048574327349912154251008774737848823558840600466259987056743143892308974268813138968413499528054863994124407172419685452550146102269383785232760442693179095154648891390560720922826479211164726280278417972599135500091955841395736656895653687035406049280176277063285400565477051341,1649131360425218310600947953927972740474954014463615245199271833573234130097387795962105587065733622849901317297941456245303350632110828762889934924014470389502834254077826692750518638061394448279046215603144494708683223236096535150753772672371351512810293955061994204837103262078492563271100758771820013760259087166777679784874718659464490072821545385900423977018278142867502317924520007622211988089239518846856117975111846116577332938585277658905300480793312743012860773098337042105283219110404479234208519234559705808956804987297700426729767240691093779745299930588573479255483674142126416414810521231423901336276840144611524281508256244099351253782813517528987735991280513076251783681649541128480332092212846438287886787526022729566501338025131116623692883750680888749807844332459920691216110653913206477964298779,79134588929626356363808267784756337621262759821391428304059253143708145151675723122023313130712789839700254546972189783646995129047418375101737546141389186775496841928090396080446970332218075319249575274450029637924666468975586609286779137727610090900868388736188426108808192735345862276452932769095685692923166314305128407217814100558117817091920295287914870218809293613343306723973301196017099558089155689333217724686697551781081487126251299853299512310784028808888728313923739603611737035003432677973641167797379505271336437834369649553807467877252600375741728238840582768400220136326331447732860270769648081816825591899703295998873061908798289226509397565808512447755596812491346121465149154162027577882328180203517142752405692152598551266350710936386256145545896658794955833502201735685402392686721767522995572713484730105433302022237,1309623448999773262832293310649440579806581968447255061882433132006273964732990595278135930154448687026280089251749364512954828994799364542555843435604937702014324819614551883249317632936080169667393465974143997556451588403141058450115529352920025754971008351356688118400762927788391515194327093227410538979288834747876520980021591535555818221620824053461602900470745547202090441389774948570749441998345835624645329959603133428395174274453764357972495302168244123756771239191775016522027071317238379680060542516831487945811478877649085183758016061245720464097700801827689844849429485499107431126248657886429957298555383199676581578043477255492710432876638805862318720774036293296880011096845616773668013573005229434083542682477694280398310475899512776001448035432701036251034685254488685067027368365199725622400853282076400347515301770994079758728893294484488569366555225173,4243908519139104621711424679118581162455064701141970268057481391864268802207771374743378006642614401455780096991461609985199536043952730355257312850888778837424357939016527042537833793701]

private def knownComposite (n : ℕ) : Bool :=
  properFactor n (Nat.gcd n smallP) ||
    (Nat.beq (Nat.gcd n smallP) n && splitPs.any (fun P => properFactor n (Nat.gcd n P))) ||
    fermatComposite n

private theorem knownComposite_sound {p : ℕ} (hp : p.Prime) : knownComposite p = false := by
  have h : ∀ P ∈ splitPs, properFactor p (Nat.gcd p P) = false := fun P _ => noFactor hp _
  have hany : splitPs.any (fun P => properFactor p (Nat.gcd p P)) = false := by
    rw [List.any_eq_false]; intro P hP; simp [h P hP]
  simp [knownComposite, noFactor hp, hany, fermat_sound hp]

private def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  if p ∈ hits then (true,s) else (knownComposite p, s)

private theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  by_contra h
  simp [verifyCell,h,knownComposite_sound hp] at ok

private def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

private theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

private structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

private def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

private def hitPrime (w z : ℕ) := 2^(z/4+1)*w-1
private def hitJump (z : ℕ) := z%4+1

private def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map (hitPrime r.w)) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime r.w z))

private theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), 
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

private def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

private theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

private theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((knownComposite_sound hp).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

private theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

private def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

private theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

private theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

private theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

private theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

private theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

private theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

private theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

private theorem fiber_prod (S : Finset ℕ) (f : ℕ → ℚ) (M1 M2 : ℚ) (c ps : ℕ) (hc : S.card ≤ c)
    (h1 : 1 ≤ M2) (h12 : M2 ≤ M1) (f0 : ∀ x ∈ S, 0 ≤ f x) (fM1 : ∀ x ∈ S, f x ≤ M1)
    (fM2 : ∀ x ∈ S, x ≠ ps → f x ≤ M2) : ∏ x ∈ S, f x ≤ M1 * M2^(c-1) := by
  have m1 : 1 ≤ M1 := h1.trans h12
  have p0 : 0 ≤ M2 := zero_le_one.trans h1
  by_cases hps : ps ∈ S
  · rw [← Finset.mul_prod_erase S f hps]
    have rest : ∏ x ∈ S.erase ps, f x ≤ M2^(S.erase ps).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun x hx => f0 x (Finset.mem_of_mem_erase hx))
        (fun x hx => fM2 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    have cd : (S.erase ps).card ≤ c - 1 := by rw [Finset.card_erase_of_mem hps]; omega
    exact mul_le_mul (fM1 ps hps) (rest.trans (pow_le_pow_right₀ h1 cd))
      (Finset.prod_nonneg (fun x hx => f0 x (Finset.mem_of_mem_erase hx))) (zero_le_one.trans m1)
  · have all : ∏ x ∈ S, f x ≤ M2^S.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod f0 (fun x hx => fM2 x hx (fun e => hps (e ▸ hx)))
    refine all.trans ?_
    rcases Nat.eq_zero_or_pos S.card with h0|hpos
    · rw [h0, pow_zero]; exact one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ h1)
    · have : M2^S.card = M2 * M2^(S.card-1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      exact mul_le_mul h12 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg p0 _) (zero_le_one.trans m1)

private theorem group_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (Ms : List ℕ) (cpM : ∀ q ∈ Ms, 2 ≤ q)
    (Gs : List ℕ) (nd : Gs.Nodup) (Mf Mg : ℕ → ℚ) (star : ℕ → ℕ)
    (Mw : ∀ r ∈ Gs, weight H ≤ Mg r ∧ Mg r ≤ Mf r)
    (keys : ∀ r ∈ O, r ≠ 2 → r ∈ Gs)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬ r ∣ q+1) →
      q ∈ Ms ∨ ∃ r ∈ Gs, r ∈ O ∧ r ≠ 2 ∧ r ∣ q+1 ∧ chainWeight q ≤ Mf r ∧ (q ≠ star r → chainWeight q ≤ Mg r)) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (Ms.map chainWeight).prod * (Gs.map (fun r => Mf r * Mg r ^ (O.count r - 1))).prod * (((H:ℚ)+1)/((H:ℚ)-3)) := by
  classical
  let F := O.toFinset
  obtain ⟨a,hled⟩ := s.ledger
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudgetL pr s.reserves hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    refine ⟨?_, two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
    by_contra h
    have nR : r ∉ R := fun h' => h (Finset.mem_union_left _ h')
    have nO : r ∉ O := fun h' => h (Finset.mem_union_right _ (List.mem_toFinset.mpr h'))
    rw [if_neg nR, List.count_eq_zero_of_not_mem nO] at b
    omega
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hR : r ∈ R)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos hR, List.count_eq_zero_of_not_mem (fun h => s.free _ h hR)] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  have TR {p : ℕ} (hp : p ∈ T) : p ∈ R := (Finset.mem_filter.mp hp).1
  obtain ⟨f,hf⟩ := exists_child ∅
  let isM := fun q => q < H ∧ q ∈ Ms
  let Sm := T.filter isM
  let Rest := T.filter (fun q => ¬ isM q)
  let Bm := Rest.filter (fun q => f q = 1)
  let D := Rest.filter (fun q => f q ≠ 1)
  have restT {q : ℕ} (h : q ∈ Rest) : q ∈ T := (Finset.mem_filter.mp h).1
  have restN {q : ℕ} (h : q ∈ Rest) : ¬ isM q := (Finset.mem_filter.mp h).2
  have small_info {q : ℕ} (h : q ∈ Rest) (hq : q < H) :
      ∃ r ∈ Gs, r ∈ O ∧ r ≠ 2 ∧ r ∣ q+1 ∧ chainWeight q ≤ Mf r ∧ (q ≠ star r → chainWeight q ≤ Mg r) := by
    rcases cover q (TR (restT h)) hq (term (restT h)) with hm|ex
    · exact absurd ⟨hq,hm⟩ (restN h)
    · exact ex
  have big_info {q : ℕ} (h : q ∈ Rest) (hq : ¬ q < H) (hne : f q ≠ 1) :
      ∃ r ∈ Gs, r ∈ O ∧ r ≠ 2 ∧ r ∣ q+1 ∧ chainWeight q ≤ Mf r ∧ (q ≠ star r → chainWeight q ≤ Mg r) := by
    obtain ⟨hr,h2,_⟩ := (hf q).2.2.1 hne
    have hd := (hf q).1
    have mem := (info (TR (restT h)) hr h2 hd).1
    have inO : f q ∈ O := by
      rcases Finset.mem_union.mp mem with m|m
      · exact absurd hd (term (restT h) _ m)
      · exact List.mem_toFinset.mp m
    refine ⟨f q, keys _ inO h2, inO, h2, hd, ?_⟩
    have hq2 := (pr q (TR (restT h))).two_le
    have hw := (chain_le hq2).trans ((B_anti (by omega) (by omega)).trans (Mw _ (keys _ inO h2)).1)
    exact ⟨hw.trans (Mw _ (keys _ inO h2)).2, fun _ => hw⟩
  have dinfo {q : ℕ} (h : q ∈ D) : ∃ r ∈ Gs, r ∈ O ∧ r ≠ 2 ∧ r ∣ q+1 ∧ chainWeight q ≤ Mf r ∧ (q ≠ star r → chainWeight q ≤ Mg r) := by
    obtain ⟨hrest,hne⟩ := Finset.mem_filter.mp h
    by_cases hq : q < H
    · exact small_info hrest hq
    · exact big_info hrest hq hne
  let d : ℕ → ℕ := fun q => if h : q ∈ D then Classical.choose (dinfo h) else 0
  have dspec {q : ℕ} (h : q ∈ D) : d q ∈ Gs ∧ d q ∈ O ∧ d q ≠ 2 ∧ d q ∣ q+1 ∧ chainWeight q ≤ Mf (d q) ∧ (q ≠ star (d q) → chainWeight q ≤ Mg (d q)) := by
    have := Classical.choose_spec (dinfo h)
    simp only [d, dif_pos h]
    exact ⟨this.1, this.2⟩
  have fiber (r : ℕ) (hr : r ∈ Gs) : (D.filter (fun q => d q = r)).card ≤ O.count r := by
    rcases (D.filter (fun q => d q = r)).eq_empty_or_nonempty with e|⟨q0,hq0⟩
    · rw [e, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hD0,e0⟩ := Finset.mem_filter.mp hq0
    obtain ⟨_,inO,h2,_,_⟩ := dspec hD0
    rw [e0] at inO h2
    have rp := s.reserves r inO
    have b := budget r rp h2
    rw [if_neg (s.free r inO)] at b
    calc (D.filter (fun q => d q = r)).card = ∑ q ∈ D.filter (fun q => d q = r), 1 := by simp
      _ ≤ ∑ q ∈ D.filter (fun q => d q = r), (q+1).factorization r := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hD,e⟩ := Finset.mem_filter.mp hq
        have hd := (dspec hD).2.2.2.1
        rw [e] at hd
        exact demand hd rp
      _ ≤ ∑ q ∈ R, (q+1).factorization r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro q hq
        exact TR (restT (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      _ ≤ O.count r := by omega
  have one2 (r : ℕ) (hr : r ∈ Gs) : 1 ≤ Mg r := (weight_one (by omega)).trans (Mw r hr).1
  have one (r : ℕ) (hr : r ∈ Gs) : 1 ≤ Mf r := (one2 r hr).trans (Mw r hr).2
  have cwpos {q : ℕ} (h : q ∈ T) : 0 ≤ chainWeight q := zero_le_one.trans (chain_one (pr q (TR h)).two_le)
  have hD : ∏ q ∈ D, chainWeight q ≤ (Gs.map (fun r => Mf r * Mg r ^ (O.count r - 1))).prod := by
    have maps : ∀ q ∈ D, d q ∈ Gs.toFinset := fun q h => List.mem_toFinset.mpr (dspec h).1
    calc ∏ q ∈ D, chainWeight q = ∏ r ∈ Gs.toFinset, ∏ q ∈ D.filter (fun q => d q = r), chainWeight q :=
          (Finset.prod_fiberwise_of_maps_to maps _).symm
      _ ≤ ∏ r ∈ Gs.toFinset, Mf r * Mg r ^ (O.count r - 1) := by
          apply Finset.prod_le_prod
          · intro r _; exact Finset.prod_nonneg (fun q hq => cwpos (restT (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
          · intro r hr
            have hr' := List.mem_toFinset.mp hr
            apply fiber_prod _ _ _ _ _ (star r) (fiber r hr') (one2 r hr') (Mw r hr').2
            · intro q hq; exact cwpos (restT (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
            · intro q hq
              obtain ⟨hDq,e⟩ := Finset.mem_filter.mp hq
              rw [← e]; exact (dspec hDq).2.2.2.2.1
            · intro q hq hne
              obtain ⟨hDq,e⟩ := Finset.mem_filter.mp hq
              rw [← e] at hne ⊢; exact (dspec hDq).2.2.2.2.2 hne
      _ = _ := List.prod_toFinset _ nd
  have hS : ∏ q ∈ Sm, chainWeight q ≤ (Ms.map chainWeight).prod := by
    have sub : Sm ⊆ Ms.toFinset := fun q h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2.2
    exact (Finset.prod_le_prod_of_subset_of_one_le sub
      (fun q hq => zero_le_one.trans (chain_one (cpM q (List.mem_toFinset.mp (sub hq)))))
      (fun q hq _ => chain_one (cpM q (List.mem_toFinset.mp hq)))).trans (weight_list Ms cpM)
  have hB : ∏ q ∈ Bm, chainWeight q ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    have bigH {q : ℕ} (h : q ∈ Bm) : H ≤ q := by
      obtain ⟨hr,e⟩ := Finset.mem_filter.mp h
      by_contra lt
      obtain ⟨r,_,_,h2,hd,_⟩ := small_info hr (by omega)
      have rp : r.Prime := by
        obtain ⟨_,inO,_⟩ := small_info hr (by omega)
        exact s.reserves _ (by assumption)
      exact h2 ((hf q).2.1 e r rp h2 hd |> fun h => absurd h (Finset.notMem_empty r))
    have form (q : ℕ) (h : q ∈ Bm) : ∃ k, q+1=2^k := by
      apply two_pow_of_no_odd_prime
      intro c hc h2 hd
      exact Finset.notMem_empty c ((hf q).2.1 (Finset.mem_filter.mp h).2 c hc h2 hd)
    have tb := tail_bound _ Bm H rfl (by omega) (fun q h => bigH h) (by
      intro p hp q hq lt
      obtain ⟨i,hi⟩ := form p hp
      obtain ⟨j,hj⟩ := form q hq
      have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
      rw [pow_succ] at this
      omega)
    refine (Finset.prod_le_prod (fun q h => cwpos (restT (Finset.mem_filter.mp h).1)) (fun q h => chain_le (pr q (TR (restT (Finset.mem_filter.mp h).1))).two_le)).trans ?_
    exact tb
  have nS : 0 ≤ ∏ q ∈ Sm, chainWeight q := Finset.prod_nonneg (fun q h => cwpos (Finset.mem_filter.mp h).1)
  have nB : 0 ≤ ∏ q ∈ Bm, chainWeight q := Finset.prod_nonneg (fun q h => cwpos (restT (Finset.mem_filter.mp h).1))
  have nD : 0 ≤ ∏ q ∈ D, chainWeight q := Finset.prod_nonneg (fun q h => cwpos (restT (Finset.mem_filter.mp h).1))
  have nM : 0 ≤ (Ms.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (cpM x hx)))
  have nG : 0 ≤ (Gs.map (fun r => Mf r * Mg r ^ (O.count r - 1))).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (zero_le_one.trans (one x hx)) (pow_nonneg (zero_le_one.trans (one2 x hx)) _))
  calc ∏ q ∈ R, (1+1/(q:ℚ)) ≤ ∏ q ∈ T, chainWeight q := paths
    _ = (∏ q ∈ Sm, chainWeight q) * ((∏ q ∈ D, chainWeight q) * ∏ q ∈ Bm, chainWeight q) := by
        have e1 := (Finset.prod_filter_mul_prod_filter_not T isM chainWeight).symm
        have e2 : ∏ q ∈ Rest, chainWeight q = (∏ q ∈ D, chainWeight q) * ∏ q ∈ Bm, chainWeight q := by
          rw [← Finset.prod_filter_mul_prod_filter_not Rest (fun q => f q ≠ 1)]
          congr 1
          exact Finset.prod_congr (Finset.filter_congr (fun q _ => not_not)) (fun _ _ => rfl)
        rw [e1, ← e2]
    _ ≤ (Ms.map chainWeight).prod * ((Gs.map (fun r => Mf r * Mg r ^ (O.count r - 1))).prod * (((H:ℚ)+1)/((H:ℚ)-3))) :=
        mul_le_mul hS (mul_le_mul hD hB nB nG) (mul_nonneg nD nB) nM
    _ = _ := by ring
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ
  g : ℕ

def keepP (L H p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed))

def rowEntries (r : RowData) (w g L H : ℕ) (kept : List ℕ) : List Entry :=
  (r.hits.filter (fun z => keepP L H (hitPrime r.w z))).map (fun z => ⟨hitPrime r.w z,w,kept,hitJump z,g⟩)

def cells (w g L H : ℕ) (kept : List ℕ) : ℕ → ℕ → Option (List Entry)
  | 0, _ => none
  | f+1, b => if H ≤ b - 1 then some [] else
      (cells w g L H kept f (2*b)).map (fun rest => if keepP L H (b-1) then ⟨b-1,w,kept,1,g⟩ :: rest else rest)

def entries (r : RowData) (w g L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then some (rowEntries r w g L H kept) else cells w g L H kept 128 (2*w)

def Shape (w g : ℕ) (kept : List ℕ) (z : Entry) : Prop :=
  z.w = w ∧ z.g = g ∧ z.kept = kept ∧ 2 ≤ z.p ∧ 1 ≤ z.j ∧ z.j ≤ jump z.p ∧ ∃ i, 1 ≤ i ∧ z.p + 1 = 2^i * w

theorem cells_shape {w g L H : ℕ} {kept : List ℕ} (wp : 0 < w) :
    ∀ f b i xs, b = 2^i*w → 1 ≤ i → cells w g L H kept f b = some xs → ∀ z ∈ xs, Shape w g kept z
  | 0, _, _, _, _, _, h => by simp [cells] at h
  | f+1, b, i, xs, hb, hi, h => by
    unfold cells at h
    split at h
    · simp at h; subst h; simp
    · cases ec : cells w g L H kept f (2*b) with
      | none => simp [ec] at h
      | some rest =>
        simp only [ec, Option.map_some, Option.some.injEq] at h
        have ih := cells_shape wp f (2*b) (i+1) rest (by rw [hb, pow_succ]; ring) (by omega) ec
        subst h
        split
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · have b2 : 2 ≤ b := by
              have := Nat.one_le_two_pow (n := i)
              have h2 : 2 ≤ 2^i := by
                calc 2 = 2^1 := by norm_num
                  _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
              rw [hb]; nlinarith
            rename_i hk
            simp only [keepP, Bool.and_eq_true, decide_eq_true_eq] at hk
            exact ⟨rfl, rfl, rfl, hk.1.1, le_refl 1, jump_pos _, i, hi, by show b - 1 + 1 = 2^i*w; omega⟩
          · exact ih z hz
        · exact ih

theorem cells_complete {w g L H : ℕ} {kept : List ℕ} :
    ∀ f b i xs, b = 2^i*w → cells w g L H kept f b = some xs → ∀ i', i ≤ i' →
      2^i'*w - 1 < H → keepP L H (2^i'*w - 1) = true →
      ∃ z ∈ xs, z.p = 2^i'*w - 1 ∧ z.w = w ∧ z.kept = kept ∧ z.g = g
  | 0, _, _, _, _, h => by simp [cells] at h
  | f+1, b, i, xs, hb, h => by
    intro i' hii hH hk
    unfold cells at h
    split at h
    · rename_i big
      exfalso
      have : b ≤ 2^i'*w := by rw [hb]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hii)
      omega
    · cases ec : cells w g L H kept f (2*b) with
      | none => simp [ec] at h
      | some rest =>
        simp only [ec, Option.map_some, Option.some.injEq] at h
        subst h
        rcases Nat.eq_or_lt_of_le hii with eq|lt
        · subst eq
          rw [← hb] at hk ⊢
          simp only [hk, if_true]
          exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
        · obtain ⟨z,hz,e⟩ := cells_complete f (2*b) (i+1) rest (by rw [hb, pow_succ]; ring) ec i' (by omega) hH hk
          split
          · exact ⟨z, List.mem_cons_of_mem _ hz, e⟩
          · exact ⟨z, hz, e⟩

theorem entries_shape {r : RowData} {w g L H : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (wp : 0 < w) (out : entries r w g L H kept = some xs) :
    ∀ z ∈ xs, Shape w g kept z := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hmem,hk⟩ := List.mem_filter.mp hu
    simp only [keepP, Bool.and_eq_true, decide_eq_true_eq] at hk
    have val := ok
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
    have hj := val.2 u hmem
    refine ⟨rfl, rfl, rfl, hk.1.1, ?_, ?_, u/4+1, by omega, ?_⟩
    · simp only [hitJump]; omega
    · simp only [hj, le_refl]
    · simp only [hitPrime, yes.1]
      have : 1 ≤ 2^(u/4+1)*w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
  · exact cells_shape wp 128 (2*w) 1 xs (by ring) le_rfl out

theorem entries_complete {r : RowData} {w g L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w g L H kept = some xs) :
    ∃ z ∈ xs, z.p = p ∧ z.w = w ∧ z.kept = kept ∧ z.g = g := by
  have hk : keepP L H p = true := by
    simp only [keepP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.two_le, lo, hi⟩, Or.inr nf⟩
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨tag,cap⟩ := yes
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r.k+1 ≤ j+1))
      omega
    have peq : 2^j*(2*r.w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    have mem := verifyRow_sound r.k (2*r.w) r.cert j small ok.1 (peq ▸ hp)
    rw [peq] at mem
    obtain ⟨z,hz,val⟩ := List.mem_map.mp mem
    refine ⟨_, List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by rw [val]; exact hk⟩, rfl⟩, val, rfl, rfl, rfl⟩
  · have e : p = 2^i*w - 1 := by omega
    rw [e] at hk hi ⊢
    obtain ⟨z,hz,h⟩ := cells_complete 128 (2*w) 1 xs (by ring) out i ip hi hk
    exact ⟨z,hz,h⟩

def gather (f : ℕ → ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,g,kept => f d g kept
  | c::cs,d,g,kept => do
    let left ← gather f H cs d g (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) (if d = 1 then c else min g c) kept
    return left ++ right

theorem gather_sound {f : ℕ → ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d g w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d g kept = some xs →
      ∃ g' ys, f (d*w) g' (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,g,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨g,xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,g,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d g (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) (if d = 1 then c else min g c) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨g',ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨g',ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) (if d = 1 then c else min g c) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨g',ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨g',ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

theorem gather_agree {f : ℕ → ℕ → List ℕ → Option (List Entry)} (H : ℕ) (S : List ℕ) (Q : Entry → Prop)
    (leaf : ∀ d g kept xs, 0 < d → (d = 1 ∨ (g ∈ S ∧ g ∣ d)) → f d g kept = some xs → ∀ e ∈ xs, Q e) :
    ∀ O d g kept xs, (∀ c ∈ O, c ∈ S ∧ 1 < c) → 0 < d → (d = 1 ∨ (g ∈ S ∧ g ∣ d)) →
      gather f H O d g kept = some xs → ∀ e ∈ xs, Q e
  | [],d,g,kept,xs,_,dp,inv,yes => leaf d g kept xs dp inv yes
  | c::cs,d,g,kept,xs,hO,dp,inv,yes => by
    intro e he
    have hc := hO c List.mem_cons_self
    have hcs : ∀ z ∈ cs, z ∈ S ∧ 1 < z := fun z hz => hO z (List.mem_cons_of_mem _ hz)
    have inv' : c*d = 1 ∨ ((if d = 1 then c else min g c) ∈ S ∧ (if d = 1 then c else min g c) ∣ c*d) := by
      right
      split
      · exact ⟨hc.1, dvd_mul_right _ _⟩
      · rename_i hd
        rcases inv with h|⟨gS,gd⟩
        · exact absurd h hd
        · rcases min_choice g c with m|m <;> rw [m]
          · exact ⟨gS, Dvd.dvd.mul_left gd c⟩
          · exact ⟨hc.1, dvd_mul_right _ _⟩
    have dp' : 0 < c*d := Nat.mul_pos (by omega) dp
    cases el : gather f H cs d g (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H S Q leaf cs d g (c::kept) l hcs dp inv el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) (if d = 1 then c else min g c) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H S Q leaf cs d g (c::kept) l hcs dp inv el e)
            (gather_agree H S Q leaf cs (c*d) _ kept r hcs dp' inv' er e)

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w g kept => entries (pool w) w g L H kept) H O 1 0 []

def Good (O : List ℕ) (z : Entry) : Prop :=
  2 ≤ z.p ∧ 1 ≤ z.j ∧ z.j ≤ jump z.p ∧ (∃ i, 1 ≤ i ∧ z.p + 1 = 2^i * z.w) ∧
    (z.w = 1 ∨ (z.g ∈ O ∧ z.g ∣ z.w))

theorem collect_good {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid = true)
    {L H : ℕ} {O : List ℕ} (hO : ∀ c ∈ O, 1 < c) {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ z ∈ xs, Good O z := by
  apply gather_agree H O (Good O) _ O 1 0 [] xs (fun c h => ⟨h, hO c h⟩) Nat.one_pos (Or.inl rfl) yes
  intro d g kept ys dp inv out z hz
  obtain ⟨hw,hg,_,p2,j1,jj,ex⟩ := entries_shape (ok d) dp out z hz
  refine ⟨p2, j1, jj, by rw [hw]; exact ex, ?_⟩
  rw [hw, hg]; exact inv

theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid = true)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    ∃ z ∈ xs, z.p = p ∧ z.w = w ∧ z.kept = F.reverse := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at b
  have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨g',ys,ey,sub⟩ := gather_sound pos sp le yes
  simp only [one_mul,List.append_nil] at ey
  obtain ⟨z,hz,h1,h2,h3,_⟩ := entries_complete (valid w) ip eq hp lo hi nf ey
  exact ⟨z, sub z hz, h1, h2, h3⟩
structure Grp where
  r : ℕ
  c : ℕ
  a : ℕ
  b : ℕ
  a2 : ℕ
  b2 : ℕ

def v1 (z : Entry) : ℕ := z.j*(z.p+1)
def v2 (z : Entry) : ℕ := z.j*z.p-1

def bumpOne (r x1 x2 : ℕ) (x : Grp) : Grp :=
  if x.r = r then
    (if x.a * x2 < x1 * x.b then ⟨x.r,x.c,x1,x2,x.a,x.b⟩ else
      if x.a2 * x2 < x1 * x.b2 then ⟨x.r,x.c,x.a,x.b,x1,x2⟩ else x)
  else x
def bumpG (r x1 x2 : ℕ) (G : List Grp) : List Grp := G.map (bumpOne r x1 x2)
def hasG (r : ℕ) (G : List Grp) : Bool := G.any (fun x => x.r == r)
def gA (G : List Grp) : ℕ := (G.map (fun x => x.a * x.a2^(x.c-1))).prod
def gB (G : List Grp) : ℕ := (G.map (fun x => x.b * x.b2^(x.c-1))).prod
def keysOf (O : List ℕ) : List ℕ := O.dedup.filter (fun r => r ≠ 2)
def initG (O : List ℕ) (H : ℕ) : List Grp := (keysOf O).map (fun r => ⟨r, O.count r, H+1, H-1, H+1, H-1⟩)

def sameE (a : Entry) : Option Entry → Bool
  | none => false
  | some b => a.p == b.p && a.w == b.w && a.j == b.j && a.g == b.g && a.kept == b.kept

theorem sameE_eq {a : Entry} : ∀ {b : Option Entry}, sameE a b = true → b = some a
  | none, h => by simp [sameE] at h
  | some b, h => by
    simp only [sameE, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    cases a; cases b; simp_all

def sweep (test : Entry → Bool) (U : ℕ) : List Entry → Option Entry → List Grp → ℕ → ℕ → Bool → Bool
  | [], _, _, _, _, _ => true
  | z::zs, prev, G, X, Y, ok =>
    if sameE z prev then sweep test U zs prev G X Y ok else
      let mers := z.w == 1
      let ok' := ok && (mers || hasG z.g G)
      let G' := if mers then G else bumpG z.g (v1 z) (v2 z) G
      let X' := if mers then X * v2 z else X
      let Y' := if mers then Y * v1 z else Y
      (decide (U ≤ z.p) || (ok' && decide (Y' * gA G' < X' * gB G')) || test z) &&
        sweep test U zs (some z) G' X' Y' ok'

def GrpOk (H : ℕ) (O : List ℕ) (x : Grp) : Prop :=
  x.c = O.count x.r ∧ 0 < x.b ∧ 0 < x.b2 ∧ (H+1) * x.b2 ≤ (H-1) * x.a2 ∧ x.a2 * x.b ≤ x.a * x.b2

def Inv (H X0 Y0 : ℕ) (O : List ℕ) (done : List Entry) (G : List Grp) (X Y : ℕ) (ok : Bool) : Prop :=
  ok = true →
    G.map Grp.r = keysOf O ∧
    (∀ x ∈ G, GrpOk H O x) ∧
    (∀ z ∈ done, z.w ≠ 1 → ∃ x ∈ G, x.r = z.g) ∧
    (∀ x ∈ G, ∃ ps, ∀ z ∈ done, z.w ≠ 1 → z.g = x.r →
        v1 z * x.b ≤ x.a * v2 z ∧ (z.p ≠ ps → v1 z * x.b2 ≤ x.a2 * v2 z)) ∧
    (∃ Ms : List Entry, (∀ z ∈ done, z.w = 1 → z ∈ Ms) ∧ (∀ z ∈ Ms, z ∈ done) ∧
       X = X0 * (Ms.map v2).prod ∧ Y = Y0 * (Ms.map v1).prod)

theorem inv_init (H X0 Y0 : ℕ) (O : List ℕ) (hH : 2 ≤ H) : Inv H X0 Y0 O [] (initG O H) X0 Y0 true := by
  intro _
  refine ⟨?_, ?_, by simp, ?_, ⟨[], by simp, by simp, by simp, by simp⟩⟩
  · simp [initG, Function.comp_def]
  · intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, show 0 < H - 1 by omega, show 0 < H - 1 by omega,
      show (H+1)*(H-1) ≤ (H-1)*(H+1) by rw [mul_comm], le_refl _⟩
  · intro x _; exact ⟨0, by simp⟩

theorem inv_mono {H X0 Y0 : ℕ} {O : List ℕ} {d d' : List Entry} {G : List Grp} {X Y : ℕ} {ok : Bool}
    (h : Inv H X0 Y0 O d G X Y ok) (sub : ∀ z ∈ d', z ∈ d) (sub2 : ∀ z ∈ d, z ∈ d') :
    Inv H X0 Y0 O d' G X Y ok := by
  intro hok
  obtain ⟨k,gr,mem,fac,Ms,m1,m2,m3,m4⟩ := h hok
  refine ⟨k, gr, fun z hz => mem z (sub z hz), ?_, Ms, fun z hz => m1 z (sub z hz), fun z hz => sub2 z (m2 z hz), m3, m4⟩
  intro x hx
  obtain ⟨ps,hps⟩ := fac x hx
  exact ⟨ps, fun z hz => hps z (sub z hz)⟩

theorem v2_pos {z : Entry} (hp : 2 ≤ z.p) (hj : 1 ≤ z.j) : 0 < v2 z := by
  unfold v2
  have := Nat.mul_le_mul hj hp
  omega

theorem bump_ok {H : ℕ} {O : List ℕ} {x : Grp} (hx : GrpOk H O x) (r x1 x2 : ℕ) (p2 : 0 < x2) :
    GrpOk H O (bumpOne r x1 x2 x) := by
  obtain ⟨c1,b1,b2,w2,m12⟩ := hx
  unfold bumpOne
  split
  · split
    · rename_i _ hb
      refine ⟨c1, p2, b1, ?_, Nat.le_of_lt (by simpa [mul_comm] using hb)⟩
      have : (H+1) * x.b * x.b2 ≤ (H-1) * x.a * x.b2 := by
        calc (H+1) * x.b * x.b2 = ((H+1) * x.b2) * x.b := by ring
          _ ≤ ((H-1) * x.a2) * x.b := Nat.mul_le_mul_right _ w2
          _ = (H-1) * (x.a2 * x.b) := by ring
          _ ≤ (H-1) * (x.a * x.b2) := Nat.mul_le_mul_left _ m12
          _ = (H-1) * x.a * x.b2 := by ring
      exact Nat.le_of_mul_le_mul_right this b2
    · split
      · rename_i _ hb1 hb
        refine ⟨c1, b1, p2, ?_, ?_⟩
        · have : (H+1) * x2 * x.b2 ≤ (H-1) * x1 * x.b2 := by
            calc (H+1) * x2 * x.b2 = ((H+1) * x.b2) * x2 := by ring
              _ ≤ ((H-1) * x.a2) * x2 := Nat.mul_le_mul_right _ w2
              _ = (H-1) * (x.a2 * x2) := by ring
              _ ≤ (H-1) * (x1 * x.b2) := Nat.mul_le_mul_left _ (Nat.le_of_lt hb)
              _ = (H-1) * x1 * x.b2 := by ring
          exact Nat.le_of_mul_le_mul_right this b2
        · simp only [not_lt] at hb1; simpa [mul_comm] using hb1
      · exact ⟨c1,b1,b2,w2,m12⟩
  · exact ⟨c1,b1,b2,w2,m12⟩

theorem bump_r (r x1 x2 : ℕ) (x : Grp) : (bumpOne r x1 x2 x).r = x.r := by
  unfold bumpOne; split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem bump_val {x : Grp} (b1 : 0 < x.b) (b2 : 0 < x.b2) (z : Entry) (p2 : 0 < v2 z) (d : List Entry)
    (ps : ℕ) (hps : ∀ y ∈ d, y.w ≠ 1 → y.g = x.r → v1 y * x.b ≤ x.a * v2 y ∧ (y.p ≠ ps → v1 y * x.b2 ≤ x.a2 * v2 y)) :
    ∃ ps', ∀ y ∈ z :: d, y.w ≠ 1 → y.g = (bumpOne z.g (v1 z) (v2 z) x).r →
      v1 y * (bumpOne z.g (v1 z) (v2 z) x).b ≤ (bumpOne z.g (v1 z) (v2 z) x).a * v2 y ∧
      (y.p ≠ ps' → v1 y * (bumpOne z.g (v1 z) (v2 z) x).b2 ≤ (bumpOne z.g (v1 z) (v2 z) x).a2 * v2 y) := by
  by_cases hr : x.r = z.g
  · by_cases h1 : x.a * v2 z < v1 z * x.b
    · have e : bumpOne z.g (v1 z) (v2 z) x = ⟨x.r,x.c,v1 z,v2 z,x.a,x.b⟩ := by simp [bumpOne, hr, h1]
      rw [e]
      refine ⟨z.p, ?_⟩
      intro y hy hw hg
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨le_of_eq (by ring), fun h => absurd rfl h⟩
      · obtain ⟨u1,_⟩ := hps y hy hw hg
        refine ⟨?_, fun _ => u1⟩
        have : v1 y * v2 z * x.b ≤ v1 z * v2 y * x.b := by
          calc v1 y * v2 z * x.b = (v1 y * x.b) * v2 z := by ring
            _ ≤ (x.a * v2 y) * v2 z := Nat.mul_le_mul_right _ u1
            _ = (x.a * v2 z) * v2 y := by ring
            _ ≤ (v1 z * x.b) * v2 y := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
            _ = v1 z * v2 y * x.b := by ring
        exact Nat.le_of_mul_le_mul_right this b1
    · by_cases h2 : x.a2 * v2 z < v1 z * x.b2
      · have e : bumpOne z.g (v1 z) (v2 z) x = ⟨x.r,x.c,x.a,x.b,v1 z,v2 z⟩ := by simp [bumpOne, hr, h1, h2]
        rw [e]
        refine ⟨ps, ?_⟩
        intro y hy hw hg
        rcases List.mem_cons.mp hy with rfl|hy
        · simp only [not_lt] at h1
          exact ⟨by simpa [mul_comm] using h1, fun _ => le_of_eq (by ring)⟩
        · obtain ⟨u1,u2⟩ := hps y hy hw hg
          refine ⟨u1, fun hne => ?_⟩
          have u := u2 hne
          have : v1 y * v2 z * x.b2 ≤ v1 z * v2 y * x.b2 := by
            calc v1 y * v2 z * x.b2 = (v1 y * x.b2) * v2 z := by ring
              _ ≤ (x.a2 * v2 y) * v2 z := Nat.mul_le_mul_right _ u
              _ = (x.a2 * v2 z) * v2 y := by ring
              _ ≤ (v1 z * x.b2) * v2 y := Nat.mul_le_mul_right _ (Nat.le_of_lt h2)
              _ = v1 z * v2 y * x.b2 := by ring
          exact Nat.le_of_mul_le_mul_right this b2
      · have e : bumpOne z.g (v1 z) (v2 z) x = x := by simp [bumpOne, hr, h1, h2]
        rw [e]
        refine ⟨ps, ?_⟩
        intro y hy hw hg
        rcases List.mem_cons.mp hy with rfl|hy
        · simp only [not_lt] at h1 h2
          exact ⟨by simpa [mul_comm] using h1, fun _ => by simpa [mul_comm] using h2⟩
        · exact hps y hy hw hg
  · have e : bumpOne z.g (v1 z) (v2 z) x = x := by simp [bumpOne, hr]
    rw [e]
    refine ⟨ps, ?_⟩
    intro y hy hw hg
    rcases List.mem_cons.mp hy with rfl|hy
    · exact absurd hg.symm hr
    · exact hps y hy hw hg

theorem inv_step {H X0 Y0 : ℕ} {O : List ℕ} {d : List Entry} {G : List Grp} {X Y : ℕ} {ok : Bool}
    (h : Inv H X0 Y0 O d G X Y ok) (z : Entry) (hp : 2 ≤ z.p) (hj : 1 ≤ z.j) :
    Inv H X0 Y0 O (z::d) (if (z.w == 1) = true then G else bumpG z.g (v1 z) (v2 z) G)
      (if (z.w == 1) = true then X * v2 z else X) (if (z.w == 1) = true then Y * v1 z else Y)
      (ok && ((z.w == 1) || hasG z.g G)) := by
  intro hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨k,gr,mem,fac,Ms,m1,m2,m3,m4⟩ := h hok.1
  have p2 := v2_pos hp hj
  by_cases hm : z.w = 1
  · simp only [hm, beq_self_eq_true, if_true]
    refine ⟨k, gr, ?_, ?_, z::Ms, ?_, ?_, ?_, ?_⟩
    · intro y hy hw
      rcases List.mem_cons.mp hy with rfl|hy
      · exact absurd hm hw
      · exact mem y hy hw
    · intro x hx
      obtain ⟨ps,hps⟩ := fac x hx
      refine ⟨ps, fun y hy hw hg => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact absurd hm hw
      · exact hps y hy hw hg
    · intro y hy hw
      rcases List.mem_cons.mp hy with rfl|hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (m1 y hy hw)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (m2 y hy)
    · simp only [List.map_cons, List.prod_cons, m3]; ring
    · simp only [List.map_cons, List.prod_cons, m4]; ring
  · have hw : (z.w == 1) = false := by simpa using hm
    simp only [hw, Bool.false_eq_true, if_false]
    have hg := hok.2.resolve_left hm
    simp only [hasG, List.any_eq_true, beq_iff_eq] at hg
    obtain ⟨x0,hx0,ex0⟩ := hg
    refine ⟨?_, ?_, ?_, ?_, Ms, ?_, ?_, m3, m4⟩
    · rw [← k]; unfold bumpG; rw [List.map_map]
      apply List.map_congr_left; intro x _; exact bump_r _ _ _ x
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact bump_ok (gr x hx) _ _ _ p2
    · intro y hy hyw
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_, List.mem_map.mpr ⟨x0,hx0,rfl⟩, by rw [bump_r]; exact ex0⟩
      · obtain ⟨x,hx,ex⟩ := mem y hy hyw
        exact ⟨_, List.mem_map.mpr ⟨x,hx,rfl⟩, by rw [bump_r]; exact ex⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨ps,hps⟩ := fac x hx
      exact bump_val (gr x hx).2.1 (gr x hx).2.2.1 z p2 d ps hps
    · intro y hy hyw
      rcases List.mem_cons.mp hy with rfl|hy
      · exact absurd hyw hm
      · exact m1 y hy hyw
    · intro y hy; exact List.mem_cons_of_mem _ (m2 y hy)
theorem cw_le_val {z : Entry} (hp : 2 ≤ z.p) (hj : 1 ≤ z.j) (hJ : z.j ≤ jump z.p) :
    chainWeight z.p ≤ (v1 z : ℚ) / (v2 z) := by
  rw [chain_ratio hp]
  have J1 := jump_pos z.p
  have a1 : 2 ≤ jump z.p * z.p := (Nat.le_mul_of_pos_left _ J1).trans' hp
  have a2 : 2 ≤ z.j * z.p := (Nat.le_mul_of_pos_left _ hj).trans' hp
  unfold v1 v2
  push_cast [Nat.cast_sub (by omega : 1 ≤ jump z.p * z.p), Nat.cast_sub (by omega : 1 ≤ z.j * z.p)]
  have b1 : (2:ℚ) ≤ (jump z.p:ℚ) * z.p := by exact_mod_cast a1
  have b2 : (2:ℚ) ≤ (z.j:ℚ) * z.p := by exact_mod_cast a2
  have c1 : (z.j:ℚ) ≤ jump z.p := by exact_mod_cast hJ
  have c0 : (0:ℚ) ≤ z.p := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem list_ratio (Ms : List Entry) (ok : ∀ z ∈ Ms, 2 ≤ z.p ∧ 1 ≤ z.j ∧ z.j ≤ jump z.p) :
    ((Ms.map Entry.p).map chainWeight).prod ≤ ((Ms.map v1).prod : ℚ) / ((Ms.map v2).prod : ℚ) := by
  induction Ms with
  | nil => simp
  | cons z zs ih =>
    have hz := ok z List.mem_cons_self
    have rest := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    have v := cw_le_val hz.1 hz.2.1 hz.2.2
    have p2 : (0:ℚ) < v2 z := by exact_mod_cast v2_pos hz.1 hz.2.1
    have n0 : 0 ≤ ((zs.map Entry.p).map chainWeight).prod := List.prod_nonneg (fun a ha => by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact zero_le_one.trans (chain_one (ok y (List.mem_cons_of_mem _ hy)).1))
    calc chainWeight z.p * ((zs.map Entry.p).map chainWeight).prod
        ≤ ((v1 z:ℚ)/(v2 z)) * (((zs.map v1).prod : ℚ) / ((zs.map v2).prod : ℚ)) :=
          mul_le_mul v rest n0 (div_nonneg (by positivity) (by positivity))
      _ = _ := by rw [div_mul_div_comm]

theorem group_ratio (G : List Grp) (pos : ∀ x ∈ G, 0 < x.b ∧ 0 < x.b2) :
    (G.map (fun x => ((x.a:ℚ)/x.b) * ((x.a2:ℚ)/x.b2)^(x.c-1))).prod = ((gA G : ℕ) : ℚ) / ((gB G : ℕ) : ℚ) := by
  induction G with
  | nil => simp [gA, gB]
  | cons x xs ih =>
    have rest := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, gA, gB, Nat.cast_mul, Nat.cast_pow] at rest ⊢
    rw [rest, div_pow, div_mul_div_comm, div_mul_div_comm]

theorem bound_contra {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} (s : Feasible R O N A B) (high : 5 ≤ H)
    {done : List Entry} {G : List Grp} {X Y : ℕ}
    (inv : Inv H (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) O done G X Y true) (gd : ∀ z ∈ done, Good O z)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬ r ∣ q+1) → ∃ z ∈ done, z.p = q) :
    X * gB G ≤ Y * gA G := by
  classical
  obtain ⟨k,gr,mem,fac,Ms,m1,m2,m3,m4⟩ := inv rfl
  have nodupG : (G.map Grp.r).Nodup := by rw [k]; exact (List.nodup_dedup O).filter _
  have chx : ∀ x ∈ G, ∀ h : ∃ y ∈ G, y.r = x.r, Classical.choose h = x := fun x hx h =>
    List.inj_on_of_nodup_map nodupG (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
  let Mf : ℕ → ℚ := fun r => if h : ∃ x ∈ G, x.r = r then ((Classical.choose h).a : ℚ) / (Classical.choose h).b else 1
  let Mg : ℕ → ℚ := fun r => if h : ∃ x ∈ G, x.r = r then ((Classical.choose h).a2 : ℚ) / (Classical.choose h).b2 else 1
  let star : ℕ → ℕ := fun r => if h : ∃ x ∈ G, x.r = r then Classical.choose (fac _ (Classical.choose_spec h).1) else 0
  have Mfx : ∀ x ∈ G, Mf x.r = (x.a:ℚ)/x.b := by
    intro x hx
    have h : ∃ y ∈ G, y.r = x.r := ⟨x,hx,rfl⟩
    simp only [Mf, dif_pos h, chx x hx h]
  have Mgx : ∀ x ∈ G, Mg x.r = (x.a2:ℚ)/x.b2 := by
    intro x hx
    have h : ∃ y ∈ G, y.r = x.r := ⟨x,hx,rfl⟩
    simp only [Mg, dif_pos h, chx x hx h]
  have hH1 : (0:ℚ) < (H:ℚ) - 1 := by have : (5:ℚ) ≤ H := (by exact_mod_cast high); linarith
  have wle : ∀ x ∈ G, weight H ≤ (x.a2:ℚ)/x.b2 ∧ (x.a2:ℚ)/x.b2 ≤ (x.a:ℚ)/x.b := by
    intro x hx
    obtain ⟨_,b0,b20,w0,m12⟩ := gr x hx
    have w0' : ((H:ℚ)+1) * x.b2 ≤ ((H:ℚ)-1) * x.a2 := by
      have := (Nat.cast_le (α:=ℚ)).mpr w0
      push_cast [Nat.cast_sub (by omega : 1 ≤ H)] at this
      linarith
    constructor
    · unfold weight
      rw [div_le_div_iff₀ hH1 (by exact_mod_cast b20)]
      linarith
    · rw [div_le_div_iff₀ (by exact_mod_cast b20) (by exact_mod_cast b0)]
      exact_mod_cast m12
  have memG : ∀ r ∈ keysOf O, ∃ x ∈ G, x.r = r := by
    intro r hr
    rw [← k] at hr
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hr
    exact ⟨x,hx,e⟩
  have Mw : ∀ r ∈ keysOf O, weight H ≤ Mg r ∧ Mg r ≤ Mf r := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := memG r hr
    rw [Mfx x hx, Mgx x hx]; exact wle x hx
  have keys : ∀ r ∈ O, r ≠ 2 → r ∈ keysOf O := by
    intro r hr h2
    simp only [keysOf, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨hr, h2⟩
  have nd : (keysOf O).Nodup := (List.nodup_dedup O).filter _
  have cpM : ∀ q ∈ Ms.map Entry.p, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact (gd z (m2 z hz)).1
  have cover' : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬ r ∣ q+1) →
      q ∈ Ms.map Entry.p ∨ ∃ r ∈ keysOf O, r ∈ O ∧ r ≠ 2 ∧ r ∣ q+1 ∧ chainWeight q ≤ Mf r ∧
        (q ≠ star r → chainWeight q ≤ Mg r) := by
    intro q hq hH hn
    obtain ⟨z,hz,rfl⟩ := cover q hq hH hn
    by_cases hw : z.w = 1
    · exact Or.inl (List.mem_map.mpr ⟨z, m1 z hz hw, rfl⟩)
    · right
      obtain ⟨x,hx,ex⟩ := mem z hz hw
      obtain ⟨p2,j1,jj,⟨i,_,eqi⟩,hg⟩ := gd z hz
      obtain ⟨gO,gw⟩ := hg.resolve_left hw
      have inK : z.g ∈ keysOf O := by rw [← k, ← ex]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
      have h : ∃ y ∈ G, y.r = z.g := ⟨x,hx,ex⟩
      have hy := Classical.choose_spec h
      have sp := Classical.choose_spec (fac _ hy.1)
      obtain ⟨u1,u2⟩ := sp z hz hw hy.2.symm
      have v0 := v2_pos p2 j1
      have rat : ∀ a b : ℕ, 0 < b → v1 z * b ≤ a * v2 z → chainWeight z.p ≤ (a:ℚ)/b := by
        intro a b b0 h
        refine (cw_le_val p2 j1 jj).trans ?_
        rw [div_le_div_iff₀ (by exact_mod_cast v0) (by exact_mod_cast b0)]
        exact_mod_cast (by simpa [mul_comm] using h : v1 z * b ≤ a * v2 z)
      have gry := gr _ hy.1
      refine ⟨z.g, inK, gO, ?_, ?_, ?_, ?_⟩
      · simp only [keysOf, List.mem_filter, decide_eq_true_eq] at inK; exact inK.2
      · rw [eqi]; exact Dvd.dvd.mul_left gw _
      · simp only [Mf, dif_pos h]; exact rat _ _ gry.2.1 u1
      · intro hne
        simp only [star, dif_pos h] at hne
        simp only [Mg, dif_pos h]; exact rat _ _ gry.2.2.1 (u2 hne)
  have gb := group_bound s high (Ms.map Entry.p) cpM (keysOf O) nd Mf Mg star Mw keys cover'
  have hMs := list_ratio Ms (fun z hz => let g := gd z (m2 z hz); ⟨g.1, g.2.1, g.2.2.1⟩)
  have hG : ((keysOf O).map (fun r => Mf r * Mg r ^ (O.count r - 1))).prod = ((gA G : ℕ) : ℚ) / ((gB G : ℕ) : ℚ) := by
    rw [← k, List.map_map, ← group_ratio G (fun x hx => ⟨(gr x hx).2.1, (gr x hx).2.2.1⟩)]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, Mfx x hx, Mgx x hx, (gr x hx).1]
  rw [hG] at gb
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have gpos : 0 < gB G := List.prod_pos (fun a ha => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact Nat.mul_pos (gr x hx).2.1 (pow_pos (gr x hx).2.2.1 _))
  have p2pos : 0 < (Ms.map v2).prod := List.prod_pos (fun a ha => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have g := gd z (m2 z hz)
    exact v2_pos g.1 g.2.1)
  have hH3 : (0:ℚ) < (H:ℚ) - 3 := by have : (5:ℚ) ≤ H := (by exact_mod_cast high); linarith
  set P1 := (Ms.map v1).prod
  set P2 := (Ms.map v2).prod
  have gA0 : (0:ℚ) ≤ (gA G : ℚ) := by positivity
  have n1 : 0 ≤ (((Ms.map Entry.p).map chainWeight).prod) := List.prod_nonneg (fun a ha => by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact zero_le_one.trans (chain_one (cpM b hb)))
  have chain : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*(((P1:ℚ)/P2) * ((gA G:ℚ)/(gB G)) * (((H:ℚ)+1)/((H:ℚ)-3))) := by
    refine near'.trans (mul_le_mul_of_nonneg_left (gb.trans ?_) (by positivity))
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) hH3.le)
    exact mul_le_mul_of_nonneg_right hMs (div_nonneg gA0 (by positivity))
  have P2q : (0:ℚ) < P2 := by exact_mod_cast p2pos
  have gBq : (0:ℚ) < gB G := by exact_mod_cast gpos
  have key : (2^64*(A:ℚ)*((H:ℚ)-3)*P2) * gB G ≤ ((2^64+1)*(B:ℚ)*((H:ℚ)+1)*P1) * gA G := by
    have := mul_le_mul_of_nonneg_right chain (le_of_lt (mul_pos (mul_pos hH3 P2q) gBq))
    calc (2^64*(A:ℚ)*((H:ℚ)-3)*P2) * gB G = 2^64*(A:ℚ) * (((H:ℚ)-3)*P2*gB G) := by ring
      _ ≤ _ := this
      _ = ((2^64+1)*(B:ℚ)*((H:ℚ)+1)*P1) * gA G := by field_simp
  rw [m3, m4]
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 3 ≤ H)]
  linarith only [key]

theorem sweep_find {test : Entry → Bool} {U H X0 Y0 : ℕ} {O : List ℕ} (L0 : List Entry) (e : Entry) (hi : e.p < U)
    (good : ∀ done G X Y, Inv H X0 Y0 O done G X Y true → (∀ z ∈ done, z ∈ L0) → e ∈ done →
      (∀ z ∈ L0, e.p < z.p → z ∈ done) → X * gB G ≤ Y * gA G)
    (gd : ∀ z ∈ L0, 2 ≤ z.p ∧ 1 ≤ z.j)
    (sorted : ∀ a b, L0 = a ++ e :: b → ∀ z ∈ L0, e.p < z.p → z ∈ a) :
    ∀ zs pre prev G X Y ok, L0 = pre ++ zs → Inv H X0 Y0 O pre G X Y ok → (∀ q, prev = some q → q ∈ pre) →
      sweep test U zs prev G X Y ok = true → e ∈ zs → e ∉ pre → test e = true
  | [], _, _, _, _, _, _, _, _, _, _, he, _ => by simp at he
  | z::zs, pre, prev, G, X, Y, ok, hL, inv, hprev, run, he, hn => by
    have zin : z ∈ L0 := by rw [hL]; simp
    unfold sweep at run
    have L' : L0 = (pre ++ [z]) ++ zs := by simp [hL]
    by_cases hs : sameE z prev = true
    · rw [if_pos hs] at run
      have zpre : z ∈ pre := hprev z (sameE_eq hs)
      have hez : z ≠ e := fun h => hn (h ▸ zpre)
      have he' : e ∈ zs := (List.mem_cons.mp he).resolve_left (Ne.symm hez)
      exact sweep_find L0 e hi good gd sorted zs (pre ++ [z]) prev G X Y ok L'
        (inv_mono inv (fun y hy => by
            rcases List.mem_append.mp hy with hy|hy
            · exact hy
            · rw [List.mem_singleton.mp hy]; exact zpre)
          (fun y hy => List.mem_append_left _ hy))
        (fun q hq => List.mem_append_left _ (hprev q hq)) run he'
        (fun h => by
          rcases List.mem_append.mp h with h|h
          · exact hn h
          · exact hez (List.mem_singleton.mp h).symm)
    · rw [if_neg hs] at run
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at run
      obtain ⟨now,rest⟩ := run
      have inv' := inv_step inv z (gd z zin).1 (gd z zin).2
      by_cases hez : z = e
      · subst hez
        rcases now with (bad|chk)|t
        · exact absurd bad (not_le_of_gt hi)
        · exfalso
          obtain ⟨okt,lt⟩ := chk
          have bnd := good _ _ _ _ (fun _ => inv' (by simp only [Bool.and_eq_true, Bool.or_eq_true]; exact okt))
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl|hy
              · exact zin
              · rw [hL]; exact List.mem_append_left _ hy)
            List.mem_cons_self
            (fun y hy hlt => List.mem_cons_of_mem _ (sorted pre zs hL y hy hlt))
          exact absurd bnd (not_le_of_gt lt)
        · exact t
      · have he' : e ∈ zs := (List.mem_cons.mp he).resolve_left (Ne.symm hez)
        exact sweep_find L0 e hi good gd sorted zs (pre ++ [z]) (some z) _ _ _ _ L'
          (inv_mono inv' (fun y hy => by
              rcases List.mem_append.mp hy with hy|hy
              · exact List.mem_cons_of_mem _ hy
              · rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl|hy
              · exact List.mem_append_right _ (List.mem_singleton_self _)
              · exact List.mem_append_left _ hy))
          (fun q hq => by
            cases hq
            exact List.mem_append_right _ (List.mem_singleton_self _)) rest he'
          (fun h => by
            rcases List.mem_append.mp h with h|h
            · exact hn h
            · exact hez (List.mem_singleton.mp h).symm)
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

def ordered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 3*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      decide (B*(2^64+1) < A*2^64) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) none (initG O H) (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) true)

theorem ordered_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, ordered pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [ordered] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 3*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [ordered,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) none (initG O H) (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) true) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have gt1 : ∀ c ∈ O, 1<c := fun c h => (s.reserves c h).one_lt
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      let L0 := cs.insertionSort descending
      have perm := List.perm_insertionSort descending cs
      have inL0 {z : Entry} : z ∈ L0 ↔ z ∈ cs := perm.mem_iff
      have goodAll : ∀ z ∈ L0, Good O z := fun z hz => collect_good valid gt1 ec z (inL0.mp hz)
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      obtain ⟨e,he,ep,ew,ek⟩ := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      have hiE : e.p < U := ep ▸ hi
      have sorted : ∀ a b, L0 = a ++ e :: b → ∀ z ∈ L0, e.p < z.p → z ∈ a := by
        intro a b hab z hz hlt
        have srt := List.pairwise_insertionSort descending cs
        change List.Pairwise descending L0 at srt
        rw [hab] at srt hz
        obtain ⟨_,right,_⟩ := List.pairwise_append.mp srt
        rcases List.mem_append.mp hz with h|h
        · exact h
        · rcases List.mem_cons.mp h with rfl|h
          · exact absurd hlt (lt_irrefl _)
          · exact absurd ((List.pairwise_cons.mp right).1 z h) (not_le_of_gt hlt)
      have good : ∀ done G X Y, Inv H (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) O done G X Y true →
          (∀ z ∈ done, z ∈ L0) → e ∈ done → (∀ z ∈ L0, e.p < z.p → z ∈ done) → X * gB G ≤ Y * gA G := by
        intro done G X Y inv sub ein above
        apply bound_contra s high inv (fun z hz => goodAll z (sub z hz))
        intro q hq hH hn
        obtain ⟨i',w',F',ip',sp',eq'⟩ := shape_no_internal s hq hn
        obtain ⟨z,hz,zp,_,_⟩ := collect_complete valid pos sp' ip' eq' (s.primes q hq).1 (lb q hq) hH (free q hq) ec
        rcases Nat.eq_or_lt_of_le (least q hq) with h|h
        · exact ⟨e, ein, by rw [ep]; exact h⟩
        · exact ⟨z, above z (inL0.mpr hz) (by rw [ep, zp]; exact h), zp⟩
      have recur := sweep_find (test := fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
        L0 e hiE good (fun z hz => ⟨(goodAll z hz).1, (goodAll z hz).2.1⟩) sorted L0 [] none _ _ _ true rfl
        (inv_init H _ _ O (by omega)) (fun q hq => by cases hq) pass (inL0.mpr he) (by simp)
      have d := ordered_sound pool valid cut closed k _ _ _ recur
      rw [ep, ew, ek] at d
      exact d _ (next_dyadic s hp least sp eq)
theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

noncomputable def appF (xs ys : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) ys (fun x _ ih => x :: ih) xs
theorem appF_eq (xs ys : List Entry) : appF xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appF] at ih ⊢; simp [ih]

noncomputable def keepPF (L H p : ℕ) : Bool :=
  Nat.ble 2 p && (Nat.ble L p && Nat.blt p H) && (Nat.blt 547 p || !(Nat.beq p 47 || (Nat.beq p 61 || (Nat.beq p 137 || (Nat.beq p 547)))))
theorem keepPF_eq (L H p : ℕ) : keepPF L H p = keepP L H p := by
  simp only [keepPF, keepP, fixed, Finset.mem_insert, Finset.mem_singleton, blt_dec, ble_dec, beq_dec]
  simp only [Bool.decide_and, Bool.decide_or, Bool.not_or, decide_not]

noncomputable def hitsF (rw w g L H : ℕ) (kept : List ℕ) (hs : List ℕ) : List Entry :=
  List.rec (motive := fun _ => List Entry) [] (fun z _ ih =>
       cond (keepPF L H (hitPrime rw z)) (⟨hitPrime rw z, w, kept, hitJump z, g⟩ :: ih) ih) hs
theorem hitsF_eq (rw w g L H : ℕ) (kept hs : List ℕ) :
    hitsF rw w g L H kept hs = (hs.filter (fun z => keepP L H (hitPrime rw z))).map
      (fun z => (⟨hitPrime rw z,w,kept,hitJump z,g⟩ : Entry)) := by
  induction hs with
  | nil => rfl
  | cons z zs ih =>
    simp only [hitsF] at ih ⊢
    rw [List.filter_cons, keepPF_eq]
    split
    · rename_i hk; simp only [hk, cond_true, List.map_cons, ih]
    · rename_i hk; simp only [Bool.not_eq_true] at hk; simp only [hk, cond_false, ih]

noncomputable def cellsF (w g L H : ℕ) (kept : List ℕ) (f : ℕ) : ℕ → Option (List Entry) :=
  Nat.rec (motive := fun _ => ℕ → Option (List Entry)) (fun _ => none)
    (fun _ ih b => cond (Nat.ble H (b-1)) (some [])
      (Option.rec none (fun rest => some (cond (keepPF L H (b-1)) (⟨b-1,w,kept,1,g⟩ :: rest) rest)) (ih (2*b)))) f
theorem cellsF_eq (w g L H : ℕ) (kept : List ℕ) : ∀ f b, cellsF w g L H kept f b = cells w g L H kept f b
  | 0, b => rfl
  | f+1, b => by
    have e : cellsF w g L H kept (f+1) b = cond (Nat.ble H (b-1)) (some [])
      (Option.rec none (fun rest => some (cond (keepPF L H (b-1)) (⟨b-1,w,kept,1,g⟩ :: rest) rest))
        (cellsF w g L H kept f (2*b))) := rfl
    rw [e, cellsF_eq w g L H kept f (2*b), cells, ble_dec]
    by_cases h : H ≤ b - 1
    · simp [h]
    · simp only [h, decide_false, cond_false, if_false]
      cases cells w g L H kept f (2*b) with
      | none => rfl
      | some rest => simp only [Option.map_some, keepPF_eq, Bool.cond_eq_ite]

noncomputable def entF (r : RowData) (w g L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  cond (Nat.beq r.w w && Nat.blt H (2^(r.k+1)*w)) (some (hitsF r.w w g L H kept r.hits)) (cellsF w g L H kept 128 (2*w))
theorem entF_eq (r : RowData) (w g L H : ℕ) (kept : List ℕ) : entF r w g L H kept = entries r w g L H kept := by
  unfold entF entries rowEntries
  rw [hitsF_eq, cellsF_eq]
  simp only [blt_dec, beq_dec, Bool.cond_eq_ite, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]

noncomputable def gatherF (f : ℕ → ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → ℕ → List ℕ → Option (List Entry) :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Option (List Entry)) (fun d g kept => f d g kept)
    (fun c _ ih d g kept => Option.rec none (fun left =>
        cond (Nat.blt H (2*(c*d))) (some left)
          (Option.rec none (fun right => some (appF left right)) (ih (c*d) (cond (Nat.beq d 1) c (min g c)) kept))) (ih d g (c::kept))) O
theorem gatherF_eq (f : ℕ → ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    ∀ (O : List ℕ) (d g : ℕ) (kept : List ℕ), gatherF f H O d g kept = gather f H O d g kept
  | [], d, g, kept => rfl
  | c::cs, d, g, kept => by
    have ih := gatherF_eq f H cs
    simp only [gatherF] at ih ⊢
    rw [gather, ih, ih]
    have hc : cond (Nat.beq d 1) c (min g c) = if d = 1 then c else min g c := by
      rw [beq_dec, Bool.cond_decide]
    rw [hc]
    cases gather f H cs d g (c::kept) with
    | none => rfl
    | some left =>
      simp only [blt_dec, Bool.cond_decide]
      by_cases hc : H < 2*(c*d)
      · simp [hc]
      · simp only [hc, if_false]
        cases gather f H cs (c*d) (if d = 1 then c else min g c) kept with
        | none => rfl
        | some right => simp [appF_eq]

noncomputable def collectF (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gatherF (fun w g kept => entF (pool w) w g L H kept) H O 1 0 []
theorem collectF_eq (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) :
    collectF pool L H O = collect pool L H O := by
  unfold collectF collect
  rw [gatherF_eq]
  simp only [entF_eq]

noncomputable def insF (e : Entry) (xs : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) [e] (fun b bs ih => cond (Nat.ble b.p e.p) (e :: b :: bs) (b :: ih)) xs
noncomputable def sortF (xs : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) [] (fun a _ ih => insF a ih) xs
theorem insF_eq (e : Entry) (xs : List Entry) : insF e xs = xs.orderedInsert descending e := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [insF] at ih ⊢
    rw [List.orderedInsert_cons, ← ih]
    simp only [ble_dec, Bool.cond_decide, descending]
theorem sortF_eq (xs : List Entry) : sortF xs = xs.insertionSort descending := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sortF] at ih ⊢
    rw [List.insertionSort_cons, ← ih, insF_eq]

noncomputable def bumpGF (r x1 x2 : ℕ) (G : List Grp) : List Grp :=
  List.rec (motive := fun _ => List Grp) [] (fun x _ ih =>
    cond (Nat.beq x.r r)
      (cond (Nat.blt (x.a * x2) (x1 * x.b)) ⟨x.r,x.c,x1,x2,x.a,x.b⟩
        (cond (Nat.blt (x.a2 * x2) (x1 * x.b2)) ⟨x.r,x.c,x.a,x.b,x1,x2⟩ x)) x :: ih) G
theorem bumpGF_eq (r x1 x2 : ℕ) (G : List Grp) : bumpGF r x1 x2 G = bumpG r x1 x2 G := by
  induction G with
  | nil => rfl
  | cons x xs ih =>
    simp only [bumpGF] at ih ⊢
    rw [ih]; simp only [bumpG, List.map_cons, beq_dec, blt_dec]
    congr 1
    unfold bumpOne
    by_cases h : x.r = r
    · by_cases h1 : x.a * x2 < x1 * x.b
      · simp [h, h1]
      · by_cases h2 : x.a2 * x2 < x1 * x.b2 <;> simp [h, h1, h2]
    · simp [h]
noncomputable def hasGF (r : ℕ) (G : List Grp) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Nat.beq x.r r || ih) G
theorem hasGF_eq (r : ℕ) (G : List Grp) : hasGF r G = hasG r G := by
  induction G with
  | nil => rfl
  | cons x xs ih =>
    simp only [hasGF] at ih ⊢
    rw [ih]; simp only [hasG, List.any_cons, beq_dec]
    congr 1
noncomputable def gAF (G : List Grp) : ℕ := List.rec (motive := fun _ => ℕ) 1 (fun x _ ih => x.a * x.a2^(x.c-1) * ih) G
noncomputable def gBF (G : List Grp) : ℕ := List.rec (motive := fun _ => ℕ) 1 (fun x _ ih => x.b * x.b2^(x.c-1) * ih) G
theorem gAF_eq (G : List Grp) : gAF G = gA G := by
  induction G with
  | nil => rfl
  | cons x xs ih => simp only [gAF] at ih ⊢; rw [ih]; simp [gA]
theorem gBF_eq (G : List Grp) : gBF G = gB G := by
  induction G with
  | nil => rfl
  | cons x xs ih => simp only [gBF] at ih ⊢; rw [ih]; simp [gB]

noncomputable def sweepF (test : Entry → Bool) (U : ℕ) (xs : List Entry) :
    Option Entry → List Grp → ℕ → ℕ → Bool → Bool :=
  List.rec (motive := fun _ => Option Entry → List Grp → ℕ → ℕ → Bool → Bool) (fun _ _ _ _ _ => true)
    (fun z _ ih prev G X Y ok => cond (sameE z prev) (ih prev G X Y ok)
      ((fun mers => (fun ok' G' X' Y' =>
        (Nat.ble U z.p || (ok' && Nat.blt (Y' * gAF G') (X' * gBF G')) || test z) && ih (some z) G' X' Y' ok')
        (ok && (mers || hasGF z.g G)) (cond mers G (bumpGF z.g (v1 z) (v2 z) G))
        (cond mers (X * v2 z) X) (cond mers (Y * v1 z) Y)) (Nat.beq z.w 1))) xs
theorem sweepF_eq (test : Entry → Bool) (U : ℕ) :
    ∀ (xs : List Entry) prev G X Y ok, sweepF test U xs prev G X Y ok = sweep test U xs prev G X Y ok
  | [], _, _, _, _, _ => rfl
  | z::zs, prev, G, X, Y, ok => by
    have e : sweepF test U (z::zs) prev G X Y ok = cond (sameE z prev) (sweepF test U zs prev G X Y ok)
      ((Nat.ble U z.p || ((ok && (Nat.beq z.w 1 || hasGF z.g G)) &&
          Nat.blt ((cond (Nat.beq z.w 1) (Y * v1 z) Y) * gAF (cond (Nat.beq z.w 1) G (bumpGF z.g (v1 z) (v2 z) G)))
            ((cond (Nat.beq z.w 1) (X * v2 z) X) * gBF (cond (Nat.beq z.w 1) G (bumpGF z.g (v1 z) (v2 z) G)))) || test z) &&
        sweepF test U zs (some z) (cond (Nat.beq z.w 1) G (bumpGF z.g (v1 z) (v2 z) G))
          (cond (Nat.beq z.w 1) (X * v2 z) X) (cond (Nat.beq z.w 1) (Y * v1 z) Y)
          (ok && (Nat.beq z.w 1 || hasGF z.g G))) := rfl
    rw [e, sweep, sweepF_eq test U zs, sweepF_eq test U zs]
    have hw : Nat.beq z.w 1 = (z.w == 1) := Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
    rw [hw, hasGF_eq, bumpGF_eq, gAF_eq, gBF_eq, ble_dec, blt_dec]
    cases sameE z prev <;> cases (z.w == 1) <;> rfl

noncomputable def prodF (O : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => a*ih) O
noncomputable def lenF (O : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => ih+1) O
theorem prodF_eq (O : List ℕ) : prodF O = O.prod := by
  induction O with
  | nil => rfl
  | cons a as ih => simp only [prodF] at ih ⊢; simp [ih]
theorem lenF_eq (O : List ℕ) : lenF O = O.length := by
  induction O with
  | nil => rfl
  | cons a as ih => simp only [lenF] at ih ⊢; simp [ih]

noncomputable def orderedF (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih N t O => cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (B*(2^64+1)) (A*2^64) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepF (fun e => ih (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
             U (sortF cs) none (initG O H) (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) true)
           (collectF pool L H O))) (8*U))
        (cutoff A B e) (max N (B/(A-B)+1)))
      (3*prodF O) (2^t) (lenF O)) k

theorem orderedF_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) :
    ∀ (k N t : ℕ) (O : List ℕ), orderedF pool cut k N t O = ordered pool cut k N t O
  | 0, N, t, O => rfl
  | k+1, N, t, O => by
    have ih := orderedF_eq pool cut k
    simp only [orderedF] at ih ⊢
    rw [ordered]
    simp only [ih]
    simp only [prodF_eq, lenF_eq, collectF_eq, ble_dec, blt_dec]
    by_cases hc : cut N t O = true
    · simp [hc]
    · simp only [hc, Bool.false_or]
      congr 1
      congr 1
      cases collect pool _ _ O with
      | none => rfl
      | some cs => simp only [sortF_eq, sweepF_eq]

/-! Kernel-fast copies of the evaluators above using the raw `Nat` operations; each is
definitionally equal to its counterpart. -/
noncomputable def keepPR (L H p : ℕ) : Bool :=
  Nat.ble 2 p && (Nat.ble L p && Nat.blt p H) && (Nat.blt 547 p || !(Nat.beq p 47 || (Nat.beq p 61 || (Nat.beq p 137 || (Nat.beq p 547)))))
noncomputable def hitsR (rw w g L H : ℕ) (kept : List ℕ) (hs : List ℕ) : List Entry :=
  List.rec (motive := fun _ => List Entry) [] (fun z _ ih =>
       (fun p => cond (keepPR L H p) (⟨p, w, kept, Nat.add (Nat.mod z 4) 1, g⟩ :: ih) ih)
         (Nat.sub (Nat.mul (Nat.pow 2 (Nat.add (Nat.div z 4) 1)) rw) 1)) hs
noncomputable def cellsR (w g L H : ℕ) (kept : List ℕ) (f : ℕ) : ℕ → Option (List Entry) :=
  Nat.rec (motive := fun _ => ℕ → Option (List Entry)) (fun _ => none)
    (fun _ ih b => cond (Nat.ble H (Nat.sub b 1)) (some [])
      (Option.rec none (fun rest => some (cond (keepPR L H (Nat.sub b 1)) (⟨Nat.sub b 1,w,kept,1,g⟩ :: rest) rest))
        (ih (Nat.mul 2 b)))) f
noncomputable def entR (r : RowData) (w g L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  cond (Nat.beq r.w w && Nat.blt H (Nat.mul (Nat.pow 2 (Nat.add r.k 1)) w)) (some (hitsR r.w w g L H kept r.hits))
    (cellsR w g L H kept 128 (Nat.mul 2 w))
noncomputable def appR (xs ys : List Entry) : List Entry :=
  List.rec (motive := fun _ => List Entry) ys (fun x _ ih => x :: ih) xs

noncomputable def gatherR (f : ℕ → ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → ℕ → List ℕ → Option (List Entry) :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Option (List Entry)) (fun d g kept => f d g kept)
    (fun c _ ih d g kept => Option.rec none (fun left =>
        (fun cd => cond (Nat.blt H (Nat.mul 2 cd)) (some left)
          (Option.rec none (fun right => some (appR left right)) (ih cd (cond (Nat.beq d 1) c (min g c)) kept)))
        (Nat.mul c d)) (ih d g (c::kept))) O
noncomputable def collectR (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gatherR (fun w g kept => entR (pool w) w g L H kept) H O 1 0 []
theorem collectR_eq : collectR = collectF := rfl

noncomputable def bumpGR (r x1 x2 : ℕ) (G : List Grp) : List Grp :=
  List.rec (motive := fun _ => List Grp) [] (fun x _ ih =>
    cond (Nat.beq x.r r)
      (cond (Nat.blt (Nat.mul x.a x2) (Nat.mul x1 x.b)) ⟨x.r,x.c,x1,x2,x.a,x.b⟩
        (cond (Nat.blt (Nat.mul x.a2 x2) (Nat.mul x1 x.b2)) ⟨x.r,x.c,x.a,x.b,x1,x2⟩ x)) x :: ih) G
noncomputable def gAR (G : List Grp) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ ih => Nat.mul (Nat.mul x.a (Nat.pow x.a2 (Nat.sub x.c 1))) ih) G
noncomputable def gBR (G : List Grp) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ ih => Nat.mul (Nat.mul x.b (Nat.pow x.b2 (Nat.sub x.c 1))) ih) G
theorem gAR_eq : gAR = gAF := rfl
theorem gBR_eq : gBR = gBF := rfl

noncomputable def sameR (a : Entry) (b : Option Entry) : Bool :=
  Option.rec false (fun b => Nat.beq a.p b.p && Nat.beq a.w b.w && Nat.beq a.j b.j && Nat.beq a.g b.g && a.kept == b.kept) b
theorem sameR_eq (a : Entry) (b : Option Entry) : sameR a b = sameE a b := by
  cases b with
  | none => rfl
  | some b =>
    simp only [sameR, sameE]
    have h : ∀ x y : ℕ, Nat.beq x y = (x == y) := fun x y => Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
    simp only [h]

noncomputable def sweepR (test : Entry → Bool) (U : ℕ) (xs : List Entry) :
    Option Entry → List Grp → ℕ → ℕ → Bool → Bool :=
  List.rec (motive := fun _ => Option Entry → List Grp → ℕ → ℕ → Bool → Bool) (fun _ _ _ _ _ => true)
    (fun z _ ih prev G X Y ok => cond (sameR z prev) (ih prev G X Y ok)
      ((fun mers => (fun ok' G' X' Y' =>
        (Nat.ble U z.p || (ok' && Nat.blt (Nat.mul Y' (gAR G')) (Nat.mul X' (gBR G'))) || test z) && ih (some z) G' X' Y' ok')
        (ok && (mers || hasGF z.g G))
        (cond mers G (bumpGR z.g (Nat.mul z.j (Nat.add z.p 1)) (Nat.sub (Nat.mul z.j z.p) 1) G))
        (cond mers (Nat.mul X (Nat.sub (Nat.mul z.j z.p) 1)) X) (cond mers (Nat.mul Y (Nat.mul z.j (Nat.add z.p 1))) Y)) (Nat.beq z.w 1))) xs
theorem sweepR_eq (test : Entry → Bool) (U : ℕ) :
    ∀ (xs : List Entry) prev G X Y ok, sweepR test U xs prev G X Y ok = sweepF test U xs prev G X Y ok
  | [], _, _, _, _, _ => rfl
  | z::zs, prev, G, X, Y, ok => by
    have e1 : sweepR test U (z::zs) prev G X Y ok = cond (sameR z prev) (sweepR test U zs prev G X Y ok)
      ((fun mers => (fun ok' G' X' Y' =>
        (Nat.ble U z.p || (ok' && Nat.blt (Nat.mul Y' (gAR G')) (Nat.mul X' (gBR G'))) || test z) && sweepR test U zs (some z) G' X' Y' ok')
        (ok && (mers || hasGF z.g G))
        (cond mers G (bumpGR z.g (Nat.mul z.j (Nat.add z.p 1)) (Nat.sub (Nat.mul z.j z.p) 1) G))
        (cond mers (Nat.mul X (Nat.sub (Nat.mul z.j z.p) 1)) X) (cond mers (Nat.mul Y (Nat.mul z.j (Nat.add z.p 1))) Y)) (Nat.beq z.w 1)) := rfl
    have e2 : sweepF test U (z::zs) prev G X Y ok = cond (sameE z prev) (sweepF test U zs prev G X Y ok)
      ((fun mers => (fun ok' G' X' Y' =>
        (Nat.ble U z.p || (ok' && Nat.blt (Y' * gAF G') (X' * gBF G')) || test z) && sweepF test U zs (some z) G' X' Y' ok')
        (ok && (mers || hasGF z.g G)) (cond mers G (bumpGF z.g (v1 z) (v2 z) G))
        (cond mers (X * v2 z) X) (cond mers (Y * v1 z) Y)) (Nat.beq z.w 1)) := rfl
    rw [e1, e2, sameR_eq]
    simp only [sweepR_eq test U zs]
    rfl

noncomputable def orderedR (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih N t O => cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (Nat.mul B 18446744073709551617) (Nat.mul A 18446744073709551616) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepR (fun e => ih (Nat.add e.p 1) (Nat.add t (Nat.log2 (Nat.div (Nat.add e.p 1) e.w))) (e.p::e.kept))
             U (sortF cs) none (initG O H) (Nat.mul (Nat.mul 18446744073709551616 A) (Nat.sub H 3))
             (Nat.mul (Nat.mul 18446744073709551617 B) (Nat.add H 1)) true)
           (collectR pool L H O))) (Nat.mul 8 U))
        (cutoff A B e) (max N (Nat.add (Nat.div B (Nat.sub A B)) 1)))
      (Nat.mul 3 (prodF O)) (Nat.pow 2 t) (lenF O)) k

theorem orderedR_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) :
    ∀ (k N t : ℕ) (O : List ℕ), orderedR pool cut k N t O = orderedF pool cut k N t O
  | 0, N, t, O => rfl
  | k+1, N, t, O => by
    have ih := orderedR_eq pool cut k
    have e1 : orderedR pool cut (k+1) N t O = (cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (Nat.mul B 18446744073709551617) (Nat.mul A 18446744073709551616) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepR (fun e => orderedR pool cut k (Nat.add e.p 1) (Nat.add t (Nat.log2 (Nat.div (Nat.add e.p 1) e.w))) (e.p::e.kept))
             U (sortF cs) none (initG O H) (Nat.mul (Nat.mul 18446744073709551616 A) (Nat.sub H 3))
             (Nat.mul (Nat.mul 18446744073709551617 B) (Nat.add H 1)) true)
           (collectR pool L H O))) (Nat.mul 8 U))
        (cutoff A B e) (max N (Nat.add (Nat.div B (Nat.sub A B)) 1)))
      (Nat.mul 3 (prodF O)) (Nat.pow 2 t) (lenF O)) := rfl
    have e2 : orderedF pool cut (k+1) N t O = (cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (B*(2^64+1)) (A*2^64) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepF (fun e => orderedF pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
             U (sortF cs) none (initG O H) (2^64*A*(H-3)) ((2^64+1)*B*(H+1)) true)
           (collectF pool L H O))) (8*U))
        (cutoff A B e) (max N (B/(A-B)+1)))
      (3*prodF O) (2^t) (lenF O)) := rfl
    rw [e1, e2, collectR_eq]
    simp only [sweepR_eq, ih]
    rfl

/-! Incremental sweep: the group products are carried as a ratio `P / Q` and updated only for the
group an entry bumps, instead of being recomputed after every entry. -/
def cA (x : Grp) : ℕ := x.a * x.a2^(x.c-1)
def cB (x : Grp) : ℕ := x.b * x.b2^(x.c-1)
theorem gA_cA (G : List Grp) : gA G = (G.map cA).prod := rfl
theorem gB_cB (G : List Grp) : gB G = (G.map cB).prod := rfl

noncomputable def cAR (x : Grp) : ℕ := Nat.mul x.a (Nat.pow x.a2 (Nat.sub x.c 1))
noncomputable def cBR (x : Grp) : ℕ := Nat.mul x.b (Nat.pow x.b2 (Nat.sub x.c 1))
theorem cAR_eq (x : Grp) : cAR x = cA x := rfl
theorem cBR_eq (x : Grp) : cBR x = cB x := rfl

noncomputable def findG (r : ℕ) (G : List Grp) : Grp :=
  List.rec (motive := fun _ => Grp) ⟨0,0,0,0,0,0⟩ (fun x _ ih => cond (Nat.beq x.r r) x ih) G
noncomputable def replG (r : ℕ) (y : Grp) (G : List Grp) : List Grp :=
  List.rec (motive := fun _ => List Grp) [] (fun x xs ih => cond (Nat.beq x.r r) (y :: xs) (x :: ih)) G

noncomputable def bumpOneR (r x1 x2 : ℕ) (x : Grp) : Grp :=
  cond (Nat.beq x.r r)
    (cond (Nat.blt (Nat.mul x.a x2) (Nat.mul x1 x.b)) ⟨x.r,x.c,x1,x2,x.a,x.b⟩
      (cond (Nat.blt (Nat.mul x.a2 x2) (Nat.mul x1 x.b2)) ⟨x.r,x.c,x.a,x.b,x1,x2⟩ x)) x
theorem bumpOneR_eq (r x1 x2 : ℕ) (x : Grp) : bumpOneR r x1 x2 x = bumpOne r x1 x2 x := by
  unfold bumpOneR bumpOne
  simp only [beq_dec, blt_dec]
  by_cases h : x.r = r
  · by_cases h1 : x.a * x2 < x1 * x.b
    · simp [h, h1]
    · by_cases h2 : x.a2 * x2 < x1 * x.b2 <;> simp [h, h1, h2]
  · simp [h]

theorem beq_t {a b : ℕ} (h : a = b) : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b
theorem beq_f {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr (fun e => h (Nat.eq_of_beq_eq_true e))

theorem bump_other {r x1 x2 : ℕ} {x : Grp} (h : x.r ≠ r) : bumpOne r x1 x2 x = x := by
  unfold bumpOne; simp [h]

theorem map_bump_id {r x1 x2 : ℕ} : ∀ {G : List Grp}, r ∉ G.map Grp.r → G.map (bumpOne r x1 x2) = G
  | [], _ => rfl
  | x::xs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.map_cons, bump_other (Ne.symm h.1), map_bump_id h.2]

theorem find_cons_t {r : ℕ} {x : Grp} {xs : List Grp} (h : x.r = r) : findG r (x::xs) = x := by
  change cond (Nat.beq x.r r) x (findG r xs) = x; rw [beq_t h]; rfl
theorem find_cons_f {r : ℕ} {x : Grp} {xs : List Grp} (h : x.r ≠ r) : findG r (x::xs) = findG r xs := by
  change cond (Nat.beq x.r r) x (findG r xs) = _; rw [beq_f h]; rfl
theorem repl_cons_t {r : ℕ} {y x : Grp} {xs : List Grp} (h : x.r = r) : replG r y (x::xs) = y :: xs := by
  change cond (Nat.beq x.r r) (y :: xs) (x :: replG r y xs) = _; rw [beq_t h]; rfl
theorem repl_cons_f {r : ℕ} {y x : Grp} {xs : List Grp} (h : x.r ≠ r) : replG r y (x::xs) = x :: replG r y xs := by
  change cond (Nat.beq x.r r) (y :: xs) (x :: replG r y xs) = _; rw [beq_f h]; rfl

theorem repl_eq {r x1 x2 : ℕ} : ∀ {G : List Grp}, (G.map Grp.r).Nodup →
    replG r (bumpOne r x1 x2 (findG r G)) G = bumpG r x1 x2 G
  | [], _ => rfl
  | x::xs, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    unfold bumpG
    by_cases h : x.r = r
    · rw [find_cons_t h, repl_cons_t h, List.map_cons, map_bump_id (h ▸ nd.1)]
    · rw [find_cons_f h, repl_cons_f h, List.map_cons, bump_other h]
      have := repl_eq (r := r) (x1 := x1) (x2 := x2) nd.2
      unfold bumpG at this; rw [this]

theorem find_mem {r : ℕ} : ∀ {G : List Grp}, r ∈ G.map Grp.r → findG r G ∈ G ∧ (findG r G).r = r
  | [], h => by simp at h
  | x::xs, h => by
    by_cases hx : x.r = r
    · rw [find_cons_t hx]; exact ⟨List.mem_cons_self, hx⟩
    · rw [find_cons_f hx]
      have h' : r ∈ xs.map Grp.r := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (fun e => hx e.symm)
      obtain ⟨m,e⟩ := find_mem h'
      exact ⟨List.mem_cons_of_mem _ m, e⟩

theorem prod_bump (φ : Grp → ℕ) {r x1 x2 : ℕ} : ∀ {G : List Grp}, (G.map Grp.r).Nodup → r ∈ G.map Grp.r →
    ((bumpG r x1 x2 G).map φ).prod * φ (findG r G) = (G.map φ).prod * φ (bumpOne r x1 x2 (findG r G))
  | [], _, h => by simp at h
  | x::xs, nd, hm => by
    simp only [List.map_cons, List.nodup_cons] at nd
    unfold bumpG
    by_cases h : x.r = r
    · rw [find_cons_t h, List.map_cons, map_bump_id (h ▸ nd.1)]
      simp only [List.map_cons, List.prod_cons]; ring
    · rw [find_cons_f h, List.map_cons, bump_other h]
      have hm' : r ∈ xs.map Grp.r := by
        simp only [List.map_cons, List.mem_cons] at hm
        exact hm.resolve_left (fun e => h e.symm)
      have := prod_bump φ (r := r) (x1 := x1) (x2 := x2) nd.2 hm'
      unfold bumpG at this
      simp only [List.map_cons, List.prod_cons]
      calc φ x * ((xs.map (bumpOne r x1 x2)).map φ).prod * φ (findG r xs)
          = φ x * (((xs.map (bumpOne r x1 x2)).map φ).prod * φ (findG r xs)) := by ring
        _ = φ x * ((xs.map φ).prod * φ (bumpOne r x1 x2 (findG r xs))) := by rw [this]
        _ = _ := by ring

def Pos4 (x : Grp) : Prop := 0 < x.a ∧ 0 < x.a2 ∧ 0 < x.b ∧ 0 < x.b2

theorem bump_pos {r x1 x2 : ℕ} {x : Grp} (h : Pos4 x) (h1 : 0 < x1) (h2 : 0 < x2) : Pos4 (bumpOne r x1 x2 x) := by
  obtain ⟨a,b,c,d⟩ := h
  unfold bumpOne
  split
  · split
    · exact ⟨h1, a, h2, c⟩
    · split
      · exact ⟨a, h1, c, h2⟩
      · exact ⟨a,b,c,d⟩
  · exact ⟨a,b,c,d⟩

theorem cA_pos {x : Grp} (h : Pos4 x) : 0 < cA x := Nat.mul_pos h.1 (Nat.pow_pos h.2.1)
theorem cB_pos {x : Grp} (h : Pos4 x) : 0 < cB x := Nat.mul_pos h.2.2.1 (Nat.pow_pos h.2.2.2)
theorem gB_pos {G : List Grp} (h : ∀ x ∈ G, Pos4 x) : 0 < gB G := by
  rw [gB_cB]; exact List.prod_pos (fun a ha => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact cB_pos (h x hx))

def JP (G : List Grp) (P Q : ℕ) : Prop :=
  (G.map Grp.r).Nodup ∧ (∀ x ∈ G, Pos4 x) ∧ 0 < Q ∧ P * gB G = Q * gA G

noncomputable def v1R (z : Entry) : ℕ := Nat.mul z.j (Nat.add z.p 1)
noncomputable def v2R (z : Entry) : ℕ := Nat.sub (Nat.mul z.j z.p) 1
noncomputable def okQ (z : Entry) (G : List Grp) (ok : Bool) : Bool :=
  ok && Nat.ble 2 z.p && Nat.ble 1 z.j && (Nat.beq z.w 1 || hasGF z.g G)
noncomputable def sweepP (test : Entry → Bool) (U : ℕ) (xs : List Entry) :
    Option Entry → List Grp → ℕ → ℕ → Bool → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => Option Entry → List Grp → ℕ → ℕ → Bool → ℕ → ℕ → Bool) (fun _ _ _ _ _ _ _ => true)
    (fun z _ ih prev G X Y ok P Q => cond (sameR z prev) (ih prev G X Y ok P Q)
      (cond (Nat.beq z.w 1)
        ((fun X' Y' ok' => (Nat.ble U z.p || (ok' && Nat.blt (Nat.mul Y' P) (Nat.mul X' Q)) || test z) &&
            ih (some z) G X' Y' ok' P Q) (Nat.mul X (v2R z)) (Nat.mul Y (v1R z)) (okQ z G ok))
        ((fun x => (fun x' => (fun P' Q' ok' => (Nat.ble U z.p || (ok' && Nat.blt (Nat.mul Y P') (Nat.mul X Q')) || test z) &&
            ih (some z) (replG z.g x' G) X Y ok' P' Q')
            (Nat.mul (Nat.mul P (cAR x')) (cBR x)) (Nat.mul (Nat.mul Q (cBR x')) (cAR x)) (okQ z G ok))
          (bumpOneR z.g (v1R z) (v2R z) x)) (findG z.g G)))) xs

theorem ratio_imp {P Q gA' gB' X Y : ℕ} (hQ : 0 < Q) (hB : 0 < gB') (e : P * gB' = Q * gA')
    (h : Y * P < X * Q) : Y * gA' < X * gB' := by
  by_contra hc
  push_neg at hc
  have h1 : X * gB' * Q ≤ Y * gA' * Q := Nat.mul_le_mul_right _ hc
  have h2 : Y * P * gB' < X * Q * gB' := Nat.mul_lt_mul_of_pos_right h hB
  have : Y * P * gB' = Y * gA' * Q := by
    calc Y * P * gB' = Y * (P * gB') := by ring
      _ = Y * (Q * gA') := by rw [e]
      _ = Y * gA' * Q := by ring
  have : X * Q * gB' = X * gB' * Q := by ring
  omega

theorem sweepP_unfold (testP : Entry → Bool) (U : ℕ) (z : Entry) (zs : List Entry) (prev : Option Entry)
    (G : List Grp) (X Y : ℕ) (okP : Bool) (P Q : ℕ) :
    sweepP testP U (z::zs) prev G X Y okP P Q = cond (sameR z prev) (sweepP testP U zs prev G X Y okP P Q) (cond (Nat.beq z.w 1)
        ((Nat.ble U z.p || (okQ z G okP && Nat.blt (Nat.mul (Nat.mul Y (v1R z)) P) (Nat.mul (Nat.mul X (v2R z)) Q)) || testP z) &&
            sweepP testP U zs (some z) G (Nat.mul X (v2R z)) (Nat.mul Y (v1R z)) (okQ z G okP) P Q)
        ((Nat.ble U z.p || (okQ z G okP && Nat.blt (Nat.mul Y (Nat.mul (Nat.mul P (cAR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cBR (findG z.g G))))
              (Nat.mul X (Nat.mul (Nat.mul Q (cBR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cAR (findG z.g G))))) || testP z) &&
            sweepP testP U zs (some z) (replG z.g (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)) G) X Y (okQ z G okP)
              (Nat.mul (Nat.mul P (cAR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cBR (findG z.g G)))
              (Nat.mul (Nat.mul Q (cBR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cAR (findG z.g G))))) := rfl

theorem okQ_false (z : Entry) (G : List Grp) : okQ z G false = false := rfl

theorem sweepP_false (testP testS : Entry → Bool) (ht : ∀ z, testP z = true → testS z = true) (U : ℕ) :
    ∀ (xs : List Entry) prev GP GS XP YP XS YS okS P Q,
      sweepP testP U xs prev GP XP YP false P Q = true → sweep testS U xs prev GS XS YS okS = true
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | z::zs, prev, GP, GS, XP, YP, XS, YS, okS, P, Q, h => by
    rw [sweepP_unfold, okQ_false, sameR_eq] at h
    rw [sweep]
    by_cases hsame : sameE z prev = true
    · rw [hsame] at h; rw [if_pos hsame]
      exact sweepP_false testP testS ht U zs prev GP GS XP YP XS YS okS P Q h
    · rw [show sameE z prev = false by simpa using hsame] at h; rw [if_neg hsame]
      simp only [cond_false, Bool.false_and, Bool.or_false] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      cases hb : Nat.beq z.w 1
      · rw [hb] at h
        simp only [cond_false, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨h1,h2⟩ := h
        refine ⟨?_, sweepP_false testP testS ht U zs (some z) _ _ _ _ _ _ _ _ _ h2⟩
        rcases h1 with h1|h1
        · exact Or.inl (Or.inl (Nat.ble_eq.mp h1))
        · exact Or.inr (ht z h1)
      · rw [hb] at h
        simp only [cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨h1,h2⟩ := h
        refine ⟨?_, sweepP_false testP testS ht U zs (some z) _ _ _ _ _ _ _ _ _ h2⟩
        rcases h1 with h1|h1
        · exact Or.inl (Or.inl (Nat.ble_eq.mp h1))
        · exact Or.inr (ht z h1)

theorem sweepP_imp (testP testS : Entry → Bool) (ht : ∀ z, testP z = true → testS z = true) (U : ℕ) :
    ∀ (xs : List Entry) prev G X Y okS okP P Q, (okP = true → okS = true ∧ JP G P Q) →
      sweepP testP U xs prev G X Y okP P Q = true → sweep testS U xs prev G X Y okS = true
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | z::zs, prev, G, X, Y, okS, okP, P, Q, hJ, h => by
    by_cases hok : okP = true
    swap
    · rw [show okP = false by simpa using hok] at h
      exact sweepP_false testP testS ht U _ prev G G X Y X Y okS P Q h
    obtain ⟨hS, nd, pos, qpos, eq⟩ := hJ hok
    have hw : Nat.beq z.w 1 = (z.w == 1) := Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
    rw [sweepP_unfold, sameR_eq] at h
    rw [sweep]
    by_cases hsame : sameE z prev = true
    · rw [hsame] at h; rw [if_pos hsame]
      exact sweepP_imp testP testS ht U zs prev G X Y okS okP P Q hJ h
    rw [show sameE z prev = false by simpa using hsame] at h; rw [if_neg hsame]
    simp only [cond_false] at h
    have okimp : okQ z G okP = true → okS = true ∧ 2 ≤ z.p ∧ 1 ≤ z.j ∧ (z.w = 1 ∨ hasG z.g G = true) := by
      intro hq
      simp only [okQ, Bool.and_eq_true, Bool.or_eq_true, hw, hasGF_eq, beq_iff_eq, Nat.ble_eq] at hq
      obtain ⟨⟨⟨_,p2⟩,j1⟩,m⟩ := hq
      exact ⟨hS, p2, j1, m⟩
    by_cases hm : z.w = 1
    · rw [beq_t hm] at h
      simp only [cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨h1,h2⟩ := h
      simp only [show (z.w == 1) = true from by simp [hm], if_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.true_or, and_true]
      refine ⟨?_, sweepP_imp testP testS ht U zs (some z) G _ _ _ _ P Q ?_ h2⟩
      · rcases h1 with (h1|⟨hq,hb2⟩)|h1
        · exact Or.inl (Or.inl (Nat.ble_eq.mp h1))
        · exact Or.inl (Or.inr ⟨hS, ratio_imp qpos (gB_pos pos) eq (Nat.blt_eq.mp hb2)⟩)
        · exact Or.inr (ht z h1)
      · intro hq; exact ⟨by simp [hS], nd, pos, qpos, eq⟩
    · rw [beq_f hm] at h
      simp only [cond_false, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨h1,h2⟩ := h
      simp only [show (z.w == 1) = false from by simp [hm], Bool.false_eq_true, if_false, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.false_or]
      have nxt : okQ z G okP = true → JP (bumpG z.g (v1 z) (v2 z) G)
          (Nat.mul (Nat.mul P (cAR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cBR (findG z.g G)))
          (Nat.mul (Nat.mul Q (cBR (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)))) (cAR (findG z.g G))) := by
        intro hq
        obtain ⟨_,p2,j1,mm⟩ := okimp hq
        have hasg := mm.resolve_left hm
        have rin : z.g ∈ G.map Grp.r := by
          simp only [hasG, List.any_eq_true, beq_iff_eq] at hasg
          obtain ⟨x,hx,e⟩ := hasg; exact List.mem_map.mpr ⟨x,hx,e⟩
        obtain ⟨fm,_⟩ := find_mem rin
        have v1p : 0 < v1 z := by unfold v1; positivity
        have v2p := v2_pos p2 j1
        rw [show v1R z = v1 z from rfl, show v2R z = v2 z from rfl, bumpOneR_eq, cAR_eq, cAR_eq, cBR_eq, cBR_eq]
        change JP (bumpG z.g (v1 z) (v2 z) G) (P * cA (bumpOne z.g (v1 z) (v2 z) (findG z.g G)) * cB (findG z.g G))
          (Q * cB (bumpOne z.g (v1 z) (v2 z) (findG z.g G)) * cA (findG z.g G))
        have hA := prod_bump cA (x1 := v1 z) (x2 := v2 z) nd rin
        have hB := prod_bump cB (x1 := v1 z) (x2 := v2 z) nd rin
        rw [← gA_cA, ← gA_cA] at hA
        rw [← gB_cB, ← gB_cB] at hB
        set x := findG z.g G
        set x' := bumpOne z.g (v1 z) (v2 z) x
        have px := pos x fm
        have px' : Pos4 x' := bump_pos px v1p v2p
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold bumpG; rw [List.map_map]
          have : (Grp.r ∘ bumpOne z.g (v1 z) (v2 z)) = Grp.r := funext (fun y => bump_r _ _ _ y)
          rw [this]; exact nd
        · intro y hy
          obtain ⟨y0,hy0,rfl⟩ := List.mem_map.mp hy
          exact bump_pos (pos y0 hy0) v1p v2p
        · exact Nat.mul_pos (Nat.mul_pos qpos (cB_pos px')) (cA_pos px)
        · calc P * cA x' * cB x * gB (bumpG z.g (v1 z) (v2 z) G)
              = P * cA x' * (gB (bumpG z.g (v1 z) (v2 z) G) * cB x) := by ring
            _ = P * cA x' * (gB G * cB x') := by rw [hB]
            _ = (P * gB G) * cA x' * cB x' := by ring
            _ = (Q * gA G) * cA x' * cB x' := by rw [eq]
            _ = Q * cB x' * (gA G * cA x') := by ring
            _ = Q * cB x' * (gA (bumpG z.g (v1 z) (v2 z) G) * cA x) := by rw [hA]
            _ = _ := by ring
      have hrepl : replG z.g (bumpOneR z.g (v1R z) (v2R z) (findG z.g G)) G = bumpG z.g (v1 z) (v2 z) G := by
        rw [bumpOneR_eq]; exact repl_eq nd
      rw [hrepl] at h2
      refine ⟨?_, ?_⟩
      · rcases h1 with (h1|⟨hq,hb2⟩)|h1
        · exact Or.inl (Or.inl (Nat.ble_eq.mp h1))
        · obtain ⟨_,_,_,mm⟩ := okimp hq
          obtain ⟨_,pos',qpos',eq'⟩ := nxt hq
          exact Or.inl (Or.inr ⟨⟨hS, mm.resolve_left hm⟩, ratio_imp qpos' (gB_pos pos') eq' (Nat.blt_eq.mp hb2)⟩)
        · exact Or.inr (ht z h1)
      · refine sweepP_imp testP testS ht U zs (some z) _ X Y _ _ _ _ ?_ h2
        intro hq
        obtain ⟨_,_,_,mm⟩ := okimp hq
        exact ⟨by simp [hS, mm.resolve_left hm], nxt hq⟩

noncomputable def orderedP (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih N t O => cut N t O ||
      (fun A B e => (fun U L => (fun H => (fun G0 =>
        Nat.blt (Nat.mul B 18446744073709551617) (Nat.mul A 18446744073709551616) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepP (fun e => ih (Nat.add e.p 1) (Nat.add t (Nat.log2 (Nat.div (Nat.add e.p 1) e.w))) (e.p::e.kept))
             U (sortF cs) none G0 (Nat.mul (Nat.mul 18446744073709551616 A) (Nat.sub H 3))
             (Nat.mul (Nat.mul 18446744073709551617 B) (Nat.add H 1)) (Nat.ble 2 H) (gAR G0) (gBR G0))
           (collectR pool L H O))) (initG O H)) (Nat.mul 8 U))
        (cutoff A B e) (max N (Nat.add (Nat.div B (Nat.sub A B)) 1)))
      (Nat.mul 3 (prodF O)) (Nat.pow 2 t) (lenF O)) k

theorem initG_JP (O : List ℕ) (H : ℕ) (hH : 2 ≤ H) : JP (initG O H) (gAR (initG O H)) (gBR (initG O H)) := by
  have pos : ∀ x ∈ initG O H, Pos4 x := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨by simp, by simp, show 0 < H - 1 by omega, show 0 < H - 1 by omega⟩
  refine ⟨?_, pos, ?_, ?_⟩
  · have : (initG O H).map Grp.r = keysOf O := by simp [initG, Function.comp_def]
    rw [this]; exact (List.nodup_dedup O).filter _
  · rw [gBR_eq, gBF_eq]; exact gB_pos pos
  · rw [gAR_eq, gBR_eq, gAF_eq, gBF_eq]; ring

theorem orderedP_imp (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) :
    ∀ (k N t : ℕ) (O : List ℕ), orderedP pool cut k N t O = true → orderedR pool cut k N t O = true
  | 0, N, t, O, h => h
  | k+1, N, t, O, h => by
    have ih := orderedP_imp pool cut k
    have e1 : orderedP pool cut (k+1) N t O = (cut N t O ||
      (fun A B e => (fun U L => (fun H => (fun G0 =>
        Nat.blt (Nat.mul B 18446744073709551617) (Nat.mul A 18446744073709551616) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepP (fun e => orderedP pool cut k (Nat.add e.p 1) (Nat.add t (Nat.log2 (Nat.div (Nat.add e.p 1) e.w))) (e.p::e.kept))
             U (sortF cs) none G0 (Nat.mul (Nat.mul 18446744073709551616 A) (Nat.sub H 3))
             (Nat.mul (Nat.mul 18446744073709551617 B) (Nat.add H 1)) (Nat.ble 2 H) (gAR G0) (gBR G0))
           (collectR pool L H O))) (initG O H)) (Nat.mul 8 U))
        (cutoff A B e) (max N (Nat.add (Nat.div B (Nat.sub A B)) 1)))
      (Nat.mul 3 (prodF O)) (Nat.pow 2 t) (lenF O)) := rfl
    have e2 : orderedR pool cut (k+1) N t O = (cut N t O ||
      (fun A B e => (fun U L => (fun H =>
        Nat.blt (Nat.mul B 18446744073709551617) (Nat.mul A 18446744073709551616) && (Nat.ble U L ||
          Option.rec false (fun cs => sweepR (fun e => orderedR pool cut k (Nat.add e.p 1) (Nat.add t (Nat.log2 (Nat.div (Nat.add e.p 1) e.w))) (e.p::e.kept))
             U (sortF cs) none (initG O H) (Nat.mul (Nat.mul 18446744073709551616 A) (Nat.sub H 3))
             (Nat.mul (Nat.mul 18446744073709551617 B) (Nat.add H 1)) true)
           (collectR pool L H O))) (Nat.mul 8 U))
        (cutoff A B e) (max N (Nat.add (Nat.div B (Nat.sub A B)) 1)))
      (Nat.mul 3 (prodF O)) (Nat.pow 2 t) (lenF O)) := rfl
    rw [e1] at h; rw [e2]
    beta_reduce at h ⊢
    generalize Nat.mul 3 (prodF O) = A at h ⊢
    generalize Nat.pow 2 t = B at h ⊢
    generalize lenF O = e at h ⊢
    generalize cutoff A B e = U at h ⊢
    generalize max N (Nat.add (Nat.div B (Nat.sub A B)) 1) = L at h ⊢
    generalize Nat.mul 8 U = H at h ⊢
    generalize collectR pool L H O = oc at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h|⟨hm,hr⟩
    · exact Or.inl h
    refine Or.inr ⟨hm, ?_⟩
    rcases hr with hr|hr
    · exact Or.inl hr
    right
    cases oc with
    | none => exact hr
    | some cs =>
      change sweepP _ U (sortF cs) none (initG O H) _ _ (Nat.ble 2 H) (gAR (initG O H)) (gBR (initG O H)) = true at hr
      change sweepR _ U (sortF cs) none (initG O H) _ _ true = true
      rw [sweepR_eq, sweepF_eq]
      refine sweepP_imp _ _ (fun z hz => ih _ _ _ hz) U _ none _ _ _ true _ _ _ ?_ hr
      intro h2
      exact ⟨rfl, initG_JP O H (Nat.ble_eq.mp h2)⟩

noncomputable def rdN (L c : ℕ) : ℕ × ℕ :=
  (fun l => (Nat.add (Nat.div (Nat.pow 2 L) 2) (Nat.mod c (Nat.pow 2 l)), Nat.shiftRight c l)) (Nat.sub L 1)

noncomputable def rdU (f : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun c => (0,c))
    (fun _ ih c => cond (Nat.beq (Nat.mod c 2) 1) ((fun r : ℕ × ℕ => (Nat.add r.1 1, r.2)) (ih (Nat.shiftRight c 1))) (0, Nat.shiftRight c 1)) f

noncomputable def rdZ (n : ℕ) : ℕ → ℕ → List ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ × ℕ) (fun _ c => ([], c))
    (fun _ ih prev c => (fun d : ℕ × ℕ => (fun z => (fun r : List ℕ × ℕ => (z :: r.1, r.2)) (ih z d.2)) (Nat.add prev d.1))
      (rdN (Nat.mod c 16) (Nat.shiftRight c 4))) n

noncomputable def rdK (c : ℕ) : ℕ × ℕ :=
  (fun e => cond (Nat.blt e 15) (Nat.add e 4, Nat.shiftRight c 4) (Nat.mod (Nat.shiftRight c 4) 128, Nat.shiftRight c 11)) (Nat.mod c 16)

noncomputable def decRow (base c : ℕ) : RowData × ℕ :=
  (fun g : ℕ × ℕ => (fun kk : ℕ × ℕ => (fun nn : ℕ × ℕ => (fun zz : List ℕ × ℕ =>
    ((⟨Nat.add base g.1, kk.1, zz.1, 0⟩ : RowData), zz.2)) (rdZ nn.1 0 nn.2)) (rdU 16 kk.2)) (rdK g.2))
    (rdN (Nat.mod c 64) (Nat.shiftRight c 6))

noncomputable def scanL (w n : ℕ) : ℕ → ℕ → RowData :=
  Nat.rec (motive := fun _ => ℕ → ℕ → RowData) (fun _ _ => default)
    (fun _ ih base c => (fun pr : RowData × ℕ => cond (Nat.beq w pr.1.w) pr.1 (ih pr.1.w pr.2)) (decRow base c)) n

noncomputable def validL (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih base c => (fun pr : RowData × ℕ => pr.1.valid && ih pr.1.w pr.2) (decRow base c)) n

theorem scanL_valid (w : ℕ) : ∀ (n base c : ℕ), validL n base c = true → (scanL w n base c).valid = true
  | 0, _, _, _ => rfl
  | n+1, base, c, h => by
    change ((fun pr : RowData × ℕ => pr.1.valid && validL n pr.1.w pr.2) (decRow base c)) = true at h
    change ((fun pr : RowData × ℕ => cond (Nat.beq w pr.1.w) pr.1 (scanL w n pr.1.w pr.2)) (decRow base c)).valid = true
    generalize decRow base c = pr at h ⊢
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    cases Nat.beq w pr.1.w
    · exact scanL_valid w n _ _ h.2
    · exact h.1

inductive CT where
  | leaf (n c : ℕ)
  | node (key : ℕ) (l h : CT)

noncomputable def seekC (t : CT) : ℕ → ℕ → RowData :=
  CT.rec (motive := fun _ => ℕ → ℕ → RowData) (fun n c base w => scanL w n base c)
    (fun key _ _ il ih base w => cond (Nat.blt w key) (il base w) (ih key w)) t

noncomputable def validC (t : CT) : ℕ → Bool :=
  CT.rec (motive := fun _ => ℕ → Bool) (fun n c base => validL n base c)
    (fun key _ _ il ih base => il base && ih key) t

theorem seekC_valid (w : ℕ) (t : CT) : ∀ base, validC t base = true → (seekC t base w).valid = true := by
  induction t with
  | leaf n c => intro base h; exact scanL_valid w n base c h
  | node key l h il ih =>
    intro base ok
    change (validC l base && validC h key) = true at ok
    change (cond (Nat.blt w key) (seekC l base w) (seekC h key w)).valid = true
    simp only [Bool.and_eq_true] at ok
    cases Nat.blt w key
    · exact ih key ok.2
    · exact il base ok.1

structure GoodC (b : ℕ) where
  t : CT
  ok : validC t b = true

def GoodC.join {b : ℕ} (key : ℕ) (l : GoodC b) (h : GoodC key) : GoodC b :=
  ⟨.node key l.t h.t, by
    change (validC l.t b && validC h.t key) = true
    simp only [l.ok, h.ok, Bool.and_self]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab0 : GoodC 0 := ⟨(.node 15737 (.node 4127 (.node 1031 (.node 333 (.node 111 (.node 39 (.node 9 (.leaf 2 0x6a0a03f28288a069862ffec3c170f364cd5952040c307ff03c1) (.leaf 3 0x12577c0a038aa4775e06c3b284a505082feb3c0)) (.node 71 (.leaf 3 0xc342b4a80a0a11a3fd5790b03dab63e069bb466fc0) (.leaf 3 0x1ba0aa47a9fe140c0b6aeb3c145a36a3c0))) (.node 191 (.node 127 (.leaf 2 0x11a4149ed0712a483d3071251bfe7bc0) (.leaf 3 0x14d8bd1cc7d869364881c44e4124ffa3f051bacfc0)) (.node 257 (.leaf 3 0x85e8db096aaafc14abc0) (.leaf 3 0x41a776afc106103c82f93fa0c0695e8d223ea3c0)))) (.node 617 (.node 467 (.node 383 (.leaf 2 0x214161421455149fe8be03144c0) (.leaf 3 0x2073545753f819544e80db7a80b6a1be9fc0)) (.node 549 (.leaf 3 0x42e4ad87c190e1014d6348fd17e103440) (.leaf 3 0x132468e7ff096b5216544fa1f425491413d00))) (.node 823 (.node 771 (.leaf 3 0x32eed07d03ba8736a525357e97d033a82b40de8fc0) (.leaf 3 0x281815a3cafa0a96e57c0a266d80)) (.node 927 (.leaf 3 0x43046950266fccf9064304431405e99bfa6f007532a7c0) (.leaf 3 0x6e9b4733e028a0c3e8c40))))) (.node 2469 (.node 1591 (.node 1151 (.node 1117 (.leaf 2 0x15cfa3b043b2a8bc0) (.leaf 3 0x128b883c8850a038186ce93c0)) (.node 1461 (.leaf 3 0xa89643a4164c880b46f80) (.leaf 3 0x544b74086a0fd578110d06cdd4ff868e226e5fc0))) (.node 1951 (.node 1677 (.leaf 3 0x45fa2d9d77c10879349fc18a14e0e8bc0) (.leaf 3 0x27e82c915c4080)) (.node 2297 (.leaf 3 0xa2673e1108609eae7ff01c1421aa66aaa2bd1a3fe9fc0) (.leaf 3 0x1a4cf7b0382946690f9a5bc0)))) (.node 3093 (.node 2661 (.node 2623 (.leaf 2 0x55834aa40df45f84e50c247ca8b1030927fe87c0) (.leaf 3 0xac6cb8505457807160548e7fc0)) (.node 3053 (.leaf 3 0x1d12de80e1c76a2793f744040) (.leaf 3 0x4c1415d5e5bd850100d3f811206cc0))) (.node 3547 (.node 3301 (.leaf 3 0x2146c101e7bd432181615a0407e6fdc30676653c0) (.leaf 3 0x3212c9f10847e8182283c0)) (.node 3811 (.leaf 3 0x132a4190c11f1023ec3667bc0) (.leaf 3 0x44310e124fa7f082497c8330e6a0e73c0)))))) (.node 8781 (.node 5843 (.node 4933 (.node 4513 (.node 4391 (.leaf 2 0x3aa53e611867567fc0) (.leaf 3 0x2d5a8160d6ace798665480)) (.node 4603 (.leaf 3 0x22c2d2a6f2de84852991e861c67c0) (.leaf 3 0x2618206d1f31e50f36080e7fe01c6bc0))) (.node 4989 (.node 4943 (.leaf 2 0x15d59ff035326bc0) (.leaf 3 0x1ec94fa1522084837465bc0)) (.node 5503 (.leaf 3 0x61aa5aba2fae245260a182528836b647e83c0) (.leaf 3 0xe8b04389f105baafc0)))) (.node 6701 (.node 6189 (.node 6091 (.leaf 2 0x314262dabccfa1020284099be73c0) (.leaf 3 0x103841575cdf51ec28409b6d505b507f4dfc2aa9aeac29abe93c0)) (.node 6331 (.leaf 3 0x830a81923cdfc1c9d6078d249c80) (.leaf 3 0xb0a50770349fa7f21473e08d136811e83c0))) (.node 7621 (.node 7103 (.leaf 3 0x42dd99ef28265523d187e8eaf40) (.leaf 3 0x2076811cf7d03e684012d03673c0)) (.node 8191 (.leaf 3 0x52ba89f7a1e2c2667fe1cd6a49f40) (.leaf 3 0x330314ccd5f39e046326bd8505edc25493eafc0))))) (.node 12377 (.node 9893 (.node 9397 (.node 9183 (.leaf 2 0x8880275540) (.leaf 3 0x1b650f9c209537e070be6eae83c0)) (.node 9543 (.leaf 3 0x7b267dc1f22ab54142c2673c0) (.leaf 3 0x95333d0170c0b6ae73d2090c21185523e4fc0))) (.node 11507 (.node 10049 (.leaf 3 0x10b0a12164f9cfc14084354565fc0) (.leaf 3 0x8e328f4b2174ac01ac0)) (.node 12211 (.leaf 3 0xcff039d93df0296e984cde8bc0) (.leaf 3 0x481e6e6e0e438405856898493fd47f0a1014a6727ec0)))) (.node 14171 (.node 13287 (.node 12553 (.leaf 2 0x2a62c89537cb781c4600) (.leaf 3 0x9bf38928f5045aa7fc0)) (.node 13403 (.leaf 3 0x85854b72bd07e1120b1207290a18be80) (.leaf 3 0xd52171511219a4fd104040806cde6fc0))) (.node 15241 (.node 14767 (.leaf 3 0x2b0c868314e99be9fc833aa67c0) (.leaf 3 0x2942312bca781e2b5108354c0)) (.node 15583 (.leaf 3 0x5aa67e61c2340731e5889b257c0) (.leaf 3 0x136a3335e30e4aa9f81607b569fc0))))))) (.node 39551 (.node 26407 (.node 19903 (.node 18793 (.node 17551 (.node 16447 (.leaf 2 0x10b66b3d085746c0) (.leaf 3 0x2299b940cd1f45e81817a3a6148fc0)) (.node 18363 (.leaf 3 0x9afcc24d6d64f604b5a8d1e40) (.leaf 3 0x85937d0c0605cdec086b6af40))) (.node 19049 (.node 18849 (.leaf 2 0x222ac6f4619a27fc0) (.leaf 3 0x3447436696fe871440da3d00)) (.node 19751 (.leaf 3 0x334a7938a0344f5739e21883c0) (.leaf 3 0x1b24ffc341ba3c80c0675657c0)))) (.node 23371 (.node 21023 (.node 20683 (.leaf 2 0x15109040aa4663c0) (.leaf 3 0xd13fea186fc0898b2464fc0)) (.node 22829 (.leaf 3 0x890b2362b4729ec8875500) (.leaf 3 0x833ab2dfe8488431c0))) (.node 24639 (.node 24481 (.leaf 3 0x124206d119efbb155635677c0) (.leaf 3 0x13499a39ef05868310e6af65ed0e10146ce97c0)) (.node 25111 (.leaf 3 0x1503bd9c816222f2a493e4fc0) (.leaf 3 0x1a0c2beb27d17a838a7fc220d2677c0))))) (.node 32887 (.node 28251 (.node 27023 (.node 26531 (.leaf 2 0xcd40078301a4e8fc0) (.leaf 3 0x399cec466ca860366e00)) (.node 28031 (.leaf 3 0x9055f6e0aa324fec3100) (.leaf 3 0x195a3a10d0a11ece63fe1c1415d5f00))) (.node 30367 (.node 28527 (.leaf 3 0xb2653f832ac99af9078e4c40) (.leaf 3 0x92744344e5c5000)) (.node 31231 (.leaf 3 0x1ab59a03ce7a51243b4a9279df5079253c0) (.leaf 3 0x2d40c9babcbfa83faa87d802c97c0)))) (.node 37591 (.node 35389 (.node 34099 (.leaf 2 0x754bf882073c0) (.leaf 3 0x1d210566eac5040)) (.node 36723 (.leaf 3 0x1168d94f3d142a27c882814200e11a3e6fc0) (.leaf 3 0x10a12d623cdfb438b7b061326e80))) (.node 38163 (.node 38051 (.leaf 3 0x29ba335ec284fb3e70d0a86957593e7bc0) (.leaf 3 0x675663e0c070366e7bda1e3480)) (.node 39497 (.leaf 3 0x7aa6bcf22d082940) (.leaf 3 0x1a267dc3428eecefc1a00)))))) (.node 56701 (.node 49341 (.node 46421 (.node 41329 (.node 39793 (.leaf 2 0x5bd810bba67c0) (.leaf 3 0x3544ac5664b2afb404d2a57c0)) (.node 45723 (.leaf 3 0x6168681a0cd1cc7c0a6a0e80) (.leaf 3 0x3606aa0e35e60494c8d00))) (.node 48641 (.node 46821 (.leaf 3 0x8366e8105ba4b945f37e90482e6d40) (.leaf 3 0x14e570844c2cd995f424a214ee7fc0)) (.node 49143 (.leaf 3 0x830d9a4fc043aa53fe1c7bc0) (.leaf 3 0x361921880d0768e87c0)))) (.node 53147 (.node 50203 (.node 49523 (.leaf 2 0x5689e6f73041448c40) (.leaf 3 0x415a50811fe3d14208a3c9e77c0fa5a86e5fc0)) (.node 50647 (.leaf 3 0x37ea18d60ccdf90a5ba63c0) (.leaf 3 0xab666bf802e0705b574bfd88926bc0))) (.node 56261 (.node 54057 (.leaf 3 0x6d929ea081bf282420485099be5bc0) (.leaf 3 0x1667b833ab92183e8e80)) (.node 56429 (.leaf 3 0x49dc1463da1c73c0) (.leaf 3 0x51b329e68810038c0))))) (.node 70211 (.node 61087 (.node 58669 (.node 56821 (.leaf 2 0x2a4ad378439aa93c0) (.leaf 3 0x14164ec13161ba53e0e14ac12d5e6bc0)) (.node 60727 (.leaf 3 0x428493e4d0a2826ebc4b4440) (.leaf 3 0x1b2199bf5042d9783924fc0))) (.node 62949 (.node 61849 (.leaf 3 0x20c86680f3dfc296e9cfbc240d2653c0) (.leaf 3 0x765841d33505cdf1ce289bc0)) (.node 65983 (.leaf 3 0x5055b39bf582483cf6192480) (.leaf 3 0x171327e0a8c037d999f0075326fc0)))) (.node 73713 (.node 72073 (.node 71509 (.leaf 2 0x2b4790e2b3500) (.leaf 3 0x1bf820408cc7f0bab6b50d5e77c0)) (.node 73327 (.leaf 3 0xdba67c8309927f90f06a567fc0) (.leaf 3 0x10668cd7a06655566bf41c4fc0))) (.node 75333 (.node 75181 (.leaf 3 0x1ea97f0234620da27d03757ec0) (.leaf 3 0x13c1a172d9e6f31e90f06680ae77c0)) (.node 76331 (.leaf 3 0x6466710919131426884b9bf80) (.leaf 3 0x4040a1e28752527fe42100)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab1 : GoodC 76367 := ⟨(.node 212291 (.node 140407 (.node 101503 (.node 91463 (.node 81601 (.node 79307 (.node 79087 (.leaf 2 0x325fc8a18c66c0) (.leaf 3 0x583028aa47ce7a0384756a029aa4fc0)) (.node 79859 (.leaf 3 0x1ec9cff442d9b0a2735c0) (.leaf 3 0xd59938b8302c9ccf883f4440))) (.node 84087 (.node 82693 (.leaf 2 0x124cf8405840) (.leaf 3 0x81116a9af2c0ba56c0)) (.node 91279 (.leaf 3 0x1d12c0149118335480) (.leaf 3 0x756c090b5259bf8a1f6c86667c0)))) (.node 97687 (.node 93391 (.node 92143 (.leaf 2 0x598273480) (.leaf 3 0x2aa281423407f1c3daa57c0)) (.node 93503 (.leaf 3 0x5cd94f420bfc03b40) (.leaf 3 0x56059397fa3c60455e81e6f9bf7c4280))) (.node 99053 (.node 98431 (.leaf 3 0x8bf81e0d061b3a7fe04180) (.leaf 3 0x3b87a91b2cc4548508d1e57c0)) (.node 100711 (.leaf 3 0x6ceac45b44005688af80) (.leaf 3 0x5aa5bcb1083b46bbc8c524440))))) (.node 119677 (.node 108299 (.node 106193 (.node 106081 (.leaf 2 0x5b362386a00) (.leaf 3 0xc92699be18334594314cda42a70a53393fe67c0)) (.node 106769 (.leaf 3 0x1225be0100ad13086afe443c2e6e80) (.leaf 3 0x40568ec6b16ba07f5500))) (.node 113851 (.node 112977 (.leaf 3 0x1eadd838e787f1af6700) (.leaf 3 0xbfc3122a4acb78c13505597d5e57c0)) (.node 118037 (.leaf 3 0x3554582e6d6e10b608e40) (.leaf 3 0x1226ece90608eadc0)))) (.node 125159 (.node 122137 (.node 121453 (.leaf 2 0xa1254941f3df5d1736640) (.leaf 3 0x16cf7612c835325bc0)) (.node 123121 (.leaf 3 0x6826d9c8145bc0) (.leaf 3 0x7b33d4481814d5cd7c181a164e67c0))) (.node 131623 (.node 125897 (.leaf 3 0x610a2beac287fc0) (.leaf 3 0x150c0a6af4de1888374787606f4400)) (.node 136567 (.leaf 3 0x241a8d17fc02467c0) (.leaf 3 0xccbf245880535480)))))) (.node 182669 (.node 152563 (.node 149503 (.node 142423 (.node 140493 (.leaf 2 0x1b74dfe06254c0) (.leaf 3 0xb67541d0c0668e63d562c368f40)) (.node 146891 (.leaf 3 0x281815a3cd7a685959a42a727ccfb703067c0) (.leaf 3 0x364c7e412cb9bc4870b02c6e5bc0))) (.node 150663 (.node 150487 (.leaf 3 0xa2c30868a1fa414dba7fc0) (.leaf 3 0x303347a420b01c164e00)) (.node 151457 (.leaf 3 0x1042c7c3840) (.leaf 3 0x6e95f9e246bd145140)))) (.node 163873 (.node 157951 (.node 152681 (.leaf 2 0x11a0e0ab6673c0) (.leaf 3 0x16cf1c11bd3a32de429c0)) (.node 159853 (.leaf 3 0x16adb438af93c59448e40) (.leaf 3 0x68ab7e301144b00))) (.node 168127 (.node 165421 (.leaf 3 0x2b830b7b405b00) (.leaf 3 0x16a9ef2c06354304580)) (.node 169669 (.leaf 3 0xb54565bdf1106357c85172440) (.leaf 3 0x468da24874ab0204b4700))))) (.node 196921 (.node 187003 (.node 184223 (.node 182891 (.leaf 2 0x15e9503966ff4437aa67c0) (.leaf 3 0x694058483140)) (.node 185683 (.leaf 3 0x148b09277688f56c0) (.leaf 3 0x6ad482053e8c5100))) (.node 194437 (.node 194041 (.leaf 3 0xd583034c242c07b5663c0) (.leaf 3 0x219a3b50c0e10b2740)) (.node 195577 (.leaf 3 0xea9a02057b567ff6891b27bc0) (.leaf 3 0x1060374735e68286be18935580)))) (.node 201409 (.node 197971 (.node 197499 (.leaf 2 0x6c312a66c0) (.leaf 3 0xd5250c3676109c96adc0)) (.node 198141 (.leaf 3 0x42c9af06925c18234653c0) (.leaf 3 0x26d1acc12b6717e181e6e00))) (.node 203801 (.node 202591 (.leaf 3 0x18249cd7828a8349da20a0400) (.leaf 3 0x124d7b40a5b266a0fe2c2463c0)) (.node 211511 (.leaf 3 0x8608d1cff811239f7cc68c0) (.leaf 3 0x2019a3da86a8d19980a057565fc0))))))) (.node 317633 (.node 261913 (.node 232471 (.node 216219 (.node 213671 (.node 212587 (.leaf 2 0x72aa044ac0) (.leaf 3 0xd6cd97f8a27ed6acefb712366c0)) (.node 214527 (.leaf 3 0x19b68c2a14d41cdf8c233440) (.leaf 3 0xeade11262f8b35e8d40))) (.node 225789 (.node 216561 (.leaf 2 0x5142016945dc0) (.leaf 3 0xd3665fc3f47060b8b27e583a00)) (.node 226477 (.leaf 3 0x249ec3c6a786f5640) (.leaf 3 0x6b0468e6bd3850e7cb8a051505f593e5bc0)))) (.node 243871 (.node 236311 (.node 234667 (.leaf 2 0x418544e4fef02d6c0dc0) (.leaf 3 0x125eb1035f8b1325fc0)) (.node 239469 (.leaf 3 0xd55407bb36304a4440) (.leaf 3 0x374dfe43c180d272df400c23040b09e57c0))) (.node 247777 (.node 246241 (.leaf 3 0x2689d13360776c4ba84058593e5fc0) (.leaf 3 0xaf40a33f060bb666fc0)) (.node 251679 (.leaf 3 0x13b5740a17d06cd1ff3c59aa63c0) (.leaf 3 0x8671836693f107c9aae00))))) (.node 294141 (.node 272749 (.node 263203 (.node 262111 (.leaf 2 0x303a40) (.leaf 3 0x21f80703218a247a0fe0147641e4e9bc0)) (.node 264149 (.leaf 3 0xe79c0a29612dba73c0) (.leaf 3 0x902064d81596f7843467c0))) (.node 290701 (.node 280843 (.leaf 3 0x7840c58a91b2480) (.leaf 3 0x4931b9064aba9ab97f1b86300)) (.node 291463 (.leaf 3 0x1d170424f0085595ccd5e63c0) (.leaf 3 0xb246f2884d721c6280)))) (.node 303067 (.node 301157 (.node 300913 (.leaf 2 0xb7c08a15480) (.leaf 3 0x26cd1c38f831c0)) (.node 301341 (.leaf 3 0x3abbc18ec95fc8715cfd5ec0) (.leaf 3 0x41b3776186d88b54c0))) (.node 315283 (.node 305363 (.leaf 3 0xaf9413664afcb8a1b273c0) (.leaf 3 0x1f64c79828e15fb07b588e40)) (.node 316031 (.leaf 3 0x354af9c8a158dee860568f00) (.leaf 3 0x98824774afb412bba5bc0)))))) (.node 395041 (.node 370607 (.node 336019 (.node 327703 (.node 319423 (.leaf 2 0x2d9e361436850df80) (.leaf 3 0x14cc1605d2ad6d86a00)) (.node 333121 (.leaf 3 0x68c412496f8486040) (.leaf 3 0x1bfe0deb6acc7a0231368d80))) (.node 365411 (.node 364197 (.leaf 3 0x601ed5d17c268e881b28abeb5418b6680) (.leaf 3 0x1374afe438d9c018b3b25bc0)) (.node 366041 (.leaf 3 0x1b460218b304a80) (.leaf 3 0x2cf8959da333700)))) (.node 388111 (.node 373987 (.node 372641 (.leaf 2 0x5aadb02a145595f80) (.leaf 3 0x6bc7450594ccefb90a3b25bc0)) (.node 374783 (.leaf 3 0x77e035aa2bd70142a4af00) (.leaf 3 0x2d5be0c89db1c0384e8e5bc0))) (.node 393213 (.node 390751 (.leaf 3 0x30ec5092bf0751a42a727f40) (.leaf 3 0x2f74e7b305c2a1a4e6bf8050468d00)) (.node 394223 (.leaf 3 0x34406c533f101818ece6bc0) (.leaf 3 0x6d931e060a51ba18a4366e80))))) (.node 427269 (.node 405781 (.node 401719 (.node 396181 (.leaf 2 0x6ad7f0a35580) (.leaf 3 0x83c997f3d23620619d9e4fc031c0)) (.node 404071 (.leaf 3 0x9362f8c050593e70adba73c0) (.leaf 3 0x1374b78285a543180))) (.node 424453 (.node 408761 (.leaf 3 0x9653337e6116d1abc41da4f00) (.leaf 3 0x1aa6babd1e73ed45372a071c0)) (.node 425141 (.leaf 3 0x36ced0396b10b6780) (.leaf 3 0x173117d1502263540)))) (.node 448509 (.node 431087 (.node 427531 (.leaf 2 0x8b32b27fd0e8b6af00) (.leaf 3 0x53cda2c215a164f29ed0f2700)) (.node 433283 (.leaf 3 0x234b509f54c7dc8a85350dec0) (.leaf 3 0x7b35afe3853ec3200))) (.node 452953 (.node 451631 (.leaf 3 0x64356c3028a743507bf50587eaf40) (.leaf 3 0x124ffa852af46c644a00)) (.node 463039 (.leaf 3 0x568d92e1886db33fea6287fc0) (.leaf 3 0x125b622d33567040480)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab2 : GoodC 468481 := ⟨(.node 909127 (.node 679727 (.node 580049 (.node 500993 (.node 488617 (.node 478937 (.node 473079 (.leaf 2 0x6d9e8224500) (.leaf 3 0x1d051807ec614500)) (.node 487741 (.leaf 3 0x6d92bf3f46dac47907766c0) (.leaf 3 0x5b8199cf8f143608cc7f0a06680))) (.node 494801 (.node 491619 (.leaf 2 0x345021c164e80) (.leaf 3 0x13649fc0b364b7d90ab5540)) (.node 499423 (.leaf 3 0x13d4566af0abba63c0) (.leaf 3 0x80a9bc2bd0ff06cc0c0b3679bfc845aa87c0)))) (.node 566809 (.node 524221 (.node 501481 (.leaf 2 0xa9e26375cdf00) (.leaf 3 0x1367101e764a79a0a35540)) (.node 528127 (.leaf 3 0x63c0e19038289d67843818b76abc0) (.leaf 3 0x854aff3b0e01dd597f00246bc0))) (.node 571903 (.node 567943 (.leaf 3 0x1b253d4310f0ad1cfff06050b66d1e57c0) (.leaf 3 0x2b830a7f785b4680)) (.node 573241 (.leaf 3 0x2628a85050593cafcc1206b567bc0) (.leaf 3 0xb683331f782a0c98fa0463408d40))))) (.node 612989 (.node 589749 (.node 587563 (.node 582177 (.leaf 2 0x33d05b00) (.leaf 3 0x565c4319c1f3500)) (.node 587891 (.leaf 3 0x1a26bcc108284280) (.leaf 3 0x1b038c48b080a1e6f942340))) (.node 606097 (.node 601829 (.leaf 3 0x18f0001c764ff82686ad40) (.leaf 3 0x27f384819a382e2457c0)) (.node 608803 (.leaf 3 0xb60653dc42fa347bc62a2d2666bc0) (.leaf 3 0x57c41d0d11a3e7dc5980)))) (.node 643389 (.node 632829 (.node 630491 (.leaf 2 0x608847e4500) (.leaf 3 0xf66e3093e645b00)) (.node 633603 (.leaf 3 0x2fe704c2da83e21132480) (.leaf 3 0x3d527ee18d340ce5640))) (.node 661813 (.node 655363 (.leaf 3 0x68db7f8e1a0b2500) (.leaf 3 0x13672088635770cc6b4400)) (.node 671101 (.leaf 3 0xb64d7f1e30c2446ac0) (.leaf 3 0x19a84cc6c6b50459aa77c0)))))) (.node 791887 (.node 747233 (.node 731711 (.node 728391 (.node 699007 (.leaf 2 0x16c0cb795a478286cc0) (.leaf 3 0xecdb7bc7ad93bea00692a7bc0)) (.node 730787 (.leaf 3 0x29245fae6e2e090565c99bf80) (.leaf 3 0x74560868143700))) (.node 737767 (.node 736447 (.leaf 3 0x66d1605834a2f3640) (.leaf 3 0x6ca120bf6673c189125fc0)) (.node 742061 (.leaf 3 0x3339a48cdb257e6109ba57c0) (.leaf 3 0x1374af8a05c18d595fba0602e6f80)))) (.node 777367 (.node 752251 (.node 749181 (.leaf 2 0x36c95f3f14fba67c0) (.leaf 3 0x19d595f6826579597f05cb265bc0)) (.node 776221 (.leaf 3 0xd26c46162bec131f2480) (.leaf 3 0x18f1442d9b8204b565fc0))) (.node 786333 (.node 783421 (.leaf 3 0x86f5657fe1c17366fd7519eb265bc0) (.leaf 3 0x342ad9d07ae0301c28fc21e141748e83c0)) (.node 789213 (.leaf 3 0x16ffc143df10f8bcb6ae67c0) (.leaf 3 0x1604744dc85200))))) (.node 849293 (.node 808099 (.node 802573 (.node 792383 (.leaf 2 0xd6904b5796fee24544cc0) (.leaf 3 0x644f41cd5100775600)) (.node 804163 (.leaf 3 0x4d92be1c2853f385240) (.leaf 3 0xcffc381a4ccfe6431a257c0))) (.node 843673 (.node 810367 (.leaf 3 0xb54b7e7120b0668e67ef62c6c0ae40) (.leaf 3 0x519a06035074b79545818164e53c0)) (.node 848357 (.leaf 3 0x29c15d1a1b46346c0) (.leaf 3 0xd78620140d9b97f38402e6c80)))) (.node 864727 (.node 855061 (.node 850351 (.leaf 2 0x755503140) (.leaf 3 0x13f7d0b5b26fde82d2d4af40)) (.node 857851 (.leaf 3 0x3307a8c21c15a399f6840c0) (.leaf 3 0x19ac2880886e8e67e4a8d680ad40))) (.node 903403 (.node 896927 (.leaf 3 0x1d5a165704280) (.leaf 3 0xe2a0c8b09f7aa333600)) (.node 905833 (.leaf 3 0x6a96ff00b5b33344940) (.leaf 3 0xa3665fd402c5fc562da257c0))))))) (.node 1214951 (.node 1092591 (.node 978419 (.node 936949 (.node 911579 (.node 909201 (.leaf 2 0x4a94ecf7c0a9ba5fc0) (.leaf 3 0x1266182c6c9af70c4a6af40)) (.node 926077 (.leaf 3 0xa8289dd9318eab003940) (.leaf 3 0x1556840f14192540))) (.node 946261 (.node 944113 (.leaf 2 0xcc39458408c80) (.leaf 3 0x10238061476640450c0)) (.node 977059 (.leaf 3 0x1b034bebde1f9b2c9c68c0) (.leaf 3 0x20d6acbff0382b478b88b5540)))) (.node 1007231 (.node 999241 (.node 983201 (.leaf 2 0x93862c0) (.leaf 3 0x7b253dd02c2f946900)) (.node 1006987 (.leaf 3 0x29862d1ee8c0535653c0) (.leaf 3 0x4c2e9a10253c3380))) (.node 1051073 (.node 1044193 (.leaf 3 0x24eee2302751781024236c0) (.leaf 3 0x4196cd27fc382c584e97c278d5b24fc0)) (.node 1056553 (.leaf 3 0x6893f8c246c9df2f8bb54564fc0) (.leaf 3 0x249904b240511162747f161c5fc0))))) (.node 1175133 (.node 1159841 (.node 1135501 (.node 1123943 (.leaf 2 0x22bab7ae80f0e57393e80) (.leaf 3 0x3564bc186a98f09c1c867564fc0)) (.node 1146373 (.leaf 3 0xc97c68294e88608d1f9bfdc466999494203e6fc0) (.leaf 3 0x3d4d598f27860afd4d1a1648f40))) (.node 1164311 (.node 1163263 (.leaf 3 0x5e8449a72c6080) (.leaf 3 0x22a8a4ec3daa67c0)) (.node 1173313 (.leaf 3 0x16e428d5440c665c0) (.leaf 3 0x41b3793e1662c4080)))) (.node 1203861 (.node 1179429 (.node 1175807 (.leaf 2 0x831140a13d5f40) (.leaf 3 0x2c9ac78a5b00304fc0)) (.node 1200053 (.leaf 3 0x7b5663fe5c73a91136680) (.leaf 3 0xcd4000b6899f5046140))) (.node 1205333 (.node 1204871 (.leaf 3 0x6582615a54cdf80a3740) (.leaf 3 0x5489bab43c98d2735e3c4880)) (.node 1211513 (.leaf 3 0x2a12190b9bc20c63ae6d80) (.leaf 3 0x2d56404649102040)))))) (.node 1461623 (.node 1271167 (.node 1260823 (.node 1219093 (.node 1217077 (.leaf 2 0x219a32dfa6163ba5fc0) (.leaf 3 0x2e10a1ad1225c0)) (.node 1221673 (.leaf 3 0x5194041aa2bb2d462c0) (.leaf 3 0xbb665bca892056441c0))) (.node 1264063 (.node 1263103 (.leaf 3 0x14ff8792d3c4940) (.leaf 3 0x6c96fe070dd2bf004b4580)) (.node 1266301 (.leaf 3 0x11e79bd1d85baa97085b277c0) (.leaf 3 0x1ad40593cbfd745e6d1b1cc30202c9f80)))) (.node 1323367 (.node 1293261 (.node 1274611 (.leaf 2 0x349c6b85a80) (.leaf 3 0x54404e196a99c01a1b8465fc0)) (.node 1309393 (.leaf 3 0x7126a0ad9fb470468d40) (.leaf 3 0x97f41cb666cc5280))) (.node 1397761 (.node 1356023 (.leaf 3 0x196317444460a798dc781a4f80) (.leaf 3 0x2d5906141017d5ee485100)) (.node 1460167 (.leaf 3 0x3ba149cd14802818d41e53c0) (.leaf 3 0x41b375788198c5900))))) (.node 1504501 (.node 1475081 (.node 1464163 (.node 1463313 (.leaf 2 0x6455a05100) (.leaf 3 0x3a3c10e002060ad1d40)) (.node 1472341 (.leaf 3 0x4aac681ba329e244940) (.leaf 3 0x1774cffe12d1914152640))) (.node 1495231 (.node 1484711 (.leaf 3 0x2c0d8d255af890575663c0) (.leaf 3 0x2843579494612b8ed868ac6dc0)) (.node 1498831 (.leaf 3 0x35ee0e1e985f9ef18b608f80) (.leaf 3 0x6d1b70630ecd171386086ae5bc0)))) (.node 1572607 (.node 1552807 (.node 1549591 (.leaf 2 0xd527eb9990294ae40) (.leaf 3 0xa89a991242846180)) (.node 1564481 (.leaf 3 0xa54c7fc3c9ec20b35700) (.leaf 3 0x418d59cfe00b1bf27c6380))) (.node 1578751 (.node 1574513 (.leaf 3 0x10a268c0d27cefc620f74a7e0693283c0) (.leaf 3 0x8508b6729e6186490c75500)) (.node 1584767 (.leaf 3 0x9168339cc1b2440) (.leaf 3 0x26d51a395f3b98f5283a80)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab3 : GoodC 1605151 := ⟨(.node 2443303 (.node 2013733 (.node 1807629 (.node 1700607 (.node 1620733 (.node 1610827 (.node 1606783 (.leaf 2 0x8b7468e53c1452ac2c9f80) (.leaf 3 0x1421c1414d5edc455aa5bc0)) (.node 1615693 (.leaf 3 0x9b257c920d2f0635440) (.leaf 3 0x5a9992393f07a354d0285fc0))) (.node 1696307 (.node 1685503 (.leaf 2 0x3a263e2f8d7b34653c0) (.leaf 3 0x39e4f0cdb24fecc2c5c28fc0)) (.node 1698371 (.leaf 3 0x18c8a2f50a754c0) (.leaf 3 0x583169022734c0)))) (.node 1728479 (.node 1710127 (.node 1700733 (.leaf 2 0x561e30d14a4a4fe40) (.leaf 3 0x142c91cb7aac303944b4580)) (.node 1715709 (.leaf 3 0x9860614e5708d172480) (.leaf 3 0x3d42347a7c4649a0df1d36640))) (.node 1793829 (.node 1730537 (.leaf 3 0xeacce13243485100) (.leaf 3 0x1a21bde90655f302f3640)) (.node 1800773 (.leaf 3 0x428caf6ccc6b468d10124e00) (.leaf 3 0x10c00d589858c0))))) (.node 1892213 (.node 1828993 (.node 1818291 (.node 1814431 (.leaf 2 0x2de75c6900) (.leaf 3 0x1b750ff0122ff30170ab6673c0)) (.node 1823249 (.leaf 3 0x1a3370481a11876580) (.leaf 3 0xc20b0535734c4880))) (.node 1873489 (.node 1855957 (.leaf 3 0xd51bc150ad023c2fd47a4600) (.leaf 3 0xaa124fc2b0c542459c0)) (.node 1889339 (.leaf 3 0x95e871c0e0db5680) (.leaf 3 0x5b2142c04380)))) (.node 1979041 (.node 1948861 (.node 1903631 (.leaf 2 0x146c0f3bc280fc0) (.leaf 3 0x68ae5e47891e47340)) (.node 1954657 (.leaf 3 0x3449fbd133669190d050667c0) (.leaf 3 0x5bd590701ba3a7031c36740))) (.node 1994623 (.node 1983103 (.leaf 3 0xafb703023bc0edba6bc0) (.leaf 3 0x277b0d68d58206bc0)) (.node 2006107 (.leaf 3 0x16ccef45a3428d05b567bc0) (.leaf 3 0xd13c78b05cd95f4fe34164d80)))))) (.node 2328699 (.node 2183703 (.node 2105087 (.node 2088133 (.node 2014403 (.leaf 2 0x7aa8d84980) (.leaf 3 0x2c4ad2f80c5221a3619a06c40)) (.node 2094991 (.leaf 3 0x418d595f57e346c96f3e15b6700) (.leaf 3 0x20c0a6ae63f7e8d23fdb8b356c0))) (.node 2156923 (.node 2112511 (.leaf 3 0xe8f01858c7bec5b2a53c0) (.leaf 3 0x618234729e844c2c9a9f8a433465fc0)) (.node 2161309 (.leaf 3 0x12b4760c9513ac38bb5580) (.leaf 3 0x2d316d130200f35500)))) (.node 2247543 (.node 2236791 (.node 2185181 (.leaf 2 0x137c594440) (.leaf 3 0x755fd523c428875600)) (.node 2240103 (.leaf 3 0x9aa281736430875540) (.leaf 3 0xb2679e282af46b4440))) (.node 2288287 (.node 2270959 (.leaf 3 0x745948935520da253c0) (.leaf 3 0x245c53c715a4e94342c29413f80)) (.node 2293051 (.leaf 3 0x126e84523e1c6fc0) (.leaf 3 0x5b3a45166a975507fab48d23ec0))))) (.node 2410367 (.node 2351863 (.node 2331713 (.node 2329163 (.leaf 2 0x454c0924c0) (.leaf 3 0xcadf020442880)) (.node 2350463 (.leaf 3 0x199ab68c404e8e08763c266e00) (.leaf 3 0x43d0a080aeaf3004f4500))) (.node 2405791 (.node 2358841 (.leaf 3 0x464951c9fbce1b253145180) (.leaf 3 0x220acb37c93124a2d594493fd3c4345c0)) (.node 2408921 (.leaf 3 0x382a4418e2c146c0e5fc0) (.leaf 3 0x31e76296fa2b35c0)))) (.node 2429643 (.node 2415029 (.node 2410679 (.leaf 2 0x190d6376f07f5500) (.leaf 3 0x7553a1d2499e245e4640)) (.node 2423541 (.leaf 3 0x3d527fc78c3b2c0c46980) (.leaf 3 0xe6607d0df558d02c8c2e80))) (.node 2438143 (.node 2435821 (.leaf 3 0x16d5b8ad1a0b9b71072366e00) (.leaf 3 0x33f0f1706cdedd121257393ec0)) (.node 2441407 (.leaf 3 0x41ad594f8625ac36687d8b18b6780) (.leaf 3 0x1020499e02c57c0))))))) (.node 3104473 (.node 2713537 (.node 2572531 (.node 2532601 (.node 2521543 (.node 2443739 (.leaf 2 0xb54c089b5640) (.leaf 3 0x302dab99f388b0d29e43cc89c0)) (.node 2530783 (.leaf 3 0x9a4415a05344c0) (.leaf 3 0x3225388a57b85b55c0))) (.node 2542591 (.node 2533843 (.leaf 2 0xfb3c5085b257c0) (.leaf 3 0x1366f54181b14624700)) (.node 2547571 (.leaf 3 0x29ea216f668cc7d86304fc0) (.leaf 3 0x16ce9d80e032d994f82200)))) (.node 2647123 (.node 2618743 (.node 2573623 (.leaf 2 0x3cd87f8a08d01e40) (.leaf 3 0x156cf839870d9816d081c0)) (.node 2646583 (.leaf 3 0x52b306c1e21f46240) (.leaf 3 0x347691042c4346c0))) (.node 2690047 (.node 2664841 (.leaf 3 0x3a1abe7ac1c27e1049c0) (.leaf 3 0x66a48e27c38468e00)) (.node 2691067 (.leaf 3 0x335fb09cd901142580) (.leaf 3 0x366ca7d405889983c0c6ae40))))) (.node 2934359 (.node 2915327 (.node 2795521 (.node 2717391 (.leaf 2 0x810a46fa888b25780) (.leaf 3 0x3b3000e4895c82f3540)) (.node 2911031 (.leaf 3 0x493814af5e3814202c9e6fc0) (.leaf 3 0x151d5ef985a4305040))) (.node 2923247 (.node 2920153 (.leaf 3 0x6ac29120b786744c0) (.leaf 3 0x125550542bab92146080)) (.node 2927567 (.leaf 3 0x1dde306e1b3e8e40) (.leaf 3 0x122d9c9e4fef82fa29484f4500)))) (.node 2980927 (.node 2957299 (.node 2939681 (.leaf 2 0x2e8d704574480) (.leaf 3 0x16a9b477ad63403506900)) (.node 2967101 (.leaf 3 0x1aa5bd91182df0306b4440) (.leaf 3 0x15ff87925bff05200))) (.node 2997723 (.node 2988451 (.leaf 3 0xb508f5e70d8585e8fa8413253c0) (.leaf 3 0x42c2e6e53cc80d1af8ec6100)) (.node 3097807 (.leaf 3 0x922e40387fdc6f4480) (.leaf 3 0x1ab064c680f6accfa685b80)))))) (.node 3383713 (.node 3156991 (.node 3128771 (.node 3109087 (.node 3104887 (.leaf 2 0x344f83200) (.leaf 3 0x1232a1895d5f1526c0)) (.node 3120643 (.leaf 3 0x9293d850737e1c7bc0) (.leaf 3 0x119c1adbc244fc0))) (.node 3145721 (.node 3145327 (.leaf 3 0x1d2141415d5f31f41166a98fa3c345bc0) (.leaf 3 0x8669397f7a262359d64f2bf841b24fc0)) (.node 3153219 (.leaf 3 0x16c96f1f0b8893f6d463aa67c0) (.leaf 3 0x2985c728a03f4e06040)))) (.node 3221593 (.node 3167551 (.node 3158951 (.leaf 2 0x8445b44c0) (.leaf 3 0xed26343322b3500)) (.node 3210301 (.leaf 3 0xd9b82d14d12078634440) (.leaf 3 0xe1a86aa570d855b2611a3e5fc0))) (.node 3248023 (.node 3241471 (.leaf 3 0xff628241a2c279bf3e01c0668e00) (.leaf 3 0x13649ff2458296ecbfbe2305bc0)) (.node 3263387 (.leaf 3 0xcda347fa34374f789a0eb5540) (.leaf 3 0x11737489aa95c86800))))) (.node 3430769 (.node 3401471 (.node 3396521 (.node 3394051 (.leaf 2 0x2158c806240) (.leaf 3 0x1d987c1490e1536780)) (.node 3401213 (.leaf 3 0x3aa60a34a685380) (.leaf 3 0x7a1815388708eaf40))) (.node 3419137 (.node 3407443 (.leaf 3 0xf56dda9f378617442f34c0) (.leaf 3 0x26d1431e8fa385bc0)) (.node 3421171 (.leaf 3 0x92895448a354c0) (.leaf 3 0x27f9c160d426140c0ae4fc0)))) (.node 3587439 (.node 3462787 (.node 3448693 (.leaf 2 0xc895f950bf5700) (.leaf 3 0x5aaf91176aa0d18eb5700)) (.node 3466447 (.leaf 3 0x16c101e651188e0d2440) (.leaf 3 0x55c3a61100a6ae80))) (.node 3600577 (.node 3587711 (.leaf 3 0xd5590d0aeae2d11b6780) (.leaf 3 0x72ba1c8aa5b05940)) (.node 3612621 (.leaf 3 0x28061ee21b2680) (.leaf 3 0x16a97f02867aad0e28164cc0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab4 : GoodC 3623299 := ⟨(.node 5290003 (.node 4656857 (.node 3955487 (.node 3786721 (.node 3714961 (.node 3633151 (.node 3627739 (.leaf 2 0x2d529f9c28564cf40) (.leaf 3 0x79337e7448b7da8a2b0584e53c0)) (.node 3646457 (.leaf 3 0x835c34b74bff00306fc0) (.leaf 3 0x1b66caa1853393bff4a4235c0))) (.node 3779113 (.node 3747841 (.leaf 2 0x163286a40) (.leaf 3 0xe5604106abe3a07b408c40)) (.node 3780607 (.leaf 3 0xf55054534633c524580) (.leaf 3 0x6938aa8bcd1f706140)))) (.node 3909463 (.node 3884767 (.node 3806951 (.leaf 2 0x63048c0) (.leaf 3 0x24a30e879b485200)) (.node 3901951 (.leaf 3 0xd535f0796a50735f29a3863c0) (.leaf 3 0x996b6c34141457a02c9f9cfb0402a67c0))) (.node 3932767 (.node 3926551 (.leaf 3 0x29ec463880d06b4440) (.leaf 3 0xcd2e1141f4652e172440)) (.node 3940063 (.leaf 3 0x331b03ddb71a048735580) (.leaf 3 0xecfc734809a5740))))) (.node 4216063 (.node 4012213 (.node 3989017 (.node 3965503 (.leaf 2 0xba0a45540) (.leaf 3 0x99a4073bc8ab5600)) (.node 4004831 (.leaf 3 0x1b2fe5868e7cf31a1ba4fc0) (.leaf 3 0x112b8ccd26d46300))) (.node 4187783 (.node 4028867 (.leaf 3 0x41246882147100) (.leaf 3 0x20872443f81b3500)) (.node 4209917 (.leaf 3 0x8768ccfe880e83246a3e560d0366e80) (.leaf 3 0x33357285069ab1b0296c46667c0)))) (.node 4534951 (.node 4493053 (.node 4355599 (.leaf 2 0x1b3318248b4580) (.leaf 3 0x255c151818b41c365c0)) (.node 4495103 (.leaf 3 0x19bc28486366f6d16a6640) (.leaf 3 0xa86ae15f8d85080ab679df089487aa4fc0))) (.node 4578493 (.node 4543543 (.leaf 3 0x16a97f5071b3966c6a6b665bc0) (.leaf 3 0x1aa8d04c798493e400e20b6780)) (.node 4585927 (.leaf 3 0x185c502a4284b80) (.leaf 3 0x1d43101b2d90f2580)))))) (.node 4849627 (.node 4811647 (.node 4700541 (.node 4658447 (.node 4658081 (.leaf 2 0x5e8d0385180) (.leaf 3 0xeaa88611913766c0)) (.node 4693443 (.leaf 3 0x5e6d8f2331600c85e8f00) (.leaf 3 0xb6aec6119b95f86c2e6d00))) (.node 4717989 (.node 4703207 (.leaf 2 0x13f274614500) (.leaf 3 0x1af3e389582346280)) (.node 4800151 (.leaf 3 0x7984d1cc7928a18105905d00) (.leaf 3 0xb2657cf8919f5b41c0a12d5f00)))) (.node 4820349 (.node 4815453 (.node 4815067 (.leaf 2 0xe8a4fa3077c0) (.leaf 3 0x6ca8108f048c0)) (.node 4817047 (.leaf 3 0x6ab33858c11076580) (.leaf 3 0x3a23604e6d530a354c0))) (.node 4830571 (.node 4821431 (.leaf 3 0x10a6ae5609cd33f14366c0) (.leaf 3 0x92d83427467768c75680)) (.node 4844333 (.leaf 3 0xc8e4628f4c7200) (.leaf 3 0xcd405162564fd5d18f6600))))) (.node 5055689 (.node 4885807 (.node 4870111 (.node 4856503 (.leaf 2 0x101b1a1ba57c0) (.leaf 3 0x51923334d6b47300)) (.node 4875547 (.leaf 3 0xc8bfb12d187e8b35600) (.leaf 3 0x67f6304fd7b8d35500))) (.node 5045443 (.node 5037583 (.leaf 3 0x1d5892140bd1b00bd24c80) (.leaf 3 0x1a382c30146a40)) (.node 5053847 (.leaf 3 0xa0bd1ede418b678ec5080) (.leaf 3 0x29e101636589050c0)))) (.node 5115071 (.node 5084671 (.node 5062171 (.leaf 2 0x2ad41799a14e6780) (.leaf 3 0x346c6b45e7e8d0568e00)) (.node 5092243 (.leaf 3 0x50d41a2390bb508f80) (.leaf 3 0x5282730df8f13f1906240))) (.node 5222347 (.node 5147127 (.leaf 3 0x334e9a2e496a4c78c0) (.leaf 3 0x1380c432079bc4a747880)) (.node 5241463 (.leaf 3 0x5db32bf04e3850c4840) (.leaf 3 0x5de8b080a063579af0214b6600))))))) (.node 6339391 (.node 5937123 (.node 5636053 (.node 5429327 (.node 5382071 (.node 5377987 (.leaf 2 0xa2d46a00) (.leaf 3 0x19525c8b283a30166cf40)) (.node 5422763 (.leaf 3 0x519444053c83080) (.leaf 3 0x2495f8114eaa69a320c76663c0))) (.node 5568019 (.node 5438001 (.leaf 2 0x246a2c266e40) (.leaf 3 0x687c71aa58e2088c0)) (.node 5591041 (.leaf 3 0x19a103868ce28db54c0) (.leaf 3 0x8c95f002522cf761f0a514ce57c0)))) (.node 5846293 (.node 5840203 (.node 5830617 (.leaf 2 0x1aea32485bc0) (.leaf 3 0xe8ba6632d53f706040)) (.node 5844623 (.leaf 3 0x2495bc305a84840) (.leaf 3 0x395091b24fe4c564780))) (.node 5871203 (.node 5853181 (.leaf 3 0xf444f454889b54c0) (.leaf 3 0x186053aa8d506880)) (.node 5894753 (.leaf 3 0x12aac16d01986447840) (.leaf 3 0x6b578a541e13580f08eadc0))))) (.node 6233351 (.node 5983807 (.node 5972011 (.node 5961367 (.leaf 2 0x2954ae0b0cb7653c0) (.leaf 3 0x1ba74729f180c17fd5461ef2663c0)) (.node 5977481 (.leaf 3 0x68cbe85b2002da257c0) (.leaf 3 0xa793c3154e8c75500))) (.node 6124189 (.node 6004291 (.leaf 3 0x1d0d5f45c8ea99ad9f7c3280) (.leaf 3 0x6893004782b467b8c69c0)) (.node 6209773 (.leaf 3 0xb66d5f8702c1a4fa2a348880) (.leaf 3 0x1414166cf35eaae3a164caf90c5a00)))) (.node 6299201 (.node 6258463 (.node 6241161 (.leaf 2 0xc7f011a765c0) (.leaf 3 0x5e48b15a5702e43a14249dc0)) (.node 6290679 (.leaf 3 0x3747333869aa73c5907040) (.leaf 3 0x36c8cae73de850af82a3040349e6fc0))) (.node 6314843 (.node 6313701 (.leaf 3 0x65769b180fe8373600) (.leaf 3 0x43b3e008b8d84144c2d80)) (.node 6333433 (.leaf 3 0xcbd162c146140) (.leaf 3 0x3180ae8980c58c0)))))) (.node 6908677 (.node 6749383 (.node 6470769 (.node 6433303 (.node 6428629 (.leaf 2 0x1c3b5a466c0f00) (.leaf 3 0x8b54619431aa53c0)) (.node 6463411 (.leaf 3 0x111687a726f6486a00) (.leaf 3 0xd532f0b05051b3a3ff870836663c0))) (.node 6514303 (.node 6492499 (.leaf 3 0x59b32fff546d2833584040) (.leaf 3 0x699bd286619d82380)) (.node 6526631 (.leaf 3 0xc55562470d92df004daa5fc0) (.leaf 3 0x2d939f43ac480762a3540)))) (.node 6814873 (.node 6791893 (.node 6780799 (.leaf 2 0x67c6b07345c0) (.leaf 3 0x618d593f9c8b149f1a0668e00)) (.node 6802427 (.leaf 3 0x49a868bcd45d4624440) (.leaf 3 0x1aa5262813c4f4740))) (.node 6861731 (.node 6837157 (.leaf 3 0x245f8f4304b574ff5a284fc0) (.leaf 3 0x30cec0ad2a237d64d80)) (.node 6864861 (.leaf 3 0x31622d6e0e3ba63c0) (.leaf 3 0x57323649458a75480))))) (.node 7273087 (.node 7211707 (.node 6932467 (.node 6920197 (.leaf 2 0x37e8d06900) (.leaf 3 0x24c9c78e373c5900)) (.node 7201153 (.leaf 3 0x193b0c0818489940) (.leaf 3 0x5becb0d12285a00))) (.node 7246663 (.node 7230939 (.leaf 3 0x42fe1aeab5378e35680) (.leaf 3 0x904ee35a27418368f00)) (.node 7256783 (.leaf 3 0xf5357c4b46c28468f00286a80) (.leaf 3 0xcded8c35c171676580)))) (.node 7422367 (.node 7293101 (.node 7286021 (.leaf 2 0x20d9bee4245fc0) (.leaf 3 0x56e1bd24db03000)) (.node 7307463 (.leaf 3 0x158e1a58c8b756c0) (.leaf 3 0x32098f069251ee08880))) (.node 7495867 (.node 7438969 (.leaf 3 0x6a8b778e01005980) (.leaf 3 0x14c94fb8b8849250d2400)) (.node 7553859 (.leaf 3 0x365567072083200) (.leaf 3 0x4b0c11a3cafd28324e3f120668e40)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab5 : GoodC 7560293 := ⟨(.node 10223537 (.node 9314639 (.node 8425093 (.node 7880671 (.node 7825907 (.node 7795441 (.node 7572673 (.leaf 2 0x365cc05744c0) (.leaf 3 0xc0b27a82b08019d595f3fac8300)) (.node 7814437 (.leaf 3 0x10ad1b8b8aa5785787672653c0) (.leaf 3 0xbfc0123ac46240))) (.node 7854767 (.node 7848857 (.leaf 2 0x19a33c49a86f00) (.leaf 3 0x375c304889858c0)) (.node 7865719 (.leaf 3 0x8885cb1a33686180) (.leaf 3 0x12c901ef809680ada9cc7140)))) (.node 8026367 (.node 7977547 (.node 7916773 (.leaf 2 0x8da00f924fc0) (.leaf 3 0x101a185ba4fde7470c0)) (.node 8009689 (.leaf 3 0x201ad6a49f3bfc18b705663c5783c8bc0) (.leaf 3 0x23c474453b47380))) (.node 8377087 (.node 8051777 (.leaf 3 0x1c10c1e449862c0) (.leaf 3 0x5b253d160d17f28af93c56c0)) (.node 8381173 (.leaf 3 0x1ccc2ea49e2c230164f80) (.leaf 3 0xafc783053c875200a0ad1e80))))) (.node 9087091 (.node 8740689 (.node 8640979 (.node 8444921 (.leaf 2 0xd1e740b1548f40) (.leaf 3 0x10201b37e8645fd9efd4344fc0)) (.node 8710897 (.leaf 3 0x8f38364a8a61a36580) (.leaf 3 0x943607b4085040))) (.node 9059551 (.node 8960351 (.leaf 3 0x694d6f921186f5580) (.leaf 3 0x3352ffc3c368cca050c0)) (.node 9084007 (.leaf 3 0x356ac72182347d57b1c50ec6ae5bc0) (.leaf 3 0x9577d0b434c58584d80)))) (.node 9170923 (.node 9151489 (.node 9114487 (.leaf 2 0x704ce4d40) (.leaf 3 0x17fcf80f0568d5130d053564fc0)) (.node 9153271 (.leaf 3 0x146cf398985085123cb7af8a03253c0) (.leaf 3 0x1259424702a79f0c355c0))) (.node 9297417 (.node 9225343 (.leaf 3 0x27459783040) (.leaf 3 0x4191068ce370eb5740)) (.node 9306041 (.leaf 3 0x1a0468a316539634266c40) (.leaf 3 0x59625d537c23736c0)))))) (.node 9737041 (.node 9623167 (.node 9410693 (.node 9322283 (.node 9316267 (.leaf 2 0x5f451c0) (.leaf 3 0x20ac9a3dbe1cde84800)) (.node 9388031 (.leaf 3 0x45cdbcd12d161d8345fc0) (.leaf 3 0x128727a53e340d6af25807380))) (.node 9437163 (.node 9435981 (.leaf 3 0x4ac6dd945028475797fe8f3b24fc0) (.leaf 3 0x1e617c371791450c765c0)) (.node 9600233 (.leaf 3 0x53fff1113b2e047b52a6e5fc0) (.leaf 3 0xcbd1a393f308b15f5338fa811ece53c0)))) (.node 9687803 (.node 9637141 (.node 9630903 (.leaf 2 0x3451da8d9b25fc0) (.leaf 3 0xd4051aa20186880)) (.node 9642623 (.leaf 3 0x1a22857238f946040) (.leaf 3 0x34d523c14ecf07583f35c0))) (.node 9716909 (.node 9698107 (.leaf 3 0x6891aa301736bf04a40) (.leaf 3 0xc8994858ab2bdcc71c2a265bc0)) (.node 9733539 (.leaf 3 0xb6adc4092cfc5ac0) (.leaf 3 0x7ce146607355c0))))) (.node 10102783 (.node 9772699 (.node 9739379 (.node 9738511 (.leaf 2 0xd1d144140) (.leaf 3 0x4b146a8b4216c0af00)) (.node 9751033 (.leaf 3 0x40fc59aacc506f4480) (.leaf 3 0x2180bd549f98087a4500))) (.node 10074343 (.node 9996253 (.leaf 3 0x114880d72e150a0ae00) (.leaf 3 0x12425455a832de4e4c8880)) (.node 10090873 (.leaf 3 0x244c266f59114b608f5ed47300) (.leaf 3 0x34c3a3c80db5600)))) (.node 10130431 (.node 10108927 (.node 10104823 (.leaf 2 0x6a94545a4700) (.leaf 3 0x3a34583685300)) (.node 10113023 (.leaf 3 0x1a32c6f8068c05b5657fe02c0c6af80) (.leaf 3 0x2d993b6348c003873c0))) (.node 10184473 (.node 10151077 (.leaf 3 0x706462d927e7006980) (.leaf 3 0x1689839c2ad1f26c0)) (.node 10215809 (.leaf 3 0x1275a4872462b451c0) (.leaf 3 0x1f58ce515ab9af9f0bf3257c0))))))) (.node 11967583 (.node 11142809 (.node 10589653 (.node 10436131 (.node 10297167 (.node 10253799 (.leaf 2 0x4fd5c043940) (.leaf 3 0x9da0d1b30378900b64657c0)) (.node 10346027 (.leaf 3 0x33310e05933232c874480) (.leaf 3 0x1d53020683080))) (.node 10475107 (.node 10440271 (.leaf 2 0x1248ec18124dc0) (.leaf 3 0x3bae479aa488c6940)) (.node 10578343 (.leaf 3 0x2d9eef156aba6bc7a80) (.leaf 3 0x14aaf4e31b1b06a80)))) (.node 10845083 (.node 10738303 (.node 10659871 (.leaf 2 0xa65fe7b20b6600) (.leaf 3 0x561b32ffba16b64b79561232480)) (.node 10762317 (.leaf 3 0x16288d589c47a40) (.leaf 3 0x34a79b5322d1147151e6d40))) (.node 10858433 (.node 10854541 (.leaf 3 0x46bd1b0a509423c9fa605a00) (.leaf 3 0x4953b06092be644a80)) (.node 10872669 (.leaf 3 0x30ec0e27945900) (.leaf 3 0xfcc5e6a82482c80))))) (.node 11776777 (.node 11693163 (.node 11654301 (.node 11158349 (.leaf 2 0xcd0034664540) (.leaf 3 0x334657d49d9181e4cdfc9647f4580)) (.node 11690801 (.leaf 3 0x35abcb638f303c0e924fc0) (.leaf 3 0x3aa9122990c160675657c0))) (.node 11706501 (.node 11693321 (.leaf 3 0x38435480f36c0) (.leaf 3 0x7667f98d9dd35e6e86a80)) (.node 11712551 (.leaf 3 0x196f0d382922c9e00) (.leaf 3 0x521e495e2c78c0)))) (.node 11874119 (.node 11807731 (.node 11783143 (.leaf 2 0x1558192500) (.leaf 3 0x7f30ca926d79869c0)) (.node 11858663 (.leaf 3 0x52cc3d6cbc100c6ae80) (.leaf 3 0x17d01c4aaf945b00))) (.node 11942071 (.node 11889571 (.leaf 3 0x36758d4c274745f06100) (.leaf 3 0x3b9896ff487900)) (.node 11961847 (.leaf 3 0x75774f8d23a30e05b566bc0) (.leaf 3 0x9a1ce28375078431b2700)))))) (.node 12855967 (.node 12534271 (.node 12420271 (.node 11992703 (.node 11984993 (.leaf 2 0x33abc4041c0) (.leaf 3 0x19bb1a286ce9045940)) (.node 12390253 (.leaf 3 0xb54ded87139983e6c8af80) (.leaf 3 0x5444d63ce610ca5700))) (.node 12474367 (.node 12436729 (.leaf 3 0x468dcec56d9c8d8bb508d40) (.leaf 3 0x75a50e433475b88380db6663c0)) (.node 12500143 (.leaf 3 0x1b410d19f07141ba5fc0) (.leaf 3 0x11b0c7a0a45240)))) (.node 12627623 (.node 12595721 (.node 12540421 (.leaf 2 0x364f7c005818166ce73c0) (.leaf 3 0x43076ae57db02da7fa10088668e67c0)) (.node 12620471 (.leaf 3 0x4fc03816f06a40) (.leaf 3 0x1d13a0d1a76246880))) (.node 12678781 (.node 12662513 (.leaf 3 0x2dc5163c07380) (.leaf 3 0x1861c695a4e9200744400)) (.node 12840391 (.leaf 3 0x75935e241cd131d36252480) (.leaf 3 0x3cd8a40251ab6780))))) (.node 13523341 (.node 12949751 (.node 12880501 (.node 12864211 (.leaf 2 0x70923427740) (.leaf 3 0x5aabc18d3c0c9b25fc0)) (.node 12917591 (.leaf 3 0x44ef1e25906180) (.leaf 3 0x1e4f78301ea63f34c0))) (.node 13028863 (.node 12967807 (.leaf 3 0x1b30284ff780702e6d40) (.leaf 3 0x8cc60f384007840)) (.node 13481563 (.leaf 3 0x2a695e386cebca300cb6657c0) (.leaf 3 0x1a3c7331ea67493e3c67c0)))) (.node 13591673 (.node 13570411 (.node 13535881 (.leaf 2 0xe6d11d25c0) (.leaf 3 0x31fe47a66c5080)) (.node 13574509 (.leaf 3 0x1030e23386180) (.leaf 3 0xd68dda31326de50704500))) (.node 13621633 (.node 13604853 (.leaf 3 0x1d5b80e1c36567051a86c80) (.leaf 3 0x2bab6341418a2536c0)) (.node 13631449 (.leaf 3 0xb549fc4858d939548f27ffe46b4780) (.leaf 3 0xe1e867aaff7a1e563565fc0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab6 : GoodC 13671523 := ⟨(.node 18872043 (.node 15821177 (.node 14610333 (.node 14350559 (.node 13815097 (.node 13712459 (.node 13674313 (.leaf 2 0x24ad145980) (.leaf 3 0x88386c2aea546b45c0)) (.node 13794593 (.leaf 3 0x27646426cdbed0e05e8dc0) (.leaf 3 0xb2f0d3c0e0e8366f00))) (.node 13843409 (.node 13822121 (.leaf 2 0x6f5c6040) (.leaf 3 0xdae068a7cd31b9a63c0)) (.node 13864751 (.leaf 3 0x1b2d1c068b1a07100) (.leaf 3 0x3342f0988bde05900)))) (.node 14461047 (.node 14415007 (.node 14351863 (.leaf 2 0x2103940) (.leaf 3 0x33abd4991c211008300)) (.node 14433791 (.leaf 3 0xd51361471bc8f35600) (.leaf 3 0x354681c75aa8eb83b3480))) (.node 14585827 (.node 14546291 (.leaf 3 0x1d129e3c81014ff810f050812317d80) (.leaf 3 0x1d126bb0f8da3543c60c0)) (.node 14588489 (.leaf 3 0x46880871236680) (.leaf 3 0x122c508e8929407b00))))) (.node 15545569 (.node 15021067 (.node 14819437 (.node 14614923 (.leaf 2 0x54e8dae85140) (.leaf 3 0x922bf5048613e1f533cdd00)) (.node 14990809 (.leaf 3 0x116c4246ae5c2c7880) (.leaf 3 0x4945fd8f355c745180))) (.node 15122419 (.node 15112501 (.leaf 3 0x5523a0840953c9125640) (.leaf 3 0x9c02fd54f04140)) (.node 15236201 (.leaf 3 0x59d1606cdb39a878c0) (.leaf 3 0x859b329f490e482249f148880)))) (.node 15705309 (.node 15636367 (.node 15627211 (.leaf 2 0xd62008080) (.leaf 3 0x914507056020071c0)) (.node 15660233 (.leaf 3 0x3406224d1e07d14366c0) (.leaf 3 0x2a8d1a231ac8746c0))) (.node 15739763 (.node 15713989 (.leaf 3 0x37018d1610236156cf80) (.leaf 3 0x17e869aac7a8c054c0)) (.node 15761407 (.leaf 3 0x767c58a79a187800) (.leaf 3 0x3a49cc1c5e2b52d71035780)))))) (.node 17433019 (.node 16716121 (.node 16015969 (.node 15866551 (.node 15822001 (.leaf 2 0x1a405180) (.leaf 3 0x6fb43e4db058e35480)) (.node 15980641 (.leaf 3 0x3f988428284e8fdbf88f05700) (.leaf 3 0x1aff68b77e11a10146ce57c0))) (.node 16090817 (.node 16047331 (.leaf 3 0x1cf8383b546b4580) (.leaf 3 0x1125638374afb701b524ec0)) (.node 16115467 (.leaf 3 0x27c5c18d5f23847ac0) (.leaf 3 0xd2677c0bd6282944140)))) (.node 16905149 (.node 16842751 (.node 16754173 (.leaf 2 0x511848140) (.leaf 3 0x45e22f1ed584340d6aec0)) (.node 16888811 (.leaf 3 0x102b16b9b150b3608e57c0) (.leaf 3 0x15f00c63480c7300))) (.node 17269771 (.node 16908159 (.leaf 3 0x13f820b18645f4580) (.leaf 3 0x1ab3665beac8749d530b9395500)) (.node 17305681 (.leaf 3 0x133854943a58fb5640) (.leaf 3 0xcc72d0e48b445923524dc0))))) (.node 18372779 (.node 18167671 (.node 17916033 (.node 17472841 (.leaf 2 0x34479987080) (.leaf 3 0x2223ce24495530661d6a0cc0)) (.node 17980343 (.leaf 3 0x1956f54881d960c4080) (.leaf 3 0x9fd6f87b4ced09300))) (.node 18297577 (.node 18174181 (.leaf 3 0x2b40312ac4980) (.leaf 3 0x29fab169a5f88100)) (.node 18333547 (.leaf 3 0x7bde34d5720c1c265c0) (.leaf 3 0x30b38e5f3c5a40)))) (.node 18633731 (.node 18561311 (.node 18487087 (.leaf 2 0x3c2b4733f3b208840) (.leaf 3 0x7559ca5203678561936640)) (.node 18618393 (.leaf 3 0x754b7fc48793f2c70c0) (.leaf 3 0x3b300943a34a998d0d2479bd00))) (.node 18802101 (.node 18773771 (.leaf 3 0x2d58790b11180e8366ec0) (.leaf 3 0x36c95f95f0f1ce85880)) (.node 18814727 (.leaf 3 0x287dc77452562f212a2c9e57c0) (.leaf 3 0xd6132be8f16db5808040))))))) (.node 21170041 (.node 19540883 (.node 19375381 (.node 19274609 (.node 18874367 (.node 18874311 (.leaf 2 0xd5e0286000) (.leaf 3 0x1785550505cde57c1080)) (.node 19261309 (.leaf 3 0xb0aeb94e91b56fed30905a3677c0) (.leaf 3 0x102d868403470468d40))) (.node 19299851 (.node 19281271 (.leaf 2 0x8d39a46280) (.leaf 3 0x7340b1278304fc0)) (.node 19321517 (.leaf 3 0x8a207f447431c0) (.leaf 3 0x1d99e98609f05210a0a2b1bf40)))) (.node 19398619 (.node 19379191 (.node 19375501 (.leaf 2 0x24b343840) (.leaf 3 0x170b11c487680ae80)) (.node 19396177 (.leaf 3 0x68b10833352a90db5600) (.leaf 3 0x3356342c63c8312a6bc0))) (.node 19476979 (.node 19471021 (.leaf 3 0xa83e041204ce59bea59e909b257c0) (.leaf 3 0x94848c4e8d5b253c0)) (.node 19492019 (.leaf 3 0x13b08d05645b00) (.leaf 3 0x4cd5e4b40e05b5657ee44774740))))) (.node 20368423 (.node 20205421 (.node 20138911 (.node 19544061 (.leaf 2 0x6deacaffd4582e6d00) (.leaf 3 0x57f689a1f78d9548dc0)) (.node 20147863 (.leaf 3 0x68a8bb55593e9331a124ec0) (.leaf 3 0x680c16d1891209508380))) (.node 20270743 (.node 20223579 (.leaf 3 0x5bdfb8d256d12470468d40) (.leaf 3 0x1933c3cfb60c25034651e53c0)) (.node 20302153 (.leaf 3 0x49ac0f0c5523d8e31a0b6af40) (.leaf 3 0x1a4311f9a4341108334653c0)))) (.node 20594291 (.node 20393983 (.node 20380543 (.leaf 2 0x2c4c282da665fc0) (.leaf 3 0x58c43275c72c0)) (.node 20587003 (.leaf 3 0x180f7c934427ed20b6780) (.leaf 3 0x9155b8a8a17fc5840))) (.node 20974153 (.node 20880499 (.leaf 3 0x21a4fa4f5c95aa646ac8940) (.leaf 3 0x24b55ae409c006800)) (.node 20994751 (.leaf 3 0xd56f651c4a94245940) (.leaf 3 0x1a861ad39082525c0)))))) (.node 23438131 (.node 22368223 (.node 21487573 (.node 21318727 (.node 21172663 (.leaf 2 0x234c5b4580) (.leaf 3 0x93a255449297c6ac0)) (.node 21475231 (.leaf 3 0x5aba5f38485f62837780) (.leaf 3 0xd12fedf16b65cc447280))) (.node 21714733 (.node 21709693 (.leaf 3 0x51003a3cda3b5dc47b80) (.leaf 3 0xf558b60d7558110b6740)) (.node 21752447 (.leaf 3 0x11a32bf840db1ab081c0) (.leaf 3 0x15650d180840523480)))) (.node 23382097 (.node 22541503 (.node 22436621 (.leaf 2 0x1b64a7f0a06b565fc0) (.leaf 3 0x7575856811ac10c7880)) (.node 23308601 (.leaf 3 0x36d618a0bfb16305fc0) (.leaf 3 0xecbd390424b90c47a00))) (.node 23412999 (.node 23386323 (.leaf 3 0x765b49180384000) (.leaf 3 0x1d5244414cd87080)) (.node 23424007 (.leaf 3 0x16ab14c598144e8dc0) (.leaf 3 0x6ae46810a1924c0))))) (.node 23895847 (.node 23615059 (.node 23563621 (.node 23517257 (.leaf 2 0x31063508d00) (.leaf 3 0x11ec8d0ec2c7c4680)) (.node 23580517 (.leaf 3 0x99c473d9a580604440) (.leaf 3 0x211e43cb75c6a00))) (.node 23857573 (.node 23732909 (.leaf 3 0xbbec1f9a63b288940) (.leaf 3 0x46888047c9b0160ff5740)) (.node 23882191 (.leaf 3 0x1a31cc482c99bf050bb5680) (.leaf 3 0x1a3761a4bbd78e8535657c0)))) (.node 23986173 (.node 23936383 (.node 23932641 (.leaf 2 0x2b4716631e25c0) (.leaf 3 0x3a36800c13f1e24964d40)) (.node 23982271 (.leaf 3 0x26d11e5051b9a65c490b5700) (.leaf 3 0x1a2fb0e0d14601a4ec0))) (.node 24490903 (.node 24047663 (.leaf 3 0x7aa85471e13369bd23b3540) (.leaf 3 0x234c49a3c0bff48880)) (.node 24818671 (.leaf 3 0x36ce6f71a9daeab407ca78f8c898c0) (.leaf 3 0x32a11a124d7fe07100)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab7 : GoodC 24845047 := ⟨(.node 31667221 (.node 27553751 (.node 25931743 (.node 25346017 (.node 25100287 (.node 25034561 (.node 24948263 (.leaf 2 0x9b04789c290356c0) (.leaf 3 0x1874bf8401a6a96f582735c0)) (.node 25072651 (.leaf 3 0x75483d070bfad21a3ba63c0) (.leaf 3 0xd531ffc0c8339408690e124e5bc0))) (.node 25239911 (.node 25180357 (.leaf 2 0x33fc00109263c0) (.leaf 3 0x38fc2c4fc03e3c4fc0)) (.node 25254883 (.leaf 3 0x1a352f179a73d8380ceae80) (.leaf 3 0x1124c6cb0702550db5540)))) (.node 25727533 (.node 25682407 (.node 25357567 (.leaf 2 0xa93460e35680) (.leaf 3 0x1305b57b3b57130c1880)) (.node 25719931 (.leaf 3 0x34501e8709fa1c47900) (.leaf 3 0x7ce0b24c3b4500))) (.node 25859167 (.node 25772743 (.leaf 3 0x24b14d4408fa165ba4fc0) (.leaf 3 0x32003c375790b5500)) (.node 25891633 (.leaf 3 0x1280b1e5ff8601a4d40) (.leaf 3 0x124ef9a4704e95f65c0fb54c0))))) (.node 27173161 (.node 26105407 (.node 26055571 (.node 25970047 (.leaf 2 0x4fd8aa3c5bc0) (.leaf 3 0x2bbb040ba8038164dc0)) (.node 26076073 (.leaf 3 0x143d07048593d4e41b2b4af00) (.leaf 3 0xe4c61e36684d07080))) (.node 27095069 (.node 27038491 (.leaf 3 0x2ff3c4d1475515a32124c0) (.leaf 3 0x76357739162df3186b00)) (.node 27146299 (.leaf 3 0x28738405eac380c2b91f00) (.leaf 3 0x4fefd471aadc246800)))) (.node 27343461 (.node 27225493 (.node 27178653 (.leaf 2 0xe5406940) (.leaf 3 0x11ef03cd53a62373480)) (.node 27241603 (.leaf 3 0x3a66d1e1da23c28c0) (.leaf 3 0x1b392d1616e8b672ffffc3853c0))) (.node 27366131 (.node 27346961 (.leaf 3 0x82e16257182e3580) (.leaf 3 0x3452330d5b3af5c6800)) (.node 27454467 (.leaf 3 0x3336304580c8980) (.leaf 3 0x1eaa1e121bf8b756c0)))))) (.node 29263903 (.node 28865957 (.node 27727871 (.node 27630133 (.node 27589567 (.leaf 2 0x11a039823a423400) (.leaf 3 0x958e306003652136680)) (.node 27671227 (.leaf 3 0x40586378487000) (.leaf 3 0x1b8e243a49a1611a36600))) (.node 28715513 (.node 28699439 (.leaf 3 0x415c360d277082a3500) (.leaf 3 0x6acc98a53301a06b80)) (.node 28794323 (.leaf 3 0x1bae8d03e40433440) (.leaf 3 0x16aafe6a4011d068c0)))) (.node 29064703 (.node 28985503 (.node 28922111 (.leaf 2 0x6adb48433680) (.leaf 3 0x195361feaa33c5a40)) (.node 29003263 (.leaf 3 0x18c5186af0645ac0) (.leaf 3 0x27ff1b366621321b6700))) (.node 29097947 (.node 29094283 (.leaf 3 0x1aa5fd1091b3b55e1edba73c0) (.leaf 3 0x1b873558c3100)) (.node 29200617 (.leaf 3 0x826790299b47425b083aa4fc0) (.leaf 3 0x4c800f0a03800))))) (.node 31273369 (.node 30232903 (.node 30027757 (.node 29802709 (.leaf 2 0x36f52099c0) (.leaf 3 0x831f1e53e2424b6640)) (.node 30215131 (.leaf 3 0x90ad1de0314830c0) (.leaf 3 0x1d527eeee3a4c9bb2e2656941e40))) (.node 30648851 (.node 30282473 (.leaf 3 0x1996c706492d7062c0) (.leaf 3 0x17366847048bd5069c0)) (.node 31215901 (.leaf 3 0x412f10a2ee96fbc86040) (.leaf 3 0x59b107ac7fd212480)))) (.node 31400981 (.node 31303627 (.node 31276417 (.leaf 2 0x1a37bd1726700) (.leaf 3 0x3351aa03d6cbfc3940)) (.node 31395377 (.leaf 3 0xecb7ca0e212d9232500) (.leaf 3 0xb508f88090535721646f4400))) (.node 31603433 (.node 31463573 (.leaf 3 0x5b34418bc8d9075540) (.leaf 3 0xa557f68d2b8644034c0)) (.node 31643917 (.leaf 3 0xcaaf898e2b1c47900) (.leaf 3 0x15f60e0f0926040e0a6ad40))))))) (.node 36965983 (.node 33804929 (.node 32209059 (.node 31981567 (.node 31735029 (.node 31678487 (.leaf 2 0x4a714124c00) (.leaf 3 0x1a67039870e78fea433500)) (.node 31975711 (.leaf 3 0x4090a0b27f40a31121a6892d5500) (.leaf 3 0x354bffba3214d593fba8bb5780))) (.node 32098687 (.node 32061833 (.leaf 2 0xd59353500446bc0) (.leaf 3 0xa9a43414d5acd307840)) (.node 32147729 (.leaf 3 0x2c7d47949e07100) (.leaf 3 0xecb70059d9d82d08100)))) (.node 33554167 (.node 33292033 (.node 32215747 (.leaf 2 0x5aaadb46980) (.leaf 3 0x16f01fde57347a007200)) (.node 33426781 (.leaf 3 0x14f7d01c6ae667022dba63c0) (.leaf 3 0x9c297f34a3ccceb08b4500))) (.node 33687103 (.node 33673207 (.leaf 3 0xa54fff23e0d27aa21089aa83c0) (.leaf 3 0x31682ed5e4d01c1ba53c0)) (.node 33728503 (.leaf 3 0xcfae8f1b253d8b19060568e57c0) (.leaf 3 0x4dd5ca038ecd3ffb88080))))) (.node 34962903 (.node 34581529 (.node 33816533 (.node 33810431 (.leaf 2 0x3347c4e86b00) (.leaf 3 0x429abb06034bb0170675657c0)) (.node 34575349 (.leaf 3 0x35064e347147186e324fc0) (.leaf 3 0x90028955c98604480))) (.node 34845337 (.node 34824883 (.leaf 3 0xf45e3e164d943000) (.leaf 3 0x92c9106a3224734640)) (.node 34897123 (.leaf 3 0xa1017248d8520365c0) (.leaf 3 0x60c7c947b5c8244c0)))) (.node 35966191 (.node 35765003 (.node 35225257 (.leaf 2 0x7493282fc8140) (.leaf 3 0xeacebf8121c4c0e35440)) (.node 35849279 (.leaf 3 0x105f72053c8c874500) (.leaf 3 0xc1068a6af954d48900))) (.node 36457951 (.node 36315871 (.leaf 3 0x10249d0d6a2029e1378269ba57c0) (.leaf 3 0x1f1629114f94b8f35580)) (.node 36612607 (.leaf 3 0x801702454760f05b54cd5e67c0) (.leaf 3 0x95279135870a1257c0)))))) (.node 38570863 (.node 37604207 (.node 37258519 (.node 37167323 (.node 36977503 (.leaf 2 0x6e5c6880) (.leaf 3 0xf56d92b11cd1762c4457c0)) (.node 37224163 (.leaf 3 0x1d553761c264b7a5a4433540) (.leaf 3 0x777b14184ac4344c0))) (.node 37284563 (.node 37267547 (.leaf 3 0xb550e8191ad2546940) (.leaf 3 0x202c9d2b850f2187000)) (.node 37601303 (.leaf 3 0x745cc919fa03f34c0) (.leaf 3 0x296c2da38f3176b8af40)))) (.node 37748663 (.node 37741567 (.node 37625843 (.leaf 2 0xa27238c45580) (.leaf 3 0x3352f2e9122445e4580)) (.node 37744073 (.leaf 3 0x16ccb03aafabb2e06300) (.leaf 3 0x106cddd421021c6980))) (.node 38533683 (.node 38273023 (.leaf 3 0x1540c10d5e63cb48d57da5c9980) (.leaf 3 0x12b343cb4da64814b7663c0)) (.node 38562121 (.leaf 3 0x66b4251a13446080) (.leaf 3 0x2dd27e878ca569a50da5500))))) (.node 38950819 (.node 38769959 (.node 38740291 (.node 38635141 (.leaf 2 0xd12d1c08345c0) (.leaf 3 0xeccb28f22178460c0)) (.node 38752051 (.leaf 3 0xb367af9468283a068c0) (.leaf 3 0x140b166044080))) (.node 38889701 (.node 38797201 (.leaf 3 0x74513c196bab27d60d0ff5540) (.leaf 3 0x6893f9fc1c5b158802b4667c0)) (.node 38941801 (.leaf 3 0x2a9a83e04c5a606357d5eec8280) (.leaf 3 0x1e60955cb1b25c0)))) (.node 39095643 (.node 39081983 (.node 39056341 (.leaf 2 0x568ea81015a3e40) (.leaf 3 0x1d152ca0f5a86b5640)) (.node 39090943 (.leaf 3 0x3ece1885c921fe350ceaf80) (.leaf 3 0x8593b771457b8bb5540))) (.node 40319593 (.node 40287241 (.leaf 3 0x2d56202285415a33ee8b755c0) (.leaf 3 0x14844c943ec65aa5fc0)) (.node 40349131 (.leaf 3 0x175746e689aac7840) (.leaf 3 0x14fd0c27c0305bc0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab8 : GoodC 40363531 := ⟨(.node 51454939 (.node 47037761 (.node 43057151 (.node 40864899 (.node 40601887 (.node 40438967 (.node 40407541 (.leaf 2 0x94d608080) (.leaf 3 0xaaea382346695e38164d80)) (.node 40497367 (.leaf 3 0xbcd2346cb46980) (.leaf 3 0xac420fb54b7bd907ac0))) (.node 40711903 (.node 40656991 (.leaf 2 0x279b316c60c0) (.leaf 3 0x24ad10339570a20f5b257c0)) (.node 40763081 (.leaf 3 0x8608e5b0e3e4b4c0c7b40) (.leaf 3 0x554cf0cbe1111b887b40)))) (.node 41900533 (.node 41383779 (.node 40894347 (.leaf 2 0x248e4847940) (.leaf 3 0x2d544266a888d0982e6cc0)) (.node 41776351 (.leaf 3 0x5b3c07c382749fb37149880) (.leaf 3 0xb9b148672a0b1104c0))) (.node 42637201 (.node 42318361 (.leaf 3 0x136656e0915c1940) (.leaf 3 0x12243c25276aa9fb47980)) (.node 43023859 (.leaf 3 0x2d5de0ca426c9305500) (.leaf 3 0x18fe18eaac6807940))))) (.node 46612227 (.node 44579441 (.node 43441711 (.node 43381661 (.leaf 2 0x8349d98c089b80) (.leaf 3 0x365d7054911cec8080)) (.node 44401961 (.leaf 3 0x1d12856480a7cfe8e680ad40) (.leaf 3 0x11aa50f25c4cc09000))) (.node 44922727 (.node 44731051 (.leaf 3 0xc1b57243e006080) (.leaf 3 0x6a514b14da241ba57c0)) (.node 45083221 (.leaf 3 0x29527e4e9048c451636540) (.leaf 3 0xefa801a29ea186bc0)))) (.node 46770331 (.node 46749019 (.node 46631513 (.leaf 2 0x10b9b82bc363400) (.leaf 3 0x2754c8958dc3f3740)) (.node 46763263 (.leaf 3 0x3ac867447798db54c0) (.leaf 3 0x3458d28d55212a6680))) (.node 46847887 (.node 46787663 (.leaf 3 0x60409083214a6653a347e5fc0) (.leaf 3 0x24bf9009afc7840)) (.node 46879463 (.leaf 3 0x1b838c43100) (.leaf 3 0x87023c2074c88c0)))))) (.node 48991561 (.node 47776087 (.node 47496349 (.node 47217151 (.node 47155343 (.leaf 2 0x135b008900) (.leaf 3 0x927a74384ce06a00)) (.node 47349481 (.leaf 3 0x45a374e1d888abe870c0) (.leaf 3 0xd16f87355457b09000))) (.node 47697857 (.node 47564813 (.leaf 2 0xc5b0cb5540) (.leaf 3 0x3a9abc1be34bd5888f44c0)) (.node 47717233 (.leaf 3 0x2b46cfd0c455458c0) (.leaf 3 0x1e4a3cddd41eb6600)))) (.node 47941923 (.node 47792707 (.node 47788633 (.leaf 2 0xb6614907280) (.leaf 3 0x33c430d40ce603280)) (.node 47860013 (.leaf 3 0x2726170e387d686940) (.leaf 3 0x92638488a5250d754c0))) (.node 47972291 (.node 47962591 (.leaf 3 0xb7e6c0e037478da068c0) (.leaf 3 0x6cac211a4e78b35640)) (.node 48035303 (.leaf 3 0x12a3c791063079be50675700) (.leaf 3 0x244eda7a285bb948000))))) (.node 50142241 (.node 49929161 (.node 49670077 (.node 49569781 (.leaf 2 0x2d551a354a140) (.leaf 3 0x68a5d58e5b34da8c9257c0)) (.node 49689823 (.leaf 3 0xb566e9471aac1846980) (.leaf 3 0x866465a894d9bc1048280))) (.node 50000701 (.node 49938051 (.leaf 3 0xcfc14eaa7c3840) (.leaf 3 0x2f90c79df09754c0)) (.node 50086901 (.leaf 3 0x15a3a54f1c3ba5bfa122036540) (.leaf 3 0xb7bd05aa84080668f95f88448040)))) (.node 50509721 (.node 50317313 (.node 50200193 (.leaf 2 0x8508edfa19a66c0) (.leaf 3 0xc7f0a27ebc4bae6f00)) (.node 50460671 (.leaf 3 0x24b3692438d27d79c3857c0) (.leaf 3 0x34b437d5654e080c0))) (.node 51414529 (.node 50559701 (.leaf 3 0x54a06b44c331876640) (.leaf 3 0xa6028fa335f9c08880)) (.node 51439483 (.leaf 3 0x122c8382a6c6b4700) (.leaf 3 0xd9598768a07c5840))))))) (.node 57725771 (.node 54420991 (.node 52062803 (.node 51766023 (.node 51534187 (.node 51518707 (.leaf 2 0x26ef8e856811e40) (.leaf 3 0x12579e2dec6aca7a8c5840)) (.node 51715991 (.leaf 3 0xb264b4e2487f0f2500) (.leaf 3 0x160091f4c5840))) (.node 51860197 (.node 51767467 (.leaf 2 0x1eaa2c39c0) (.leaf 3 0x8366f8da90176607800)) (.node 51943411 (.leaf 3 0x3b7c318593889aa4fc0) (.leaf 3 0x289945732227a31c124ec0)))) (.node 54001561 (.node 52145803 (.node 52107961 (.leaf 2 0x49c39a88140) (.leaf 3 0x1d142358f2fff0e086ad00)) (.node 52310227 (.leaf 3 0x3b302db106893ab47b4540) (.leaf 3 0xe2c25136870a980))) (.node 54307867 (.node 54233191 (.leaf 3 0x1a2832a48b661fad265bc0) (.leaf 3 0x64b47198cd212400)) (.node 54329941 (.leaf 3 0x16870d688add1b2640) (.leaf 3 0x158dc8c342261458fb5600))))) (.node 54918223 (.node 54690359 (.node 54450943 (.node 54441179 (.leaf 2 0xb800b05ce4e53c0) (.leaf 3 0x5757960ef6686807180)) (.node 54660181 (.leaf 3 0x344a7fca87b6e9af4a008200) (.leaf 3 0x22c42c17461f24c0))) (.node 54735487 (.node 54691081 (.leaf 3 0x9d0eea9903b40) (.leaf 3 0x15f3731d6aa59d47b44c0)) (.node 54906671 (.leaf 3 0x1cd599f2dc0872b5cd408a00) (.leaf 3 0xe8b8f71a0764363400)))) (.node 55358029 (.node 55243633 (.node 55156159 (.leaf 2 0xbda87180) (.leaf 3 0x2062364a0cc47900)) (.node 55276447 (.leaf 3 0x68c8580785f2870c0) (.leaf 3 0x1b2af7f1f1648f1e087080))) (.node 55467921 (.node 55457293 (.leaf 3 0x126641420972ec80468dc0) (.leaf 3 0x2c7c3074ec6b4580)) (.node 57409463 (.leaf 3 0x344808871758fc15b54c0) (.leaf 3 0x24d9b28e13b401235850df40)))))) (.node 60494999 (.node 59247967 (.node 58103407 (.node 57885797 (.node 57843959 (.leaf 2 0x3a359a348a40) (.leaf 3 0x267e185c84040)) (.node 58006231 (.leaf 3 0x2d58bd21c855f6473400) (.leaf 3 0x775663ce6a3cd582a088280))) (.node 58344961 (.node 58188639 (.leaf 3 0x16540c19eb27c88d88b00) (.leaf 3 0x852a8902898e191b2700)) (.node 58412703 (.leaf 3 0xaa4360e1418468dc0) (.leaf 3 0x5b62442a38d04880)))) (.node 59967121 (.node 59440291 (.node 59390587 (.leaf 2 0x283cbc9280) (.leaf 3 0xd96cef0f296e47800)) (.node 59929531 (.leaf 3 0x16adf7d722244a3120b6640) (.leaf 3 0x5bd78e18ebc7840))) (.node 60433817 (.node 60430681 (.leaf 3 0x1249f3f44c2243a608940) (.leaf 3 0x7ababa0211b112a901e40)) (.node 60473341 (.leaf 3 0x870478cc5870c0) (.leaf 3 0x1b3139c38148c06240))))) (.node 62927121 (.node 62515459 (.node 62363551 (.node 61293191 (.leaf 2 0x4bd088800) (.leaf 3 0x13f6a97240693caffa4a080)) (.node 62431801 (.leaf 3 0x57dbe2127b8304088693ec0) (.leaf 3 0x13f23d244993c6840))) (.node 62607443 (.node 62548897 (.leaf 3 0x9b4683a291b5b1e06540) (.leaf 3 0xb552ebe20d149e0b35440)) (.node 62789431 (.leaf 3 0x3462e8fb0f90fcd505c6000) (.leaf 3 0x11cab4c580f040f987000)))) (.node 63428483 (.node 63272401 (.node 63037927 (.leaf 2 0x6ac30ed232440) (.leaf 3 0x4020353060c35480)) (.node 63291647 (.leaf 3 0x2a062f349a20734480) (.leaf 3 0x4fd98e110296a4034c0))) (.node 63831577 (.node 63469391 (.leaf 3 0xd16f87287fe433700) (.leaf 3 0xd593911cc649275480)) (.node 63955267 (.leaf 3 0x5aa4ff4e8d3503327ea85889aa57c0) (.leaf 3 0xc0bf493cffd866893fe063453c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab9 : GoodC 64061713 := ⟨(.node 80870807 (.node 74613293 (.node 69925803 (.node 67268671 (.node 64449733 (.node 64179839 (.node 64115453 (.leaf 2 0x4912e408380) (.leaf 3 0x1d525c4348e006800)) (.node 64213663 (.leaf 3 0x2e38688b887080) (.leaf 3 0x215d5c0af07a1fe94934440))) (.node 66848101 (.node 66572383 (.leaf 2 0x220a89d25747140) (.leaf 3 0xaf82f8e354bfe64305bc0)) (.node 67039711 (.leaf 3 0xb649f9f54125b266afaa5468468cc0) (.leaf 3 0x20cd19efccb082458b907344c0)))) (.node 67622101 (.node 67362223 (.node 67338211 (.leaf 2 0x16c99f7df1d2500) (.leaf 3 0x16c95fe1861ff81836600)) (.node 67400743 (.leaf 3 0x973b1cc30245bc0) (.leaf 3 0x3b3f12f535653dd007200))) (.node 69159967 (.node 67633023 (.leaf 3 0x2348da688dc9d1d968320c0f40) (.leaf 3 0x116342026116454266cc0)) (.node 69687133 (.leaf 3 0x2ac2c9ea23044c40cb88a00) (.leaf 3 0x5f3164278634440))))) (.node 73269247 (.node 72631681 (.node 71687541 (.node 70959043 (.leaf 2 0x4086bca34480) (.leaf 3 0x34427cd20113f00a080)) (.node 72546049 (.leaf 3 0x1e4f856972813a38ae99252440) (.leaf 3 0x14d5cca38e934a3069c0))) (.node 73203583 (.node 72683533 (.leaf 3 0x9daf0f0342b472de9d61f2640) (.leaf 3 0x13f50091671470c0)) (.node 73224517 (.leaf 3 0xd5ee6249492392263c0) (.leaf 3 0x114ea205ba5bd705040)))) (.node 74277727 (.node 73472709 (.node 73367323 (.leaf 2 0x204e7232500) (.leaf 3 0x928c10c85932bfa806800)) (.node 74146921 (.leaf 3 0x568eb35f119b32814b272440) (.leaf 3 0xd5134b84649418c0))) (.node 74473571 (.node 74382389 (.leaf 3 0x3d985090f4e6c07940) (.leaf 3 0x53de35393b239480c0)) (.node 74535143 (.leaf 3 0x126ad105df5080c0) (.leaf 3 0x16ad3e51a36057306a1f76680)))))) (.node 77743587 (.node 77080027 (.node 75483647 (.node 75196463 (.node 74614807 (.leaf 2 0x6696d1276700) (.leaf 3 0x66950e8e4682e49a40)) (.node 75251327 (.leaf 3 0x3eee1e0605cdc9fa7e478c0) (.leaf 3 0x689128412240120beaec0))) (.node 76536631 (.node 75497327 (.leaf 3 0x4dd3be4443901c06900) (.leaf 3 0xd16f770ca0cf8c223480)) (.node 76974319 (.leaf 3 0x24f84c982c19a395f1f71c36780) (.leaf 3 0x498e3f08395b0734640)))) (.node 77480539 (.node 77141269 (.node 77109339 (.leaf 2 0x2be487000) (.leaf 3 0x11a4bd468a5ba3f164e80)) (.node 77260921 (.leaf 3 0x4a634766d88900) (.leaf 3 0xc938b4b7d87b408d00))) (.node 77507377 (.node 77489701 (.leaf 3 0x20a01a18006344c0) (.leaf 3 0x15e85c9b8c91d2640)) (.node 77585041 (.leaf 3 0x43b3882e36d531e7480c0) (.leaf 3 0x7a19488af9061b24fc0))))) (.node 78181121 (.node 77917183 (.node 77868979 (.node 77863323 (.leaf 2 0x22ca10f5500) (.leaf 3 0x5ab9c082d1c5b80)) (.node 77879953 (.leaf 3 0x10a0b279518649429c6100) (.leaf 3 0xa6adc7f8710094734500))) (.node 78145103 (.node 78020533 (.leaf 3 0xa2c31c0dd6d47940) (.leaf 3 0xd7a1407ad9a1220445bc0)) (.node 78166713 (.leaf 3 0x51b0cb5537207100) (.leaf 3 0x42c9dbd030926c6880)))) (.node 80692363 (.node 79966213 (.node 78198427 (.leaf 2 0x10cc25a1b1a4fc0) (.leaf 3 0x12220a0c882311058a940)) (.node 80580481 (.leaf 3 0x6909c22307580a040) (.leaf 3 0x2c9abf43223649fd200eb5500))) (.node 80791169 (.node 80699161 (.leaf 3 0x738908124e67c4880) (.leaf 3 0x1a2b901901d9e07b4580)) (.node 80822263 (.leaf 3 0xe721834210ff5700) (.leaf 3 0xd438c072f47b4640))))))) (.node 93758277 (.node 85098763 (.node 81724809 (.node 81099521 (.node 80984417 (.node 80889983 (.leaf 2 0x6238c08ead40) (.leaf 3 0x469648a6ea07140)) (.node 81002393 (.leaf 3 0x124850c70a7bb05f4400) (.leaf 3 0x1aa6624387ce11e9e6c00))) (.node 81472033 (.node 81314047 (.leaf 2 0xb2c7c882e6d40) (.leaf 3 0x16aa9ae0e06f8363c164d00)) (.node 81482647 (.leaf 3 0x10234770e24ba68cd325bc0) (.leaf 3 0x96df20a08a48140)))) (.node 82776989 (.node 82320991 (.node 81844937 (.leaf 2 0x2f30080408d1d00) (.leaf 3 0x40b21085e8dd7787080)) (.node 82356749 (.leaf 3 0xe90d153407880) (.leaf 3 0x4acc53fc9daa93f86e4480))) (.node 83977177 (.node 83801023 (.leaf 3 0x16a0cc4b520d156996ca080) (.leaf 3 0x12ea070ad7420a6700)) (.node 84685939 (.leaf 3 0x1f690782cd996f413b4a080) (.leaf 3 0x19b8d6891c01a124d40))))) (.node 89822767 (.node 86739973 (.node 85753249 (.node 85263421 (.leaf 2 0x11550db5680) (.leaf 3 0xdca2c4fce307080)) (.node 86113647 (.leaf 3 0x20c9195fc7344457f9687380) (.leaf 3 0x654c8b091b553c0935500))) (.node 87003667 (.node 86910277 (.leaf 3 0xd15e390849be948fa56c0) (.leaf 3 0x241fc781a4c212740)) (.node 89158271 (.leaf 3 0x1701b120e58ef2b25c0) (.leaf 3 0x2d927fc2bac9c91b049880)))) (.node 93528769 (.node 93158531 (.node 90144643 (.leaf 2 0xea9d5a640164c40) (.leaf 3 0x13fb0434794243c5bc0)) (.node 93402593 (.leaf 3 0x58c8a496cc46880) (.leaf 3 0x221d41142ef8ee5540))) (.node 93640081 (.node 93586651 (.leaf 3 0x64477623ed535306000) (.leaf 3 0x1023475998b1d0987b408d40)) (.node 93706237 (.leaf 3 0x24d70787c2daba8f30f35480) (.leaf 3 0x2a5b0e12b21a266c0)))))) (.node 99158557 (.node 95492623 (.node 94898591 (.node 94310303 (.node 94069601 (.leaf 2 0xd2f009000) (.leaf 3 0x537311007759275480)) (.node 94405183 (.leaf 3 0x1b42bb91d0849346748040) (.leaf 3 0x32a9f163a4a63407b4480))) (.node 95062237 (.node 94922143 (.leaf 3 0x45e43695b10d8f75700) (.leaf 3 0x91cf203c1048300)) (.node 95433341 (.leaf 3 0x1d5a86a356cd1ce3498c0) (.leaf 3 0x122a83815b4386000)))) (.node 95895551 (.node 95694787 (.node 95577667 (.leaf 2 0x49227808240) (.leaf 3 0x9c7b201bbc7e41fd06cec0)) (.node 95873801 (.leaf 3 0x2fab37ef9a3865e21f2600) (.leaf 3 0x5aabd01611806300))) (.node 96005947 (.node 95932443 (.leaf 3 0x140c0693cafe10079aa44886a80) (.leaf 3 0x6aaa110fd83b3400)) (.node 97981171 (.leaf 3 0x5cdad17bc991a0a89080) (.leaf 3 0x6cdfb88e0568e45b851535540))))) (.node 100165103 (.node 99551743 (.node 99356671 (.node 99329311 (.leaf 2 0x796848980) (.leaf 3 0x423b0e100e87a00)) (.node 99379927 (.leaf 3 0x12b60941f24d5e0d855c0) (.leaf 3 0x29ea6af80be3977ed88900))) (.node 99876099 (.node 99776671 (.leaf 3 0x47c8022d18f41082c0) (.leaf 3 0xcef0c813ff871aa53c0)) (.node 100005769 (.leaf 3 0x931cd9c8a0fc50c0) (.leaf 3 0xaf67d13e380d9b2ffacf48b408c40)))) (.node 100650623 (.node 100335583 (.node 100268101 (.leaf 2 0x1914808880) (.leaf 3 0xc605082186ccb79ee8eb56c0)) (.node 100628483 (.leaf 3 0x1ad9bc672354e14105b273c0) (.leaf 3 0xb54af80231d5cffd1c0b7664fc0))) (.node 100921341 (.node 100756193 (.leaf 3 0x17d5f150a8991ec505f2bee66393e8f40) (.leaf 3 0x5b37e9808c1b3763e81005080b9be80)) (.node 101019973 (.leaf 3 0x6f1a20943688280) (.leaf 3 0x11a44184072088c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab10 : GoodC 101130109 := ⟨(.node 125101183 (.node 110690717 (.node 108161023 (.node 103434277 (.node 102858751 (.node 101431293 (.node 101412771 (.leaf 2 0xb565bd04934440) (.leaf 3 0x128a1af661db870c0)) (.node 102729727 (.leaf 3 0x78625079c38ab2a6ec0) (.leaf 3 0x6cd1924429529e9f8888c0))) (.node 103044013 (.node 102916609 (.leaf 2 0xd98ac34834500) (.leaf 3 0xc6744528bc68c0)) (.node 103075219 (.leaf 3 0x16ab7c389987aa8fb5540) (.leaf 3 0x3448f2fc4e498f1078c0)))) (.node 104197711 (.node 103723903 (.node 103583603 (.leaf 2 0x3cc81d2440) (.leaf 3 0x3507982c08989f87080)) (.node 103939303 (.leaf 3 0x2d971718f8558f8cc9240) (.leaf 3 0x1b58492b552185000))) (.node 104596999 (.node 104228863 (.leaf 3 0x22360da8d1d64c5a00) (.leaf 3 0x62ca386db4a485c293c0)) (.node 107990041 (.leaf 3 0x3d7dc225ba53e3ed84b0468c40) (.leaf 3 0xd9d98754ac8e85540))))) (.node 109373853 (.node 108844543 (.node 108380149 (.node 108186601 (.leaf 2 0xbfe0b5b26fc0) (.leaf 3 0x17d58d1a6c123b66c0)) (.node 108622579 (.leaf 3 0x64714486a15c8a00) (.leaf 3 0x33cd89241b9a80ccc8daa4fc0))) (.node 109051903 (.node 108908207 (.leaf 3 0x5de5440b004a4500) (.leaf 3 0x57f9042d5dfab08240)) (.node 109320361 (.leaf 3 0x3ab460d08b40d9b15092db263c0) (.leaf 3 0x1d139c40680e20b65c0)))) (.node 109765211 (.node 109477471 (.node 109384459 (.leaf 2 0x29f2c86f4600) (.leaf 3 0x25741162019e908380)) (.node 109538243 (.leaf 3 0x5aa676172460c2e164d00) (.leaf 3 0x5dc03c6ebfe4b3680))) (.node 110294669 (.node 109824991 (.leaf 3 0x1a2438110092947800) (.leaf 3 0x8bf66933b30ba238164c80)) (.node 110584063 (.leaf 3 0x68900fb89871f87080) (.leaf 3 0x1d529ea4469ab06a910b5700)))))) (.node 116882407 (.node 115688371 (.node 114818853 (.node 110913493 (.node 110779843 (.leaf 2 0xae20880c0) (.leaf 3 0xb4de3819ab48a40)) (.node 111016033 (.leaf 3 0x107c68e4147080) (.leaf 3 0x17a381920f06737cacb300))) (.node 115222273 (.node 115102111 (.leaf 3 0x5ab73f9448166ccb7d82223465fc0) (.leaf 3 0x13f0f3670dc891856c0)) (.node 115462177 (.leaf 3 0x213823c751fc8daa63c0) (.leaf 3 0x14bce923c9c5a40)))) (.node 116369537 (.node 115956223 (.node 115695023 (.leaf 2 0x33c1b24c0) (.leaf 3 0x4fd2d03d01f008f45c0)) (.node 116115173 (.leaf 3 0x7865207bbb88240) (.leaf 3 0x341c0e9160d6912057564fc0))) (.node 116598929 (.node 116391603 (.leaf 3 0x744c420d13fa686180) (.leaf 3 0x8987c9669943900)) (.node 116823041 (.leaf 3 0x19a60f6c89aa489b48f4680) (.leaf 3 0xd2dc20d122746080))))) (.node 120953017 (.node 120105511 (.node 119198941 (.node 118781137 (.leaf 2 0x13672110e951b24fc0) (.leaf 3 0x354494b84d308708b80)) (.node 119922289 (.leaf 3 0x1aa4ba9a1401e11b2400) (.leaf 3 0x784489b507080))) (.node 120861731 (.node 120860797 (.leaf 3 0x12d96a53d5a3a57b080c0) (.leaf 3 0x18cd1db512124cc6852c0)) (.node 120867847 (.leaf 3 0x1a2e36281c62b3500) (.leaf 3 0x202f63c11406940)))) (.node 124725247 (.node 121822121 (.node 121108121 (.leaf 2 0x11edc78584d40) (.leaf 3 0x8fa62281d94c8040)) (.node 122608127 (.leaf 3 0x3aa79a72260bd1a191e89840) (.leaf 3 0x2d54224c45340000a880))) (.node 124855981 (.node 124727263 (.leaf 3 0xae611a3fb81da42bacf8b924fc0) (.leaf 3 0x356b710712d26115b25fc0)) (.node 125085259 (.leaf 3 0x198fd124d0c8e680cc0) (.leaf 3 0x53873f768e35440))))))) (.node 145102897 (.node 133152769 (.node 126569159 (.node 125828933 (.node 125599867 (.node 125253831 (.leaf 2 0x14fbf88a80) (.leaf 3 0xf5939ae8080822684f3700)) (.node 125671277 (.leaf 3 0x1ecc1e7078cbf8212480) (.leaf 3 0xcd498e4807ae8d65600))) (.node 125917343 (.node 125848543 (.leaf 2 0xbc9870c0) (.leaf 3 0x593253e3406c4880)) (.node 126067681 (.leaf 3 0x1c1e1110ef7078c0) (.leaf 3 0x8124e28bf1e11a33b6181335440)))) (.node 128115577 (.node 127648057 (.node 126713947 (.leaf 2 0x10c288880) (.leaf 3 0x2dd29ecfe994688b8c81235500)) (.node 127910473 (.leaf 3 0x106b566bdaf63d4e1d04853c0) (.leaf 3 0x345d8c8c900f6acc7f2d0eb56c0))) (.node 128394751 (.node 128254207 (.leaf 3 0xac4b8e40228f8e385fc0) (.leaf 3 0x4d9a302483abaf9c088c0)) (.node 128734783 (.leaf 3 0x1d5de1e1c2e621d2480) (.leaf 3 0x18a4641a2beb088ac0))))) (.node 135225219 (.node 134724797 (.node 133696159 (.node 133486271 (.leaf 2 0x29931fe823a0d0a6ae63c0) (.leaf 3 0xce4d223a202668b4849200)) (.node 134668201 (.leaf 3 0xa784166a91296a0dc0) (.leaf 3 0x5c3c58d97803080c0))) (.node 134825983 (.node 134742007 (.leaf 3 0x3d9dfa01c266a045300) (.leaf 3 0x14646c8a56a0d8b7da4e7bc0)) (.node 135134201 (.leaf 3 0x27f5d60486a5408a40) (.leaf 3 0xb570a9d20246a48280)))) (.node 139753181 (.node 138151249 (.node 135249663 (.leaf 2 0x4850593f0a263c368c40) (.leaf 3 0x27477efe39d53004080)) (.node 139514059 (.leaf 3 0xd571731c50c2c6550c6af80) (.leaf 3 0x8dba1f24725120366c0))) (.node 143042483 (.node 139851583 (.leaf 3 0x13e8cdc323c242208840) (.leaf 3 0x129404921989ca900)) (.node 143756293 (.leaf 3 0x944938995ec98483e3c266cc0) (.leaf 3 0x50b0fd2a0c35481c0)))))) (.node 150994647 (.node 148897663 (.node 146538493 (.node 145393651 (.node 145263361 (.leaf 2 0xd585c40c0) (.leaf 3 0x3ce4c7c2c993fa8b08200)) (.node 146407423 (.leaf 3 0x932404694689ce52c9880) (.leaf 3 0xa97f08a8f34b587b40))) (.node 147829207 (.node 146838113 (.leaf 3 0xa6116aa6ade8dcc92c0) (.leaf 3 0x9562e384a002af490c0)) (.node 148760607 (.leaf 3 0x295395720a24c08712a57c0) (.leaf 3 0x1385c81ab267bc8880)))) (.node 150177761 (.node 149069469 (.node 149034163 (.leaf 2 0x141fc09180) (.leaf 3 0x34487b83da259306840)) (.node 149082943 (.leaf 3 0x841124554574480) (.leaf 3 0x234c2dc3c6cb70d87980))) (.node 150435903 (.node 150386783 (.leaf 3 0x16cc923c795c847280) (.leaf 3 0xd22387c61c365a0287280)) (.node 150964027 (.leaf 3 0x238181120f007800) (.leaf 3 0x26eac3cd5b1886140))))) (.node 155008151 (.node 154144607 (.node 153819793 (.node 153064063 (.leaf 2 0x8f53ac5735c0) (.leaf 3 0x5fb6c264a96f1d31c0a0a0ad1e5bc0)) (.node 153970591 (.leaf 3 0x10b62c96ea088c0) (.leaf 3 0x2ddf422d86035a25bc0))) (.node 154568779 (.node 154218677 (.leaf 3 0x30eb0e18cb87840) (.leaf 3 0x5aafa2f648874e90f5540)) (.node 154989211 (.leaf 3 0xd54eb18f1b92709800) (.leaf 3 0x6ba21ae0891d24c0)))) (.node 155717761 (.node 155391461 (.node 155106583 (.leaf 2 0x1300908800) (.leaf 3 0x3053c3ed59f1d08240)) (.node 155485511 (.leaf 3 0x927962100575663c8e43f3480) (.leaf 3 0x211834cd603b3400))) (.node 155830233 (.node 155738587 (.leaf 3 0xcd458c1c0b270df069da4e40) (.leaf 3 0x248d1e8410ce94f8ee86adc0)) (.node 155843551 (.leaf 3 0x2d99308b19e68e166c40) (.leaf 3 0x1ece6758eb5513fc49280)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab11 : GoodC 156043861 := ⟨(.node 200297483 (.node 178533583 (.node 167043361 (.node 162417041 (.node 161357437 (.node 156352487 (.node 156308853 (.leaf 2 0x298b009140) (.leaf 3 0x2f5c8781e487280)) (.node 161104957 (.leaf 3 0x954442c529dc82c0) (.leaf 3 0xb4b29244ac45d1b2440))) (.node 161787809 (.node 161583001 (.leaf 2 0x1cd207800) (.leaf 3 0x2177248d53d79c8080)) (.node 162166771 (.leaf 3 0xc193a4f3466c5100) (.leaf 3 0x6a0c76c389345209b6740)))) (.node 163052161 (.node 162689641 (.node 162501859 (.leaf 2 0x66c40c0) (.leaf 3 0x249506e413da348840)) (.node 162945523 (.leaf 3 0x37e3d5049d53fa01d2500) (.leaf 3 0xcde06a84427001eb66c0))) (.node 163698893 (.node 163479549 (.leaf 3 0x2b47c36281617a398f120b35440) (.leaf 3 0xe720490b7829253c0)) (.node 164696061 (.leaf 3 0x462b7141358449800) (.leaf 3 0x116fd941e32c7880))))) (.node 172348997 (.node 169360327 (.node 167602003 (.node 167044981 (.leaf 2 0x10aac6c5800) (.leaf 3 0x16ace3c289c97d8088040)) (.node 167793181 (.leaf 3 0x2a05e918535700448c0) (.leaf 3 0x1244455092e0d6c06653c0))) (.node 171812821 (.node 169387843 (.leaf 3 0xe87183655a3c7240) (.leaf 3 0xf5f2c410648240)) (.node 171891703 (.leaf 3 0xbb106b47645620d21615f00) (.leaf 3 0x844522acce025b6780)))) (.node 173907887 (.node 173666177 (.node 173482817 (.leaf 2 0x4920e2880c0) (.leaf 3 0x16ac6420ee8cb064403600)) (.node 173763787 (.leaf 3 0x9ffe20446008840) (.leaf 3 0x2e8e52047e86100))) (.node 178174141 (.node 178171687 (.leaf 3 0x3548e1da2b08ec8a80) (.leaf 3 0x4e1ad5420d2400)) (.node 178284943 (.leaf 3 0x16b80e1ab8922124c40) (.leaf 3 0x8d10414202c88080)))))) (.node 191055577 (.node 187170001 (.node 186468091 (.node 179690611 (.node 179490181 (.leaf 2 0x8e59926a6600) (.leaf 3 0x8987900173c9235480)) (.node 180353653 (.leaf 3 0xd92364a9062508d00) (.leaf 3 0x1c39642164d9c88b45c6fc0))) (.node 187060493 (.node 187053019 (.leaf 3 0x4b7fe4d0cce71092b54c0) (.leaf 3 0xb6a3015a396f8b0568d00)) (.node 187090833 (.leaf 3 0xb1e30d57aac8f45600) (.leaf 3 0x1c3271f24a650764440)))) (.node 188868541 (.node 187412231 (.node 187387867 (.leaf 2 0x65750b4c92c0) (.leaf 3 0x11f8b41ab1b2480)) (.node 188438221 (.leaf 3 0x5c6ba13164c509880) (.leaf 3 0x63620881e7a89080))) (.node 189650357 (.node 189238789 (.leaf 3 0x1ce5922c4488f35480) (.leaf 3 0xde4787abb2024c0)) (.node 190751503 (.leaf 3 0xfdcd5e4da24d743b3480) (.leaf 3 0x3abfe44edea3857c0))))) (.node 192576127 (.node 191481343 (.node 191279009 (.node 191154967 (.leaf 2 0x4cf4c88c0) (.leaf 3 0x1e16b1121c00e354c0)) (.node 191389313 (.leaf 3 0x456b88a53807000) (.leaf 3 0x5e14b988e5640))) (.node 191852033 (.node 191778429 (.leaf 3 0x3347f90890289870c0) (.leaf 3 0x3e88040d5d8411c0b6adc0)) (.node 191889021 (.leaf 3 0xd54816d5d1fbc8240) (.leaf 3 0x1a29b89e487c9a64a164e40)))) (.node 198989569 (.node 198316627 (.node 198231343 (.leaf 2 0x33403e292836580) (.leaf 3 0x3f721ec7550834600)) (.node 198680311 (.leaf 3 0x6c0aea270d080ad1cc7a7da89880) (.leaf 3 0x1a28cee3a4afe107b4600))) (.node 199717149 (.node 199233409 (.leaf 3 0x928f3108afefc7676adc0) (.leaf 3 0x8eadcb84c9131ccc9380)) (.node 200002717 (.leaf 3 0x3fcfc792b3d90c1440) (.leaf 3 0x744a7bc047a7a64890c0))))))) (.node 218640853 (.node 206637509 (.node 202041977 (.node 200801921 (.node 200555743 (.node 200519821 (.leaf 2 0x86a47940) (.leaf 3 0xb74afbf40781a15dfd230156cf40)) (.node 200776643 (.leaf 3 0x2beb35c8a63783da24fc0) (.leaf 3 0xa86ae19c43da343e1776700))) (.node 201586687 (.node 201325001 (.leaf 2 0x1037653f01844c56ccf80) (.leaf 3 0x57c422d0d9bca0d9a4fc0)) (.node 201973963 (.leaf 3 0x2d5440c0864428f309280) (.leaf 3 0x474b9003d487800)))) (.node 205459327 (.node 202846207 (.node 202071647 (.leaf 2 0x92eb0c6900) (.leaf 3 0x4541017c0f2266640)) (.node 205430689 (.leaf 3 0x11c08e7b300006980) (.leaf 3 0x49a987355f8f07040))) (.node 205709311 (.node 205668223 (.leaf 3 0x3a6c51807291354c0) (.leaf 3 0x14c16391e6a38554cf80)) (.node 206384533 (.leaf 3 0x52c948aaa80d058568e57c0) (.leaf 3 0x2760c1ab907840))))) (.node 215979979 (.node 207880153 (.node 206900821 (.node 206863477 (.leaf 2 0x6e3c8974640) (.leaf 3 0xead475ab28b01f2400)) (.node 207416221 (.leaf 3 0x9c3f88a440fde89000) (.leaf 3 0x16cb9985898d957fe8f680c80))) (.node 208829629 (.node 208461823 (.leaf 3 0x7a35880a7f56289b40) (.leaf 3 0x45810055c67291db253c0)) (.node 209276909 (.leaf 3 0x744a6823d1018c35500) (.leaf 3 0x5e3e6925448bf8bf4580)))) (.node 217385941 (.node 216770401 (.node 216398221 (.leaf 2 0x638439335640) (.leaf 3 0x54ec0901be789280)) (.node 217253887 (.leaf 3 0x18f4849822702124c0) (.leaf 3 0xc8804a0e1b2fbe148980))) (.node 217677643 (.node 217482233 (.leaf 3 0xe8957a3048e8684440) (.leaf 3 0x2d57bcf8f85e8e1181090c0)) (.node 217971073 (.leaf 3 0xf78091b558d1c7140) (.leaf 3 0xfd8fe4da3a04d249a253c0)))))) (.node 231892579 (.node 221622211 (.node 219594751 (.node 218980879 (.node 218889049 (.leaf 2 0x53ed88a4480) (.leaf 3 0xd9b156ac80b2222440)) (.node 219399343 (.leaf 3 0x1637c8087be212500) (.leaf 3 0x8894fb84051d108a40))) (.node 220588111 (.node 219640621 (.leaf 3 0x66936387d44bcfc70d9308d1e5bc0) (.leaf 3 0x683ac4a500c1c9ddd707180)) (.node 221021239 (.leaf 3 0xd51f1e9249f469b42c8a80) (.leaf 3 0x4a8a1e1a0e88344c0)))) (.node 229637851 (.node 229566853 (.node 221856451 (.leaf 2 0x53f8c8880) (.leaf 3 0x219698a1a832ffe5868c0)) (.node 229636607 (.leaf 3 0x21305c9848448080) (.leaf 3 0xd27e48835c0a08eadc0))) (.node 231207863 (.node 230633987 (.leaf 3 0x3549df0c4c520fd2726c0) (.leaf 3 0x1241e1ac9429ab31e0b3c8880)) (.node 231376741 (.leaf 3 0x124ab469125404782e6d00) (.leaf 3 0x5805a49d5442140))))) (.node 236954803 (.node 233070437 (.node 232259141 (.node 232175263 (.leaf 2 0x334767189180) (.leaf 3 0x1159c68dd5120a6600)) (.node 232724867 (.leaf 3 0x74467f470eb6d493aa4fc0) (.leaf 3 0x3ab2be2a0dd197fc77c8200))) (.node 233615797 (.node 233429759 (.leaf 3 0x12859498ecb4774440) (.leaf 3 0x272c1c07e13788980)) (.node 233779471 (.leaf 3 0xe060d3e9247840) (.leaf 3 0x6767ea2c108c60c0)))) (.node 239806591 (.node 237933103 (.node 237500503 (.leaf 2 0x3441b747040) (.leaf 3 0x10693a6e2453ff2fc90c0)) (.node 238361461 (.leaf 3 0x3814706188840) (.leaf 3 0x419a3b34acc5410504884600))) (.node 241722721 (.node 240220777 (.leaf 3 0x26a6b931f5047980) (.leaf 3 0xd51082494b1724c0)) (.node 241863491 (.leaf 3 0xfcd23804b0c8980) (.leaf 3 0x1241f20203fb848040)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab12 : GoodC 243643931 := ⟨(.node 308253857 (.node 270482383 (.node 254323087 (.node 251159773 (.node 249711961 (.node 248623489 (.node 245174427 (.leaf 2 0x466502e3c0fc0) (.leaf 3 0x86f5653c4050d6a2212440)) (.node 248735743 (.leaf 3 0x13357840e2bf1b168668f00) (.leaf 3 0xd33b3781f3671408729b66c0))) (.node 250061947 (.node 249727171 (.leaf 2 0x4926531d2580) (.leaf 3 0x2d56028e9335e787800)) (.node 250428767 (.leaf 3 0xa552b4c20060593da6c2232540) (.leaf 3 0x3d57aca347ee088a40)))) (.node 251689799 (.node 251338427 (.node 251189707 (.leaf 2 0x39bd878c0) (.leaf 3 0xe88e8f722124dcc98701a4d80)) (.node 251461213 (.leaf 3 0x4101889b5587040) (.leaf 3 0x3a2506d48c94cf8634500))) (.node 252703447 (.node 252119971 (.leaf 3 0xe1896883ad712f5600) (.leaf 3 0x1b37e011e2d9e8f0568d80)) (.node 253152187 (.leaf 3 0xe511c0a63293354c0) (.leaf 3 0x9ad994f26032524b0807080))))) (.node 257710993 (.node 255852511 (.node 255658267 (.node 255295627 (.leaf 2 0x2d5bcbfa8a100) (.leaf 3 0x25c9597ff4d1d6a9bff7a1d2640)) (.node 255813121 (.leaf 3 0x9253f9e2e0cd6f464057c0) (.leaf 3 0x8302c9f7835abc4889035640))) (.node 256852903 (.node 256789501 (.leaf 3 0x1c469014c0ea52370677c0) (.leaf 3 0x793db18c82ecf0d0810d5d40)) (.node 257468537 (.leaf 3 0x48ef027248b24734500) (.leaf 3 0x1e378e95c8f5b8449180)))) (.node 269377417 (.node 267346049 (.node 266305411 (.leaf 2 0x8432890c0) (.leaf 3 0x5b3258e526ea9a2d3c51275a4e63c0)) (.node 267414247 (.leaf 3 0xe80b27852a1c414d08180) (.leaf 3 0xa8124f258a514083673d5488880))) (.node 269496823 (.node 269483261 (.leaf 3 0x17f9e1e93f7483da4ec0) (.leaf 3 0xa55a3c0739e05380)) (.node 270399473 (.leaf 3 0x46c9bff850b12548a40) (.leaf 3 0x8523c844fb327e1a610c5580)))))) (.node 293023231 (.node 289871299 (.node 278599063 (.node 276267109 (.node 270491393 (.leaf 2 0x1aacf046a00) (.leaf 3 0xcad01da41a257e86840)) (.node 276632011 (.leaf 3 0x69b14d81c88344c0) (.leaf 3 0x4d99cc23c55a24428c0))) (.node 282288481 (.node 279177457 (.leaf 2 0x1a27662488c0) (.leaf 3 0x310a692c365d06f44c164c80)) (.node 286334403 (.leaf 3 0x48582584accb0a840) (.leaf 3 0x2076af2be80279a70ebc884e8cc0)))) (.node 290734369 (.node 290527231 (.node 290236927 (.leaf 2 0x5ac2be0c388100) (.leaf 3 0x2d5ab0146ac21407a40)) (.node 290629939 (.leaf 3 0xa7a839ab499c48a40) (.leaf 3 0x4794e418afc6b4500))) (.node 291682231 (.node 290787289 (.leaf 3 0x6c68611f7f212440) (.leaf 3 0xa0608fb55aaf83292400)) (.node 292851319 (.leaf 3 0x141d090205c262b366c0) (.leaf 3 0x18700426cc92d07a00))))) (.node 300372161 (.node 296908753 (.node 293510467 (.node 293367931 (.leaf 2 0x2bf6872c0) (.leaf 3 0xb03e3c559a08880)) (.node 295827247 (.leaf 3 0x2d5694f58553c18164f00) (.leaf 3 0x2504a2056192500))) (.node 298081001 (.node 297678847 (.leaf 3 0x6063a4cc0a1488c0) (.leaf 3 0xfe9083fa20bc5d26365c0)) (.node 298139781 (.leaf 3 0x10b27145c900f045840) (.leaf 3 0x3548740d2011a09880)))) (.node 301951869 (.node 301006749 (.node 300773611 (.leaf 2 0x929068c0) (.leaf 3 0x654da3070eef3efc4053c0)) (.node 301158497 (.leaf 3 0x2460691cd1eed4874580) (.leaf 3 0x32fe081d9867f4ca100))) (.node 307848133 (.node 301989503 (.leaf 3 0x1df85a9aa3c16648280) (.leaf 3 0x2b6983c67ff0300b0c0)) (.node 308099893 (.leaf 3 0x8685653c96b2199ab7d2c88280) (.leaf 3 0x1617820231b4834440))))))) (.node 326106203 (.node 312567691 (.node 310370561 (.node 309952219 (.node 308571583 (.node 308436533 (.leaf 2 0xc4708880) (.leaf 3 0xe39e351a8b1075540)) (.node 309156571 (.leaf 3 0x7dc078411bc28b6680) (.leaf 3 0xf5d8c9a0833408cc0))) (.node 310009327 (.node 309978421 (.leaf 2 0x8fd07840) (.leaf 3 0xddee1d6ac2968e355c0)) (.node 310148449 (.leaf 3 0x2d546bba44d59e0152780) (.leaf 3 0x358c6c9047907080)))) (.node 311606509 (.node 311435521 (.node 310927783 (.leaf 2 0x4fee18d754c0) (.leaf 3 0x9e3220237d1c2b4ae00)) (.node 311476027 (.leaf 3 0xe8bcadc7a9be07180) (.leaf 3 0xd147c7c446cd21b87980))) (.node 312025603 (.node 311632351 (.leaf 3 0x489c0f055143000) (.leaf 3 0xfbe81e298c0252500)) (.node 312449023 (.leaf 3 0x2098424cd53e4f881c0) (.leaf 3 0x80a090cd497f1cb6700))))) (.node 323348731 (.node 319074121 (.node 312726367 (.node 312635699 (.leaf 2 0x2a679b9f1a87840) (.leaf 3 0xe59e103c4584067c0)) (.node 312744127 (.leaf 3 0x12a1ad54ffb1d24c0) (.leaf 3 0x3ab06ce90497c479c0))) (.node 322909057 (.node 322209427 (.leaf 3 0x9b329e3bc58d418a90749880) (.leaf 3 0x19a39b48081aa571ac8880)) (.node 323248087 (.leaf 3 0x5aad30e168308000) (.leaf 3 0x18a470d971761d36740)))) (.node 324398083 (.node 323614299 (.node 323541131 (.leaf 2 0xc0a4e24124c40) (.leaf 3 0x2749c796d263f34c0)) (.node 323944447 (.leaf 3 0x1a26ffd1e12a0a93d5c8f00) (.leaf 3 0x68b3e549263c0892354c0))) (.node 325521313 (.node 325403857 (.leaf 3 0xa3c6224d109a8e130568cc0) (.leaf 3 0x26c9c79365c7040)) (.node 326031043 (.leaf 3 0x1488e416cdb58c09a80) (.leaf 3 0x1261c4e3d159190c8080)))))) (.node 355208621 (.node 338666623 (.node 328121559 (.node 326959103 (.node 326917529 (.leaf 2 0x1448e207309240) (.leaf 3 0x33e8e3fd18e24cc8746c0)) (.node 327558439 (.leaf 3 0x636b8802cf101276a8ae80) (.leaf 3 0xc26242870330f680dc0))) (.node 335138203 (.node 330701923 (.leaf 3 0x1a2211a54a82c9b98587f4500) (.leaf 3 0x536882c06d0e4a000)) (.node 335453593 (.leaf 3 0x36e9841a3a4906a40) (.leaf 3 0x5aa79dec88ef007200)))) (.node 344697233 (.node 340941109 (.node 338868853 (.leaf 2 0x1b3f08080) (.leaf 3 0x68defb2408d5ae4a9c0)) (.node 343801813 (.leaf 3 0x6eaca145b33fe2c8ab4480) (.leaf 3 0x1913728828d5e3fb34a200))) (.node 347347069 (.node 346959713 (.leaf 3 0x7b5014a9eef4c90c0) (.leaf 3 0x17649fe46c78dd8b9175600)) (.node 347357181 (.leaf 3 0x126e1c64114b6600) (.leaf 3 0x8083626295ca1315440))))) (.node 374175743 (.node 372657007 (.node 356564951 (.node 356343257 (.leaf 2 0xb4cc6980) (.leaf 3 0xe8912458d74749000)) (.node 359374259 (.leaf 3 0x40d05f2ab340a8573440) (.leaf 3 0x2f0786b4574480))) (.node 373878451 (.node 372936189 (.leaf 3 0x4859b395fcef0f920dbe88ac0) (.leaf 3 0x1d9d070893e8bc045f4440)) (.node 374114843 (.leaf 3 0x43347329a9002a87920580) (.leaf 3 0x125e8963cd550a988000)))) (.node 375761493 (.node 374181887 (.node 374181629 (.leaf 2 0x2b706980) (.leaf 3 0x19b0f08754843100)) (.node 374775733 (.leaf 3 0xfa31da4a444532a26765c0) (.leaf 3 0x4ca01e0825c8a080))) (.node 377186809 (.node 376631251 (.leaf 3 0x42473220b26fed1d27268c80) (.leaf 3 0x841cc4c2ddbc8840)) (.node 377841139 (.leaf 3 0x1249e203c25c8c884640) (.leaf 3 0x233b54a0d9986c3437740)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab13 : GoodC 378578999 := ⟨(.node 459219567 (.node 405722111 (.node 397425661 (.node 383533433 (.node 382298671 (.node 380271361 (.node 379501567 (.leaf 2 0x3584dca140) (.leaf 3 0x2de8044f553426366c0)) (.node 381526027 (.leaf 3 0x51361c2a665840c7080) (.leaf 3 0x35abb9998f925ec71e2580))) (.node 382889893 (.node 382331617 (.leaf 2 0x253b87200) (.leaf 3 0x5f066930d2132400)) (.node 382967807 (.leaf 3 0x16cbd236406cc3c287b80) (.leaf 3 0x1b88a2637868ff5350dec0)))) (.node 383778743 (.node 383644817 (.node 383580671 (.leaf 2 0x2daba710881c0) (.leaf 3 0x2f000206662002f3640)) (.node 383777657 (.leaf 3 0x333282016138ea3c8000) (.leaf 3 0x805d1b7e273700))) (.node 397151329 (.node 391922941 (.leaf 3 0xb54f80f3953720109a00) (.leaf 3 0x1a2ef980858adbb68ab4480)) (.node 397353917 (.leaf 3 0xac0c3c4fc37dc9040) (.leaf 3 0x852891ea6de2002218f55e8e00))))) (.node 401291941 (.node 399877661 (.node 398206849 (.node 397519711 (.leaf 2 0x68a88c87900) (.leaf 3 0x13c83921f05409a40)) (.node 398982407 (.leaf 3 0x5eb6b26a9d3f252640) (.leaf 3 0x1248d4bfdc4c93ea64a35c0))) (.node 400858169 (.node 400504843 (.leaf 3 0x136645203c5e8c88840) (.leaf 3 0x2289a230a13a3cd705b00)) (.node 401162407 (.leaf 3 0xc3f348a109c89746c0) (.leaf 3 0x16ac164b230b0a6ae53d9b2202500)))) (.node 403171843 (.node 402603647 (.node 401555201 (.leaf 2 0x53fffbc9140) (.leaf 3 0x154d59dfb4918a19e41200aeae00)) (.node 403024771 (.leaf 3 0x1b39a0166671ac020f6680) (.leaf 3 0x8c3c1018fc5a00))) (.node 404156829 (.node 403881943 (.leaf 3 0x8f4359349f85a44c0) (.leaf 3 0x13ea9a48afd068c0)) (.node 404378437 (.leaf 3 0x6ca8b1192017c923ca2dc0) (.leaf 3 0xa2a28054908748880)))))) (.node 432796429 (.node 414857281 (.node 411551641 (.node 411262153 (.node 405726721 (.leaf 2 0x8d27efd0c65600) (.leaf 3 0xb02f62598d9c1da5f8b880)) (.node 411410431 (.leaf 3 0x12595e6203a67c8180) (.leaf 3 0x50b3c4409df1e10249e40))) (.node 413617537 (.node 412053151 (.leaf 3 0x491aaa8f92eae7c8a4400) (.leaf 3 0x856c480d27c78048840)) (.node 413795923 (.leaf 3 0xbaef9147c3b00) (.leaf 3 0x1012d4558044b4400)))) (.node 417166423 (.node 415760371 (.node 415296001 (.leaf 2 0x13649fbf7c79c0) (.leaf 3 0x933451a08b449598c9200)) (.node 416936851 (.leaf 3 0xb5683683e4f04aec2a36580) (.leaf 3 0x1425abd197522d1a8d86345c0))) (.node 431488201 (.node 417703267 (.leaf 3 0x5681bb8f240989e0989080) (.leaf 3 0xaa29c30c06a407080)) (.node 432573067 (.leaf 3 0x16c9af02990a09ffebe09a80) (.leaf 3 0x365ce0491434482336780))))) (.node 437706589 (.node 434770549 (.node 433718683 (.node 433174271 (.leaf 2 0x58e4e8981a4f00) (.leaf 3 0x295933c8f3295a09b80)) (.node 434488717 (.leaf 3 0x62d9911792d89800) (.leaf 3 0x575b992311e07a00))) (.node 436206367 (.node 436127731 (.leaf 3 0x18ff759ca11717910440) (.leaf 3 0x68e4130cf154c235ba87c0)) (.node 437487073 (.leaf 3 0x3340c3de4e49319e45053c0) (.leaf 3 0x6cc78222ad60824440)))) (.node 442183207 (.node 439242043 (.node 437908211 (.leaf 2 0x6ae2892680d00) (.leaf 3 0xd567577242a2548080)) (.node 439781569 (.leaf 3 0x218f03c6cd10c5840) (.leaf 3 0x3443cf684d2292637ca800))) (.node 442988201 (.node 442474057 (.leaf 3 0x593ab408fdb39cde08880) (.leaf 3 0x51af0933442e2236540)) (.node 443730011 (.leaf 3 0x720c047334a040) (.leaf 3 0x2346f1e81fd19d7de44c240))))))) (.node 500294653 (.node 466758463 (.node 463768027 (.node 461551579 (.node 460151431 (.node 459274901 (.leaf 2 0x8244448c2ce57c0) (.leaf 3 0x848a8a0468e6405180)) (.node 461239817 (.leaf 3 0x1d8124d18194f0a34480) (.leaf 3 0xd984f8244d5749f6463580))) (.node 462527269 (.node 461762803 (.leaf 2 0x73018f05440) (.leaf 3 0x3aac7ee380d51614b55c0)) (.node 462775543 (.leaf 3 0x166831368ccf5009040) (.leaf 3 0x2b64602c989ac5840)))) (.node 465042943 (.node 464462021 (.node 463995577 (.leaf 2 0x15138bc0082c0) (.leaf 3 0x2d573b00f5b3138852724c0)) (.node 464978497 (.leaf 3 0x67dd5937b3d6829075780) (.leaf 3 0x7c95c87ab2b3469aa5bc0))) (.node 465566707 (.node 465510909 (.leaf 3 0x15864881faea209b40) (.leaf 3 0xea9676478dfb8047800)) (.node 466308767 (.leaf 3 0x3aa79da726ea98185940) (.leaf 3 0x588fc4caa6f48cac6d00))))) (.node 483811249 (.node 476064313 (.node 467713007 (.node 467041909 (.leaf 2 0x319058c0) (.leaf 3 0x288148405efec8840)) (.node 475248757 (.leaf 3 0x1aa3acb64a49369d88bf44c0) (.leaf 3 0x38c146a8855f09800))) (.node 480441553 (.node 479724127 (.leaf 3 0x68d7dae0981de2f4b34580) (.leaf 3 0x1aa4a2c594096ae24087100)) (.node 483446923 (.leaf 3 0xc6a66a2c01244824580) (.leaf 3 0x3407298f44ba2155e88940)))) (.node 490438653 (.node 487289417 (.node 483843461 (.leaf 2 0x1d536810f35600) (.leaf 3 0x2d5539c6f2c0a1eb8a000)) (.node 490436993 (.leaf 3 0x1cdf391b559d7bd0b02948dd40) (.leaf 3 0x47e0a68d1f8af55c0))) (.node 498908287 (.node 497549299 (.leaf 3 0xa80a11155b84cba40) (.leaf 3 0x55bd0f09ad9a2b6a0d80)) (.node 499447807 (.leaf 3 0xac035fe506c9af802453c0) (.leaf 3 0x5aac55f614032fe479035600)))))) (.node 510655051 (.node 503762233 (.node 501125393 (.node 500857277 (.node 500388001 (.leaf 2 0x49a6ac48300) (.leaf 3 0xb565f9044c20131f2440)) (.node 501013673 (.leaf 3 0x66f47a44dbc5040) (.leaf 3 0x4fea488e722f34c0))) (.node 503378081 (.node 502812803 (.leaf 3 0x11a8f498cdbc715e5600) (.leaf 3 0x3166c49a2573c08840)) (.node 503484449 (.leaf 3 0x144485a8836c58c0) (.leaf 3 0xec1c8841a409080)))) (.node 504365023 (.node 504230137 (.node 503791951 (.leaf 2 0x6686cc5800) (.leaf 3 0x2d5ab3d2252465cac91c0)) (.node 504328063 (.leaf 3 0xd1c260346394c8a40) (.leaf 3 0x98a325523602a88300))) (.node 507707383 (.node 506150047 (.leaf 3 0x3723c9207d614504fc0) (.leaf 3 0x1a3936469425e3909800)) (.node 509396873 (.leaf 3 0x2488cebe61280cadd07840) (.leaf 3 0x698431247318a800))))) (.node 515667967 (.node 513251521 (.node 511701181 (.node 511442941 (.leaf 2 0x2164e1851b290a0a6ae57c0) (.leaf 3 0xcffe1c27e5206485fc0)) (.node 512463769 (.leaf 3 0x3499bf5d8b718a3053c0) (.leaf 3 0x260e1594a5670207080))) (.node 513703933 (.node 513514531 (.leaf 3 0x2892e23255b7409000) (.leaf 3 0x1263e1204b83100)) (.node 515573293 (.leaf 3 0x2634884fa224a838aa40) (.leaf 3 0x1eab82487ad9846460c0)))) (.node 536866807 (.node 534659459 (.node 532672417 (.leaf 2 0x18d5d8143833224c0) (.leaf 3 0x28b66128c3691e546fc0)) (.node 536309821 (.leaf 3 0x44183287e8f6444fc0) (.leaf 3 0x1eceb0b47a1a4dd5e61105600))) (.node 538973653 (.node 538832881 (.leaf 3 0x31fb2206a9e27522a1ba77c0) (.leaf 3 0x19b6404393a02108568e00)) (.node 539552641 (.leaf 3 0x1107024a14d5c810022b6700) (.leaf 3 0x31cf09433f7f2236540)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab14 : GoodC 540471851 := ⟨(.node 652181293 (.node 614972759 (.node 587020933 (.node 572888621 (.node 557415379 (.node 541048567 (.node 540734993 (.leaf 2 0x3a34139c8980) (.leaf 3 0x23488f4be741205e8e00)) (.node 552988987 (.leaf 3 0x1b091c462328e20d07200) (.leaf 3 0x49322f15ca01406c9080))) (.node 559406591 (.node 559013797 (.leaf 2 0xe9814a980) (.leaf 3 0x82e72213bb29335440)) (.node 567157651 (.leaf 3 0x3c00d899ba5f78b040) (.leaf 3 0xba0f84cd5131ece1705500)))) (.node 585554857 (.node 579707209 (.node 573462403 (.leaf 2 0x1c954423440) (.leaf 3 0x3aa433224855db78a880)) (.node 581224807 (.leaf 3 0x6a8ab6b450d527f2d6c8a40) (.leaf 3 0x42aeac48c9e309240))) (.node 585780553 (.node 585730219 (.leaf 3 0x95075b3a3ff48880) (.leaf 3 0x125456f212657d8d355c0)) (.node 586152307 (.leaf 3 0x926686e4ad5325ac8180) (.leaf 3 0xb47c881e3922836540))))) (.node 596956847 (.node 593807611 (.node 591578593 (.node 590322097 (.leaf 2 0x172808a280) (.leaf 3 0x3d42d25247562a292400)) (.node 591658897 (.leaf 3 0x345c4539113971ab6600) (.leaf 3 0xf56342e09f4aa80))) (.node 595981173 (.node 594721837 (.leaf 3 0x1ba3c764d13086ad0e468934400) (.leaf 3 0xc7b8c1513236794a040)) (.node 596473357 (.leaf 3 0x30530884aef4902e6e40) (.leaf 3 0x68b4168221881c8380)))) (.node 602302721 (.node 601645053 (.node 600832329 (.leaf 2 0x346b5d2a0b040) (.leaf 3 0xece279e406a22494f5500)) (.node 601743621 (.leaf 3 0x7568d8478d50b047a40) (.leaf 3 0x12a97c7488cbfe09040))) (.node 603975159 (.node 603905023 (.leaf 3 0x68faa47a22c4e28a840) (.leaf 3 0xabe18a03e0444fc0)) (.node 612366631 (.leaf 3 0xbef0a52eb98c60c0) (.leaf 3 0x83312131b2dea4b0aac0)))))) (.node 623253271 (.node 619907447 (.node 616767523 (.node 615902629 (.node 615778171 (.leaf 2 0x67ec91c0) (.leaf 3 0x92f2dc380c6aefff87200)) (.node 616576481 (.leaf 3 0x19a1437900b343c9b44c0) (.leaf 3 0x1d5e47002421a0b75580))) (.node 617127933 (.node 617002381 (.leaf 3 0x3a18cc90014c7040) (.leaf 3 0x1b0446d581e06040)) (.node 618288287 (.leaf 3 0x78f0714920200c555c0) (.leaf 3 0xcdc7d29917c1238a040)))) (.node 620755771 (.node 620019289 (.node 620014453 (.leaf 2 0x9252ff88a00) (.leaf 3 0x1eabc6a32494545800)) (.node 620311807 (.leaf 3 0xf7189039d47040) (.leaf 3 0x68d98aa09e68cfd0404fc0))) (.node 622938691 (.node 621912121 (.leaf 3 0x5aaff28248b4dc1144b666ae53c0) (.leaf 3 0x45f52220b990f8568d40)) (.node 623039623 (.leaf 3 0x4ce58e0e5087a00) (.leaf 3 0x16d9c7a456a89080))))) (.node 645428593 (.node 625399441 (.node 624612511 (.node 623320919 (.leaf 2 0x8d3298e35440) (.leaf 3 0x956289899887788040)) (.node 625258237 (.leaf 3 0x1cc9c1243d6c09a00) (.leaf 3 0x2d6a240266c4697911b24fc0))) (.node 644280487 (.node 638839759 (.leaf 3 0x365e324a2305a0588000) (.leaf 3 0x2b888f0ddd32210249c40)) (.node 644557981 (.leaf 3 0x2486b1722059fc8000) (.leaf 3 0x8d235a85c82e06fc934400)))) (.node 647152059 (.node 646483933 (.node 645593287 (.leaf 2 0x55d008840) (.leaf 3 0xd51ab265f22d242a4adc0)) (.node 647097527 (.leaf 3 0x15b881034e0049940) (.leaf 3 0xdb38558c03f170bf5500))) (.node 650512193 (.node 647957887 (.leaf 3 0x215c90a02f470761c8880) (.leaf 3 0x249b56e3c50131488a8c0)) (.node 651782143 (.leaf 3 0x1043dd142971589ac0) (.leaf 3 0x8585e8e5bcf7144e4cd4c907940))))))) (.node 751179661 (.node 694665463 (.node 677487511 (.node 662091377 (.node 653918207 (.node 652607449 (.leaf 2 0x10d59cfe4c9a00) (.leaf 3 0x6c6ba44c44be0ab4580)) (.node 654689281 (.leaf 3 0x58f8d92ae9f2940b46e40) (.leaf 3 0x3444ff58cb09fc27022b2480))) (.node 668355859 (.node 668058697 (.leaf 2 0xcd2c41c8080) (.leaf 3 0x476d87861712036640)) (.node 670973209 (.leaf 3 0x124d7d9e84c3e9f70ab4440) (.leaf 3 0xb2229140593235008180)))) (.node 688746719 (.node 687082567 (.node 677567881 (.leaf 2 0x271f08080) (.leaf 3 0x6a93564a160a5cd9235480)) (.node 687603583 (.leaf 3 0x555964c0980888186cf40) (.leaf 3 0x19e633d56b99f8a380))) (.node 693931267 (.node 688912899 (.leaf 3 0x79b13ccc44a95448a80) (.leaf 3 0xe76a52612aa5ca040)) (.node 694076941 (.leaf 3 0x17bef2211f152540) (.leaf 3 0x21b1f1475646dc2036580))))) (.node 745470931 (.node 713234021 (.node 695545861 (.node 694963781 (.leaf 2 0x1bf5e1081c0) (.leaf 3 0x1a2d5d31e494ba473480)) (.node 710548347 (.leaf 3 0x1e19514600ab0489c0) (.leaf 3 0x6524880cf03e8b040))) (.node 721283713 (.node 717030067 (.leaf 3 0x126a6cc5150d2132533440) (.leaf 3 0x78d5a9392281454a800)) (.node 745313897 (.leaf 3 0x851b32beba7c8b195b200b6af80) (.leaf 3 0x1a23751901b2a80e0aeae40)))) (.node 748214821 (.node 746147557 (.node 745786289 (.leaf 2 0xb3bc3e164e00) (.leaf 3 0x7b0445929eb6e88840)) (.node 747756901 (.leaf 3 0x2c77c8895acc9040) (.leaf 3 0x1291839163622724c0))) (.node 748633631 (.node 748351479 (.leaf 3 0x3548d2811080887940) (.leaf 3 0x38d091275641140)) (.node 749822617 (.leaf 3 0x37f4d09c94d1708000) (.leaf 3 0xec240147048840)))))) (.node 768556627 (.node 763940609 (.node 759570109 (.node 753968287 (.node 752552221 (.leaf 2 0x69e1a8a940) (.leaf 3 0x1b2bd2f6263659680529366c0)) (.node 757093609 (.leaf 3 0x87271c59934712636580) (.leaf 3 0x61e7b22c1df6480468d40))) (.node 763052053 (.node 759936161 (.leaf 3 0x4fc08f302b84984440) (.leaf 3 0x28d370ec23479406800)) (.node 763168577 (.leaf 3 0x1719842d5530860c0) (.leaf 3 0x87ebc833e1009280)))) (.node 765847853 (.node 764590531 (.node 764228161 (.leaf 2 0x7e308200) (.leaf 3 0x10a6a0f29040267e78b35440)) (.node 765534271 (.leaf 3 0x35bf0e3bb98e0568d80) (.leaf 3 0x7aaea5610354a492b5580))) (.node 767164207 (.node 765935551 (.leaf 3 0x74549d9113559bd87080) (.leaf 3 0x74033472becaac88024fa9535640)) (.node 767415133 (.leaf 3 0xd529f042510266f138825640) (.leaf 3 0x2164d9b6f1188d1bbd4c7b45c0))))) (.node 797964053 (.node 794381587 (.node 773011563 (.node 769524293 (.leaf 2 0x1bcceca100) (.leaf 3 0x6ab4739aa58f547894054304cde4fc0)) (.node 792987703 (.leaf 3 0x277d9201a436bcc74480) (.leaf 3 0x454670a892fe60b88b00))) (.node 795040201 (.node 794851327 (.leaf 3 0x24895ac12a5521dac9100) (.leaf 3 0x18834d9d20ae2436540)) (.node 796413697 (.leaf 3 0x197cae941a2c5980) (.leaf 3 0x350d9e6050507e89b27266c0)))) (.node 802285591 (.node 799014911 (.node 798355423 (.leaf 2 0x851b327ef8902676600) (.leaf 3 0x756622991e8c818841a253c0)) (.node 802120057 (.leaf 3 0xece058712a2e6d00a080) (.leaf 3 0x2bfc001e2be3d0c8ac0))) (.node 802683397 (.node 802521571 (.leaf 3 0x77c46046aa2036600) (.leaf 3 0x3549fa84822d16dad8834640)) (.node 805169153 (.leaf 3 0xcb8234f337e2736680) (.leaf 3 0x15dc911507fe403700)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab15 : GoodC 805300007 := ⟨(.node 967452901 (.node 872413567 (.node 830540449 (.node 822375343 (.node 808755809 (.node 806049161 (.node 805304831 (.leaf 2 0x53e61076640) (.leaf 3 0x6d7c891fdd004e0ceaf80)) (.node 808099793 (.leaf 3 0x2072344c34abe0a880) (.leaf 3 0x6adf0f85cdb50da12e5540))) (.node 811301787 (.node 810810361 (.leaf 2 0x39aa70a9c0) (.leaf 3 0x6ab5c369220004c99c0)) (.node 811444223 (.leaf 3 0x19c18e23c3222f6600) (.leaf 3 0x110343eb0c0859ac974580)))) (.node 824252491 (.node 822838969 (.node 822720421 (.leaf 2 0x325da49b4540) (.leaf 3 0x61550f4c42c22366c0)) (.node 823279021 (.leaf 3 0x801d889474b49240) (.leaf 3 0x1a268c9e48c6a9c88468e00))) (.node 827624251 (.node 827316481 (.leaf 3 0x141e49213c28232480) (.leaf 3 0x2589079d2383c156cec0)) (.node 829690963 (.leaf 3 0x54d71d9a8209e8a840) (.leaf 3 0x2892888f4bc91b5740))))) (.node 865228411 (.node 833694613 (.node 831041503 (.node 830942593 (.leaf 2 0x2392389a00) (.leaf 3 0x1cff23c658008ac0)) (.node 832802269 (.leaf 3 0x1aaa123a496cba6eb49a4580) (.leaf 3 0x1a367fe488d9983b94a240))) (.node 834037159 (.node 833830783 (.leaf 3 0x3fb30f086aeddc9202b4ae40) (.leaf 3 0x80668f6de7101b3868804873c0)) (.node 862871881 (.leaf 3 0x3a362cd28448b46c0) (.leaf 3 0x80debe59374afca8923b66c0)))) (.node 868877311 (.node 865597837 (.node 865488871 (.leaf 2 0x54a7cb09100) (.leaf 3 0xd5682fa456cb99c1a124c40)) (.node 866175703 (.leaf 3 0x1632a69434e45880) (.leaf 3 0x69ab27757c9854959a5764a0c0))) (.node 870710781 (.node 869543119 (.leaf 3 0x92caf1b2628b408100) (.leaf 3 0x21c031238ce0a880)) (.node 871779523 (.leaf 3 0x3658020d2b1fa43226c40) (.leaf 3 0x2d535ff63926d1bacbe445fc0)))))) (.node 923254747 (.node 884093983 (.node 875842189 (.node 875041059 (.node 874492163 (.leaf 2 0x8568d98c2195355c0) (.leaf 3 0x15a35f88b1727709900)) (.node 875296511 (.leaf 3 0xa6fe442c046840) (.leaf 3 0x624a6939298f748a00))) (.node 878275201 (.node 878201791 (.leaf 3 0x393d2a51a212f694a8c0) (.leaf 3 0xe63e3c63e1900480)) (.node 878610323 (.leaf 3 0x344000fe4cb3f172680) (.leaf 3 0x127c405d800f88880)))) (.node 918454269 (.node 884932507 (.node 884600161 (.leaf 2 0x688207f49900) (.leaf 3 0x57f5f070d95b7b080468c40)) (.node 887303941 (.leaf 3 0xd01b62ae851d4164ef198c8ac0) (.leaf 3 0x1d11b556ea64164d0a3424b040))) (.node 920687863 (.node 918550531 (.leaf 3 0x4b444aacc7908800) (.leaf 3 0x568d68a4415092132480)) (.node 921747331 (.leaf 3 0x24033743f44410422a8a040) (.leaf 3 0x3eac8993543a2925c0))))) (.node 932281711 (.node 928819081 (.node 926483737 (.node 924831451 (.leaf 2 0x4e6f272400) (.leaf 3 0x3355ef0b28146ee8a100)) (.node 927991153 (.leaf 3 0x95e241039538a9c0) (.leaf 3 0x631400a1aaae0d48880))) (.node 930955231 (.node 929972489 (.leaf 3 0x1f737a28f6666119135540) (.leaf 3 0x24c2b086515692489c0)) (.node 931021823 (.leaf 3 0x292d4780c848346affc3c224fc0) (.leaf 3 0x3a6a30d57b1964435c0)))) (.node 952182271 (.node 947393893 (.node 933453349 (.leaf 2 0xf98a09b4400) (.leaf 3 0xaee6650b63ab94086ad40)) (.node 951015181 (.leaf 3 0x4995b2c0abd7b09b4440) (.leaf 3 0x3196226153120a180))) (.node 960888961 (.node 959305063 (.leaf 3 0x15ef0540a172b2e6a0d80) (.leaf 3 0x12c9bcbca812ba89000)) (.node 966906103 (.leaf 3 0x3aa8b78702eb64a795eec9900) (.leaf 3 0x1aa7c1310756117709140))))))) (.node 1072790143 (.node 1015414657 (.node 1002018119 (.node 994959961 (.node 980755913 (.node 967689161 (.leaf 2 0x148ca252480) (.leaf 3 0x49225464470856ca940)) (.node 980877309 (.leaf 3 0xa2afee383546889c0) (.leaf 3 0x122072ca26d9fc004c040))) (.node 998900641 (.node 995098597 (.leaf 2 0x25109180) (.leaf 3 0x2a0eac949733b362d2540)) (.node 1000784383 (.leaf 3 0x440128a5bc8000) (.leaf 3 0x2ebb2294adbe387b4540)))) (.node 1007939311 (.node 1004788831 (.node 1004638361 (.leaf 2 0xe2107000) (.leaf 3 0x28fb1e11a31d1108240)) (.node 1005296969 (.leaf 3 0x1031022eacd632899c0) (.leaf 3 0x1483b254397108840))) (.node 1012362793 (.node 1008545371 (.leaf 3 0x40bbd923c42549800) (.leaf 3 0x959f52d2c0b26ea3488880)) (.node 1013148469 (.leaf 3 0x1d701260bf908000) (.leaf 3 0x19ccfca004af82803a53c0))))) (.node 1026881279 (.node 1022755171 (.node 1019348609 (.node 1015459261 (.leaf 2 0x6685678e355c0) (.leaf 3 0x68b973c89c9064d065614249dc0)) (.node 1020515087 (.leaf 3 0x920acd8261121b0a74480) (.leaf 3 0xb6ae5c4451568b2403c5335c0))) (.node 1023410041 (.node 1023279391 (.leaf 3 0x9ef60456cdf3c5980) (.leaf 3 0xd1ee0cbf7044416d615f40)) (.node 1025920531 (.leaf 3 0x926fcac8c9371a6855a266ae53c0) (.leaf 3 0x2d5e9c188a2ac9adcf5220b6ae00)))) (.node 1030905367 (.node 1027457953 (.node 1027093897 (.leaf 2 0x249106f92f5580) (.leaf 3 0x3acc406ca994749800)) (.node 1030375777 (.leaf 3 0x2488d8b85021ab470b80a140) (.leaf 3 0x745d41509278e009000))) (.node 1069449727 (.node 1067888831 (.leaf 3 0x16cb95ed1238746498c0) (.leaf 3 0x53fe1ce595c4aa40)) (.node 1070179717 (.leaf 3 0x29eb0251452548a00) (.leaf 3 0x17c9a250668f09b738b200)))))) (.node 1162448641 (.node 1081915907 (.node 1078406401 (.node 1077534691 (.node 1073602561 (.leaf 2 0x118aac9140) (.leaf 3 0x5500862db64dfff6f232700)) (.node 1077542911 (.leaf 3 0x721695cc386040) (.leaf 3 0x3fbe923bbdc09980))) (.node 1080948857 (.node 1078585813 (.leaf 3 0x1a2afd161f0860c0) (.leaf 3 0x318d022b65c5a1dcb100)) (.node 1081604081 (.leaf 3 0x335df0284f231f6e489c0) (.leaf 3 0x3701841d58f410473600)))) (.node 1117959847 (.node 1106411107 (.node 1082128351 (.leaf 2 0x42ba48040) (.leaf 3 0xb58cc500c11fc8ca66ae00)) (.node 1114979233 (.leaf 3 0x356272ace5c432bb4a800) (.leaf 3 0x20fd445a22eb0a8ab4400))) (.node 1146999173 (.node 1127619649 (.leaf 3 0x3508d4fe132848ec6000) (.leaf 3 0x7eadcc8e213029f8ce97b5580)) (.node 1150742007 (.leaf 3 0x76645560912bb1d4b040) (.leaf 3 0x2554408de88c1900))))) (.node 1183317979 (.node 1171618561 (.node 1171256041 (.node 1162936723 (.leaf 2 0x6a909dfc9940) (.leaf 3 0x61045117033465bf17498b180)) (.node 1171480447 (.leaf 3 0x5a1a02236540e309100) (.leaf 3 0x95b18d0237e6fc82c0))) (.node 1182906943 (.node 1175561393 (.leaf 3 0xb667a1a91122c309900) (.leaf 3 0x29b6b24b91ca7890409d1d00)) (.node 1183166797 (.leaf 3 0x3fec1cb65d6ec89040) (.leaf 3 0x11ea72411286140)))) (.node 1201664467 (.node 1191179993 (.node 1189375337 (.leaf 2 0x89808c2e365c0) (.leaf 3 0x126b292644728454266c80)) (.node 1193250701 (.leaf 3 0x1a22bd929408c9aa2a76700) (.leaf 3 0x165b83b6c5e49bba509800))) (.node 1204027007 (.node 1203334463 (.leaf 3 0xd19fe1425eabab8c22b2500) (.leaf 3 0x2348ca2cdfb1a089325805c45c0)) (.node 1207950333 (.leaf 3 0x52b15e5485b0265b3500) (.leaf 3 0x4fca1b8618c846900)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab16 : GoodC 1224579073 := ⟨(.node 1514412833 (.node 1304418281 (.node 1245911533 (.node 1236593279 (.node 1233075387 (.node 1231615141 (.node 1224734359 (.leaf 2 0x487007a4540) (.leaf 3 0x59f606977103a40)) (.node 1231764727 (.leaf 3 0x8613444d9a990b5500) (.leaf 3 0x4903a4c84d9a08244fc0))) (.node 1233981541 (.node 1233376687 (.leaf 2 0xe4f888900) (.leaf 3 0x92ce8204809b0126365c0)) (.node 1234047443 (.leaf 3 0x1b3777551ed17e04000) (.leaf 3 0x1896b11595cf016754c0)))) (.node 1240852611 (.node 1239927811 (.node 1239814007 (.leaf 2 0x379e78aa80) (.leaf 3 0x1aec1085674207040)) (.node 1240032061 (.leaf 3 0x1eaa14a8e09272c4a888c0) (.leaf 3 0x11da8e256747980))) (.node 1245729367 (.node 1241483393 (.leaf 3 0x12669dde4fa28f44a00) (.leaf 3 0x616c50b0afa2647800)) (.node 1245891329 (.leaf 3 0x12a9b4614a44814c48900) (.leaf 3 0xd50a180bc78c0))))) (.node 1289515081 (.node 1250394491 (.node 1247255887 (.node 1246287871 (.leaf 2 0x1a046bb191eb6600) (.leaf 3 0x27fe48a100b7110568cc0)) (.node 1249782229 (.leaf 3 0x9aff6ca92bcc91355c0) (.leaf 3 0x180fa22950db6780))) (.node 1251213127 (.node 1250971093 (.leaf 3 0x492c65a935b30f9088840) (.leaf 3 0x75625c50b518c9200)) (.node 1289061241 (.leaf 3 0x1248dcc428518ff5c342640) (.leaf 3 0x4e9e45dfc0c8880)))) (.node 1297334263 (.node 1293041311 (.node 1291182103 (.leaf 2 0x42c9a31cd82b2540) (.leaf 3 0x450966540f046800)) (.node 1294164523 (.leaf 3 0x64d61ea6a24ca040) (.leaf 3 0x17a771613f1aa88040))) (.node 1301640743 (.node 1297618563 (.leaf 3 0xb328248a3e108880) (.leaf 3 0x5aacddaa143552467095896ae00)) (.node 1302829123 (.leaf 3 0x20746120461c7980) (.leaf 3 0x34596e54954e4f6b2f91b55c0)))))) (.node 1391304081 (.node 1363762657 (.node 1317729603 (.node 1307834753 (.node 1304430583 (.leaf 2 0x19d307180) (.leaf 3 0x6e7239a257dfc454b300)) (.node 1309524361 (.leaf 3 0xdd4449559fc5b40) (.leaf 3 0xb8bed22e453632525c0))) (.node 1342022113 (.node 1324291273 (.leaf 2 0xa15a08980) (.leaf 3 0xcbbd292e368bc94c180)) (.node 1355055103 (.leaf 3 0xbf78698926b8ff0a980) (.leaf 3 0x2d9b930981718e80ea5540)))) (.node 1376997119 (.node 1374965833 (.node 1374247681 (.leaf 2 0xe04943cc1aa4fc0) (.leaf 3 0xd11485c86d9b4520ca280)) (.node 1375207381 (.leaf 3 0x6a8a90f922809d22b66c0) (.leaf 3 0x6ab3d82e2a750c36780))) (.node 1387862533 (.node 1377824849 (.leaf 3 0x2d9a758e44428b014e55c0) (.leaf 3 0x74cda106756bb318f6680)) (.node 1389398917 (.leaf 3 0x32ab78fe940e96f49980) (.leaf 3 0x88e248d5132a69335440))))) (.node 1496401691 (.node 1443208429 (.node 1437524887 (.node 1431308287 (.leaf 2 0x77072ca000) (.leaf 3 0x6ab286355f9a589240)) (.node 1442576341 (.leaf 3 0x68e94a0c4b9aa954172440) (.leaf 3 0x6f6df924286090ad1f80))) (.node 1492829441 (.node 1490941861 (.leaf 3 0x10e89754da71e4cd240) (.leaf 3 0x25f644992202d281214d5f40)) (.node 1496241779 (.leaf 3 0xd543ce392c0a06357d59564734c0) (.leaf 3 0x3adf226dcac8040)))) (.node 1499581837 (.node 1496724861 (.node 1496422217 (.leaf 2 0x16a98cc87980) (.leaf 3 0x46f81c10d5a71c5f4580)) (.node 1497386413 (.leaf 3 0x106104285ba5bcf7192640) (.leaf 3 0xe6e125d11fe9a4a1c0))) (.node 1509154433 (.node 1505208161 (.leaf 3 0xc098916196b409840) (.leaf 3 0x3d9904708a05cb6c0b040)) (.node 1511379701 (.leaf 3 0x1e7e2d087e00a800) (.leaf 3 0x7e2348153ca88b000))))))) (.node 1622888447 (.node 1588513447 (.node 1530332801 (.node 1527119681 (.node 1519903361 (.node 1519691779 (.leaf 2 0x10f41bcb8c0) (.leaf 3 0x7db6226df648300)) (.node 1525996441 (.leaf 3 0x77bd1ca49021034573540) (.leaf 3 0x147c06819a3ed133240668e00))) (.node 1528583137 (.node 1527881983 (.leaf 2 0x3aa692099475540) (.leaf 3 0x2c98f35a221177c8a380)) (.node 1529334271 (.leaf 3 0x126c2c9f286aa73c59c0) (.leaf 3 0xad1a937fe5020d9c894189a00)))) (.node 1535065981 (.node 1534322683 (.node 1531871227 (.leaf 2 0xd567f284a140) (.leaf 3 0xc7008045b3905a832d2540)) (.node 1534802911 (.leaf 3 0x22879ba72c5ac198d0568d40) (.leaf 3 0x3c18d54e7c881c0))) (.node 1546107037 (.node 1535112191 (.leaf 3 0x216f220a044140) (.leaf 3 0x2553d9c1c049d558c040)) (.node 1585952383 (.leaf 3 0x57704c8c028bb9d9935500) (.leaf 3 0x4d50c4057f96691b54c0))))) (.node 1604445943 (.node 1595735573 (.node 1589794651 (.node 1589442487 (.leaf 2 0x4d9e77d20a040) (.leaf 3 0xd53da1440c142536640)) (.node 1591852417 (.leaf 3 0x498d0c724282000) (.leaf 3 0x58f0fa520c36657df4009240))) (.node 1600023617 (.node 1596518101 (.leaf 3 0x61e50ca1dec0c9040) (.leaf 3 0x8734972c1bfd493b5580)) (.node 1604142187 (.leaf 3 0xd530a460076704b100) (.leaf 3 0xbe53842d57d3462436600)))) (.node 1610283007 (.node 1605172357 (.node 1604640481 (.leaf 2 0x374b7c841a5ba4fc0) (.leaf 3 0x349c1dcec9a62a5490c0)) (.node 1606222327 (.leaf 3 0xa6ae1aa7a28e78c5240a6ae00) (.leaf 3 0x26466016e56d99549240))) (.node 1612104833 (.node 1610416127 (.leaf 3 0xa3e065ab7cc008b80) (.leaf 3 0x5abccc4b19d00965a3663c0)) (.node 1616721367 (.leaf 3 0x19a9736d2584be78809a40) (.leaf 3 0x2921d52fd124ac44a040)))))) (.node 1730977741 (.node 1659526303 (.node 1648504981 (.node 1645674487 (.node 1622900683 (.leaf 2 0xb5046900) (.leaf 3 0x1aa8fb8048aac9e58ca80)) (.node 1646560969 (.leaf 3 0x590f44a139e32036640) (.leaf 3 0x9e3324cb29a08840))) (.node 1654665601 (.node 1649402803 (.leaf 3 0x335a4410c1cc8840) (.leaf 3 0x63479cb005ed09040)) (.node 1659280633 (.leaf 3 0xc342b4735f0a0fa59d567e73ca240) (.leaf 3 0x68118bffa22d10576881c0)))) (.node 1668659353 (.node 1667777701 (.node 1667288071 (.leaf 2 0x42b2c74b240) (.leaf 3 0x7895113357809211356c0)) (.node 1668279643 (.leaf 3 0x4848b29334899c0) (.leaf 3 0x3a27030c28edf09b44c0))) (.node 1727908993 (.node 1673552179 (.leaf 3 0xcd466781309271b7ce4a980) (.leaf 3 0x16abff4532ab8e2f143425c0)) (.node 1730453521 (.leaf 3 0x99e88ca984c7091c0) (.leaf 3 0x6731c457bfdc8880))))) (.node 1749953281 (.node 1736894017 (.node 1732474859 (.node 1731185641 (.leaf 2 0x200807000) (.leaf 3 0x14351b8aad9805f1c36540)) (.node 1735317589 (.leaf 3 0x30f66e5427b7f4a840) (.leaf 3 0x6a8bbf0c2b9a1d78c35540))) (.node 1743567361 (.node 1737961471 (.leaf 3 0x9313694031bc7940) (.leaf 3 0x68e39c2b1612df852b2400)) (.node 1744615423 (.leaf 3 0x431abd03e1cc8903240a6ae40) (.leaf 3 0x28e3072e270091c0)))) (.node 1756744613 (.node 1751642867 (.node 1750168099 (.leaf 2 0x2dd9c784400) (.leaf 3 0x8c142824169ca000)) (.node 1756243249 (.leaf 3 0x153a34cb6262c19306000) (.leaf 3 0x2d981ec225244e4989240))) (.node 1768091263 (.node 1756901191 (.leaf 3 0x7814b43a3b3400) (.leaf 3 0x490d19fb170b45e120440)) (.node 1770071621 (.leaf 3 0x330aa8500d26e63f34a840) (.leaf 3 0xf906e4c164bb1475540)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab17 : GoodC 1771925137 := ⟨(.node 2147205121 (.node 1998061531 (.node 1862268607 (.node 1847272351 (.node 1837092847 (.node 1774615867 (.node 1772890177 (.leaf 2 0x40c728a4584ec0) (.leaf 3 0x572a3c33ea48a800)) (.node 1774976691 (.leaf 3 0x1356c4d25493a891078c0) (.leaf 3 0xdab7629a18926f4bb4400))) (.node 1842860801 (.node 1837101061 (.leaf 2 0x2472aed70c6940) (.leaf 3 0x3011472b2462e8b4b1c0)) (.node 1844959267 (.leaf 3 0x18758328181fc8100) (.leaf 3 0x1a2f720694327f849900)))) (.node 1857402367 (.node 1852338437 (.node 1850995397 (.leaf 2 0x88591cb140) (.leaf 3 0xcd4220b191647840)) (.node 1855073107 (.leaf 3 0xbe90c2c326498c0) (.leaf 3 0x15344890d9cb51080584d40))) (.node 1859645989 (.node 1857420127 (.leaf 3 0xb29638654c6880) (.leaf 3 0x10e3aa28509423c8645900)) (.node 1862032989 (.leaf 3 0x68d466d32aa231d9305540) (.leaf 3 0x52609019d5e351222124c40))))) (.node 1921779691 (.node 1901114881 (.node 1868565731 (.node 1865582863 (.leaf 2 0x2d43bc581414d5f40) (.leaf 3 0x6a56a486c6e20ab45c0)) (.node 1894674193 (.leaf 3 0xe07044d551e5dca280) (.leaf 3 0xe8ca0a494b26d0a1c0))) (.node 1917797911 (.node 1907192761 (.leaf 3 0x5936347d52d25a32bf8b240) (.leaf 3 0x1283796178b894b880)) (.node 1921280281 (.leaf 3 0x2496f8522184fb0a040) (.leaf 3 0x29630e2409189b44c0)))) (.node 1961754621 (.node 1934556607 (.node 1933877207 (.leaf 2 0x524394355c0) (.leaf 3 0x10250e37a8349880)) (.node 1938708361 (.leaf 3 0x141a1a961aa8149900) (.leaf 3 0x14c11a53eb030c040))) (.node 1995238561 (.node 1989684001 (.leaf 3 0x21ab656ab133cd18af332400) (.leaf 3 0x5f49413a550b05100)) (.node 1997817331 (.leaf 3 0x286e2120135f59635700) (.leaf 3 0x14863c95aacd0188a00)))))) (.node 2038011037 (.node 2016247771 (.node 2010471523 (.node 2001698803 (.node 2001454849 (.leaf 2 0x3802db965568d80) (.leaf 3 0x3654f1b91b55cf824934600)) (.node 2007677957 (.leaf 3 0x1700f114366e481958b180) (.leaf 3 0x19cf492bd1134c40a180))) (.node 2014323623 (.node 2013518207 (.leaf 3 0x1ef908c959adcac9b4540) (.leaf 3 0x1af00201c8b880c0)) (.node 2015045803 (.leaf 3 0x42d1193224fb89800) (.leaf 3 0x29461beaab245980)))) (.node 2020463513 (.node 2016959767 (.node 2016678187 (.leaf 2 0x19bb08981a4d80) (.leaf 3 0x3088e055b3cefe7252600)) (.node 2017213951 (.leaf 3 0x18fed24882048080) (.leaf 3 0xe1f220783fc834480))) (.node 2030683003 (.node 2029541407 (.leaf 3 0x340f28a12e0230b080) (.leaf 3 0xe963a2806e8f5299491c0)) (.node 2030829187 (.leaf 3 0x911827c85aa67d088900) (.leaf 3 0x80a51973ae7b232580))))) (.node 2054810983 (.node 2046804187 (.node 2045513857 (.node 2042479393 (.leaf 2 0x2bec68a8c0) (.leaf 3 0xb66f989937fc308a40)) (.node 2045763583 (.leaf 3 0x2e68a119b350c06a40) (.leaf 3 0xc97a8145b36490cdb24fc0))) (.node 2050229579 (.node 2049848257 (.leaf 3 0x26ce8101ab671e087280) (.leaf 3 0x3459b8a89100b07180)) (.node 2054371741 (.leaf 3 0x66a1e501814f0aa00) (.leaf 3 0x15272113a7ebc9b4540)))) (.node 2062430849 (.node 2061118721 (.node 2054823223 (.leaf 2 0x23306900) (.leaf 3 0x1d1079386542af788880)) (.node 2061254911 (.leaf 3 0x6b277cf438175c08940) (.leaf 3 0x6e0ac43d5400ee2546c0d80))) (.node 2139029377 (.node 2130434143 (.leaf 3 0x42b46c2f0cc88386809800) (.leaf 3 0x137185e5d374b782e849ac0)) (.node 2144534527 (.leaf 3 0xcfaca05fa029abc8a4bc9940) (.leaf 3 0x9397fe18a91607c292580))))))) (.node 2415900633 (.node 2322060511 (.node 2163460067 (.node 2155724737 (.node 2154814561 (.node 2147483647 (.leaf 2 0x34ca0f09ff93b5680) (.leaf 3 0x927ffdf0ae448fdd4c5c87c0)) (.node 2155585633 (.leaf 3 0x4929e11ef265f7d92436580) (.leaf 3 0x41f91a2777407240))) (.node 2157204703 (.node 2155960789 (.leaf 2 0xb4e0e2436540) (.leaf 3 0x2807f1268997ed92b5680)) (.node 2163206099 (.leaf 3 0x55dc1c9772c80edb267c0) (.leaf 3 0x7557689894d929f0586900)))) (.node 2212562377 (.node 2163851139 (.node 2163465929 (.leaf 2 0x100bc6900) (.leaf 3 0xdf7a24892ec6ac0)) (.node 2164254671 (.leaf 3 0x1248fc204e0cd1f00787f4480) (.leaf 3 0x2b7370a95843b60d180))) (.node 2258304787 (.node 2229988471 (.leaf 3 0x2d9b88b200c00e3cb4b040) (.leaf 3 0x742528f73c6ecae69b54b04b840)) (.node 2288767373 (.leaf 3 0x2d0230b9e1ef4c900) (.leaf 3 0x1d16186ec9768a243bc9880))))) (.node 2378865163 (.node 2346684619 (.node 2333293321 (.node 2322071509 (.leaf 2 0x53a86900) (.leaf 3 0x12121512669dd152d2500)) (.node 2343085081 (.leaf 3 0x8440324021f7a0c180) (.leaf 3 0x5b32a196ceedde2324c0))) (.node 2370283381 (.node 2365267291 (.leaf 3 0x18ade5a328967a4614249d40) (.leaf 3 0x126e453f28108b04a180)) (.node 2377389229 (.leaf 3 0x3773ae5422457e7a2e86600) (.leaf 3 0x4913cc865448f2d0e05480)))) (.node 2386502527 (.node 2382345857 (.node 2380395247 (.leaf 2 0x701bc89c0) (.leaf 3 0x85b57b43aa26d1724b78a040)) (.node 2385124509 (.leaf 3 0x74269254266d7e1809746c0) (.leaf 3 0x1255fa075aa6fabc9435440))) (.node 2406221471 (.node 2403317283 (.leaf 3 0xb663c11c4e95476bd4a080) (.leaf 3 0x62d0ee16b571b047040)) (.node 2406580221 (.leaf 3 0x258920e4fd57ce848100) (.leaf 3 0xa941951200012a116ce40)))))) (.node 2496785023 (.node 2472980299 (.node 2460919213 (.node 2449024951 (.node 2415914493 (.leaf 2 0xe89cc98e95640) (.leaf 3 0x1e718914fbaed23276680)) (.node 2457521701 (.leaf 3 0xd693b1a3c13208f2120700) (.leaf 3 0x3aa45e6d140568d1d3872925c0))) (.node 2467073207 (.node 2463178171 (.leaf 3 0x124eaca9222509000) (.leaf 3 0xa8d74450637100568d00)) (.node 2468018687 (.leaf 3 0x1be51a268640a040) (.leaf 3 0x20edda2e76645b709100)))) (.node 2486569153 (.node 2480064127 (.node 2477278891 (.leaf 2 0x1d11531a2524c0) (.leaf 3 0x41ee62433008c2c36540)) (.node 2482573237 (.leaf 3 0x9111be9130e6a009940) (.leaf 3 0x9b24772c27f531326266c0))) (.node 2492600359 (.node 2491774343 (.leaf 3 0x105996cb0253d62da0b100) (.leaf 3 0x25923d5138f25714f949300)) (.node 2494978049 (.leaf 3 0x6a936af650995708ac0) (.leaf 3 0x44d000a807d009000))))) (.node 2586290587 (.node 2502349627 (.node 2501246207 (.node 2498450047 (.leaf 2 0x4ad132a53a5fc0) (.leaf 3 0x282e6ed59402641d83b2d2480)) (.node 2501558603 (.leaf 3 0x3a2bbebe48ec0283540) (.leaf 3 0x66e2c464a602fc9940))) (.node 2579025223 (.node 2555899747 (.leaf 3 0x4927024656a48840) (.leaf 3 0x2c9b793725028eff54c840)) (.node 2580505801 (.leaf 3 0x2d556817455a6946900) (.leaf 3 0x92693aba8598bde50aa00)))) (.node 2590035841 (.node 2588404919 (.node 2586788317 (.leaf 2 0xd54bda12525c0) (.leaf 3 0x2489e3342a55f0b35580)) (.node 2588926737 (.leaf 3 0x3449d4fc912419491c0) (.leaf 3 0x42a79bb6005c935ee343e8e00))) (.node 2603293901 (.node 2595237503 (.leaf 3 0x2a0528cf7fcb8c0) (.leaf 3 0x9bb0692426e8b1c0)) (.node 2603606759 (.leaf 3 0xe89ecea92035abdc2648000) (.leaf 3 0x14c57c95056454e34b744c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab18 : GoodC 2607233311 := ⟨(.node 3291145183 (.node 3058264441 (.node 2852559067 (.node 2709672901 (.node 2620467511 (.node 2615245441 (.node 2608852111 (.leaf 2 0x4933ad313354c0) (.leaf 3 0x1aacfec2cab4573c8d05680)) (.node 2615672827 (.leaf 3 0x15b3653c1f0d3568d672024c5bc0) (.leaf 3 0x744e6a03da29383165867c0))) (.node 2681635273 (.node 2672218279 (.leaf 2 0x124a271794d080) (.leaf 3 0x3bc4f26919105ce0c0468c80)) (.node 2686897459 (.leaf 3 0x5214625836090ca940) (.leaf 3 0x1076c31914fc5980)))) (.node 2750262793 (.node 2748824149 (.node 2723331271 (.leaf 2 0x42185c9a4400) (.leaf 3 0x22cdadcb111bc5b199548d40)) (.node 2749909633 (.leaf 3 0x19c31f280a93f50c4a0d40) (.leaf 3 0xbf84680ec009344c0))) (.node 2776447567 (.node 2753529307 (.leaf 3 0x266ae4891924066749040) (.leaf 3 0x3409a68641690eca8c0)) (.node 2781127333 (.leaf 3 0x4bf41b266f39090c0) (.leaf 3 0xee90a15084ca3ecdac0))))) (.node 3010416131 (.node 2983501821 (.node 2884788163 (.node 2862770881 (.leaf 2 0xd1632ce34c080) (.leaf 3 0x2d52be6a1695ffa93354c0)) (.node 2885659093 (.leaf 3 0x29533eafc68c7b157c99c0) (.leaf 3 0x124dc5f695237b54a0da80))) (.node 2993449721 (.node 2992859647 (.leaf 3 0x102c72051be898c080) (.leaf 3 0x20cb6e4c020b889c0)) (.node 2994549913 (.leaf 3 0xc3903130468d409280) (.leaf 3 0xf510b45e164d869dc8b0c0)))) (.node 3039806849 (.node 3034586867 (.node 3017494471 (.leaf 2 0x1f64050b100) (.leaf 3 0x4a8b5d2661a35421da5a164d80)) (.node 3037810829 (.leaf 3 0x8096c0a08226dcb000) (.leaf 3 0x78162446ffb24a940))) (.node 3053767813 (.node 3052207729 (.leaf 3 0x1d577660ca5aa7790088c0) (.leaf 3 0x680e0dc6895404b1c99c0)) (.node 3054239171 (.leaf 3 0x4966050256ad3f45b40) (.leaf 3 0x842c8211c43cb1c0)))))) (.node 3196050503 (.node 3134823031 (.node 3063296143 (.node 3058731031 (.node 3058363771 (.leaf 2 0x8dc008b80) (.leaf 3 0x38c515a121135580)) (.node 3062233123 (.leaf 3 0x97fa81526c0252b24c0) (.leaf 3 0x491f4c68a06a4bc5a40))) (.node 3069749261 (.node 3068095773 (.leaf 3 0x16fe291259ecc9b4400) (.leaf 3 0x1d566d034520f80ca000)) (.node 3074098561 (.leaf 3 0x3454b00d366be498c0) (.leaf 3 0x1f1f992096ae327758b080)))) (.node 3184091167 (.node 3173445193 (.node 3155116873 (.leaf 2 0x488661cc180) (.leaf 3 0x36544ba491aae0d24fcca40)) (.node 3179545351 (.leaf 3 0xad2341468a1f31bcb840) (.leaf 3 0x248ac2042d541a1b0a34500))) (.node 3192853471 (.node 3191840231 (.leaf 3 0x60be0058adc2c4a940) (.leaf 3 0x2d5dda7c8a1e2183f34c0)) (.node 3193438207 (.leaf 3 0x3222564c20d9eac801235540) (.leaf 3 0x1785169547d942326c0))))) (.node 3220807683 (.node 3209166847 (.node 3208500751 (.node 3200047043 (.leaf 2 0xce4cb8586cb100) (.leaf 3 0x10a767ccc8c58608d8b900)) (.node 3208756741 (.leaf 3 0x929ba7e487f48cb55c0) (.leaf 3 0xc11ee93931c4b08940))) (.node 3210739711 (.node 3210135427 (.leaf 3 0x1a22f14b261f98c44164f40) (.leaf 3 0xf6b5653dc1c7245dfafc9180)) (.node 3220545541 (.leaf 3 0xf55f7b4445ed56a040054a2466fc0) (.leaf 3 0x50ffc781a4dffff9135640)))) (.node 3234404743 (.node 3223069249 (.node 3221200029 (.leaf 2 0x22306fe1e8b6ae40) (.leaf 3 0xb9b82c00f3c43f4580)) (.node 3225387007 (.leaf 3 0x970b7a13e8809c302b2400) (.leaf 3 0x6cda722c4f2c002d2600))) (.node 3286941817 (.node 3244288241 (.leaf 3 0x1c6c16c30627944a34580) (.leaf 3 0x3888c259a81ebb0a980)) (.node 3288416353 (.leaf 3 0x16a88f3550e00c9180) (.leaf 3 0x2d59c690e546ca8d05940))))))) (.node 3702030333 (.node 3461763841 (.node 3335113087 (.node 3318446599 (.node 3294101443 (.node 3291323881 (.leaf 2 0x1038309140) (.leaf 3 0x6a90ba4c2a5a5a40a100)) (.node 3313030933 (.leaf 3 0x13e0020918cecc78c080) (.leaf 3 0x1ab5aa658ab44803f80b040))) (.node 3324084163 (.node 3318659551 (.leaf 2 0x5ffb8934500) (.leaf 3 0xcb74922bff289840)) (.node 3334569781 (.leaf 3 0x65e60f18688900609940) (.leaf 3 0x1357b113ccfe49800)))) (.node 3341217301 (.node 3335520247 (.node 3335494807 (.leaf 2 0xd56e98d2436540) (.leaf 3 0x68c0d18eb557c447080)) (.node 3336148771 (.leaf 3 0x1b2b221a266a550f0535657c0) (.leaf 3 0x2649a44c7e7068c0))) (.node 3455473561 (.node 3451885033 (.leaf 3 0xd0f1a951b3a8a0ba4580) (.leaf 3 0x376c480eb8d70b280)) (.node 3460923547 (.leaf 3 0xb6ff9c5824f721435440) (.leaf 3 0xd13203c24e060f9325500))))) (.node 3505210403 (.node 3489654271 (.node 3482842303 (.node 3465561751 (.leaf 2 0x88183f2c0668dc0) (.leaf 3 0xd52e843440172f0c940)) (.node 3487133059 (.leaf 3 0x35c5c9138b4015a5680) (.leaf 3 0x53e90528c4e68b340))) (.node 3502437991 (.node 3499963293 (.leaf 3 0xd530da2297930c6d002f0a6ae00) (.leaf 3 0xd16a573130da2b92f5500)) (.node 3503282393 (.leaf 3 0x2d9e9d91131c8cd120500) (.leaf 3 0x4b56c904680c60774640)))) (.node 3543138913 (.node 3513105793 (.node 3510982183 (.leaf 2 0x3577b89900) (.leaf 3 0xbbde826ea9cdba49940)) (.node 3535578973 (.leaf 3 0x314ad92c11a33eae264c140) (.leaf 3 0x2b4686b05ca8dee9a8b34440))) (.node 3673537509 (.node 3549266821 (.leaf 3 0xd6f604ad5b5b580a24540) (.leaf 3 0x2669845cd51707122c36540)) (.node 3680546983 (.leaf 3 0x1eaa612bc9963d049744c0) (.leaf 3 0x10b6af52598a5c683ba82e2b4af80)))))) (.node 3898158281 (.node 3734082661 (.node 3715993921 (.node 3710138023 (.node 3704676683 (.leaf 2 0xaead908ce4b200) (.leaf 3 0x34b48f2560909800)) (.node 3712416571 (.leaf 3 0x44936489ffc6900) (.leaf 3 0xd9600ff931c7e319635600))) (.node 3723253871 (.node 3719288431 (.leaf 3 0x354d2e6ccb17fff91b5540) (.leaf 3 0x5e4ac79d96f6e74a140)) (.node 3724087291 (.leaf 3 0x1331ce74886c88032533680) (.leaf 3 0x21e427e5c7620a272480)))) (.node 3808729081 (.node 3791119993 (.node 3737141911 (.leaf 2 0x11786c8800) (.leaf 3 0x3656106d2cd11e9bf8b140)) (.node 3804180271 (.leaf 3 0xa10260b12a45ace098b5580) (.leaf 3 0x78af18a84b9618b080))) (.node 3867749477 (.node 3843532423 (.leaf 3 0x917a491aa566e880c980) (.leaf 3 0x56aa9917768ea5580)) (.node 3869365889 (.leaf 3 0x766fcf9c4c2e0ee14f5600) (.leaf 3 0x31405286abd9a2c98c0))))) (.node 4022501537 (.node 3996115477 (.node 3978002359 (.node 3923501047 (.leaf 2 0x694009940) (.leaf 3 0x12934273c6b2746970c69c0)) (.node 3979862617 (.leaf 3 0x7cdf4246121ac54146cf80) (.leaf 3 0x1be094058eb85119825540))) (.node 4008350519 (.node 4002033331 (.leaf 3 0x99fd2a31fc7317354c0) (.leaf 3 0x18d49795113305cb980)) (.node 4021100581 (.leaf 3 0x18173830743044a744c0) (.leaf 3 0x52ddc922b7ab89880)))) (.node 4034428927 (.node 4029368191 (.node 4027024193 (.leaf 2 0x1240b7984b000) (.leaf 3 0x493432145495223ebca44440)) (.node 4033375609 (.leaf 3 0x5a4540a299e7dc1b2c124d00) (.leaf 3 0x6b623923919c898c0))) (.node 4048148089 (.node 4034496451 (.leaf 3 0x549595fff835a2d0001e36580) (.leaf 3 0xe07f7136160f12b55c0)) (.node 4049457451 (.leaf 3 0x44ab00a81a164f9090c8b40) (.leaf 3 0x2a43125d1464ca8a080)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab19 : GoodC 4058835037 := ⟨(.node 4935978571 (.node 4328487671 (.node 4278621847 (.node 4101492349 (.node 4085219953 (.node 4061837299 (.node 4059577351 (.leaf 2 0x2fc21c9900) (.leaf 3 0x127c289f81fcab40)) (.node 4082060347 (.leaf 3 0x9769ef2e30b48446c0e00) (.leaf 3 0x16cefa17c9b49b60cb100))) (.node 4091543551 (.node 4090773793 (.leaf 2 0x4aba94370ba4600) (.leaf 3 0x246ff140924188db5580)) (.node 4093140991 (.leaf 3 0x9d84124748f80566c0af80) (.leaf 3 0x92dff84881a4c9fa4c0499c0)))) (.node 4122495407 (.node 4107259969 (.node 4103744947 (.leaf 2 0xb2660211272500) (.leaf 3 0xbdff0161be32c9940)) (.node 4114907249 (.leaf 3 0x102a4a50b804e4a940) (.leaf 3 0x24925e541628c8710b940))) (.node 4260632449 (.node 4124561773 (.leaf 3 0x1d56c7832524b09c704e8cc0) (.leaf 3 0xcaf86914a589140)) (.node 4261412863 (.leaf 3 0x21a4f37c6a4d9e89e4863c0) (.leaf 3 0x48ba479721a9764605bc0))))) (.node 4311528961 (.node 4309629061 (.node 4294148101 (.node 4280724949 (.leaf 2 0x4942837740) (.leaf 3 0xc01178bb443b26715354c0)) (.node 4305427073 (.leaf 3 0x26cd242ffe6162ffe263605657c0) (.leaf 3 0x5bdc3f2c308ad4a0c0))) (.node 4310683603 (.node 4310171647 (.leaf 3 0x12544718504ebca140) (.leaf 3 0xbfff910aff149940)) (.node 4310939617 (.leaf 3 0x1fa844918038db5540) (.leaf 3 0x50cbe436cddcd89235580)))) (.node 4326849313 (.node 4314430069 (.node 4311736031 (.leaf 2 0xcafc68c0) (.leaf 3 0x2d53afeb250a0af424071c0)) (.node 4325888257 (.leaf 3 0x2d58815325445a029181b25bc0) (.leaf 3 0x5933e48024801d84a140))) (.node 4327729793 (.node 4327190499 (.leaf 3 0x74820446ca808940) (.leaf 3 0x6ab4170e103f809900)) (.node 4328388541 (.leaf 3 0x6ad8c1b2a953c8940) (.leaf 3 0x48b74f07daac10848840)))))) (.node 4762861471 (.node 4668799873 (.node 4588199101 (.node 4459317529 (.node 4425638389 (.leaf 2 0xd812f286f3580) (.leaf 3 0x1e6394f323c2c31335500)) (.node 4541373497 (.leaf 3 0x21c6012c57e71f0c080) (.leaf 3 0x3d542cfa90c004f896cd74440))) (.node 4649801089 (.node 4637641291 (.leaf 3 0x1d5313294a0ea2681306a0d00) (.leaf 3 0x209b8e34625e0b940)) (.node 4666608439 (.leaf 3 0xdb262e603b61e4a980) (.leaf 3 0x125a00903346e2c838164c80)))) (.node 4722693061 (.node 4686170161 (.node 4685000707 (.leaf 2 0x8ddd500c000) (.leaf 3 0x1254f1224e495f123f8a280)) (.node 4687802089 (.leaf 3 0x10fa44544f364dc9100) (.leaf 3 0xca1a49ae8762b2640))) (.node 4733235943 (.node 4730828251 (.leaf 3 0xd1abb6b8174334073fe330e944e4d40) (.leaf 3 0x3fb572808d008a100)) (.node 4742654857 (.leaf 3 0x1ab4418d3d51fb6700) (.leaf 3 0x42e6ea72de2889d7fa4c0c0))))) (.node 4816108027 (.node 4806541303 (.node 4771616191 (.node 4767843023 (.leaf 2 0x340568900894355c0) (.leaf 3 0xc940b4b045b398d6343400)) (.node 4772219317 (.leaf 3 0x20ebc7a4622340904500) (.leaf 3 0x4db7df2642fb85858164d00))) (.node 4813337831 (.node 4812960641 (.leaf 3 0x2ccad121b78798b9c0) (.leaf 3 0x116a1091618b89200)) (.node 4815185833 (.leaf 3 0x434222812a6b0a180) (.leaf 3 0x2228bc708c94967dca240)))) (.node 4898909623 (.node 4831801263 (.node 4830920671 (.leaf 2 0x1aecccb100) (.leaf 3 0x1059d8286ab16fdc99c0)) (.node 4898342047 (.leaf 3 0x24bf72a9268a7bc0c51a55540) (.leaf 3 0x35578d5c4c82dc48b00))) (.node 4927089961 (.node 4926104737 (.leaf 3 0x9d7032984db9079c0) (.leaf 3 0x6a88d932230b708a100)) (.node 4934290561 (.leaf 3 0xea941285533121705c0) (.leaf 3 0x6bc869aa328068aa00))))))) (.node 5231345551 (.node 5004035431 (.node 4973132891 (.node 4959336499 (.node 4936413373 (.node 4936188109 (.leaf 2 0x5c6c1035600) (.leaf 3 0xe378488c1e6490c0)) (.node 4946505601 (.leaf 3 0x2e89a997287b849880) (.leaf 3 0x1a36c91a3a4cf5bb54b800))) (.node 4960595041 (.node 4959900217 (.leaf 2 0x5cf049000) (.leaf 3 0x126b1b247c8e49140)) (.node 4965146623 (.leaf 3 0x6168d08ead15c58cb266acc0) (.leaf 3 0x105de2144861f09a00)))) (.node 4986772249 (.node 4983156511 (.node 4978786081 (.leaf 2 0x3b2dc0018a900) (.leaf 3 0x657f3d34b09a1124c0)) (.node 4985454259 (.leaf 3 0x400260ae6ac11d8984600) (.leaf 3 0x24b10a443e44a140))) (.node 4999211647 (.node 4993316863 (.leaf 3 0x20306ae5c368d60a900) (.leaf 3 0x153f0d232e608ba80)) (.node 5002487591 (.leaf 3 0x9912035dab8a0c0) (.leaf 3 0xcd028ba930926818734a800))))) (.node 5186766847 (.node 5170411681 (.node 5158043041 (.node 5151653041 (.leaf 2 0x141a00) (.leaf 3 0xdf0ea381f3970440)) (.node 5163437857 (.leaf 3 0x15a359eb70a12a4a64c4fc0) (.leaf 3 0x29ebe4962ee6809a40))) (.node 5177697713 (.node 5172581173 (.leaf 3 0xd568f0613743090c0) (.leaf 3 0x238d2658636424584fc0)) (.node 5177868287 (.leaf 3 0x73a7878ffff9145580) (.leaf 3 0x25dd7c52d573e20197c5540)))) (.node 5206694197 (.node 5190367681 (.node 5188695433 (.leaf 2 0x6268393356c0) (.leaf 3 0x3451829f28106867468d80)) (.node 5197036781 (.leaf 3 0x163c8005cb467c8880) (.leaf 3 0x31abbadbdb97287387900))) (.node 5217703913 (.node 5214314881 (.leaf 3 0x1f49a85c2c5ce272540) (.leaf 3 0x1109b41414f084044c0)) (.node 5231305749 (.leaf 3 0x127e2cd518bf650c646c0) (.leaf 3 0xb9fc649585d0fb5540)))))) (.node 5725569067 (.node 5497648297 (.node 5363270509 (.node 5361585043 (.node 5238095561 (.leaf 2 0x9fcdf0e0b9c0) (.leaf 3 0x16ac874bb38d863a4bc8d000)) (.node 5362293793 (.leaf 3 0x69b14826c6180) (.leaf 3 0x2a141a5da63ca1c0))) (.node 5374180771 (.node 5367379351 (.leaf 3 0x3a866e105880) (.leaf 3 0x101c592ed13dbc09335580)) (.node 5421924241 (.leaf 3 0x3d70e4b0cff93bcd280) (.leaf 3 0x48381bb1a04ba98039935480)))) (.node 5551358273 (.node 5500818559 (.node 5498823223 (.leaf 2 0x49a96272580) (.leaf 3 0xcefe1e5dfe98a0c0)) (.node 5511315307 (.leaf 3 0xbecc1cb3fd8f8c34580) (.leaf 3 0x225e8f160911160b900))) (.node 5560759591 (.node 5553362431 (.leaf 3 0x1448e6ef749399b43304573640) (.leaf 3 0xca9c68b0221b0cb080)) (.node 5724534271 (.leaf 3 0x4ae49368a6b1b018d8c0) (.leaf 3 0x6aba5b0498d9652400a040))))) (.node 6056748871 (.node 5986809823 (.node 5769609343 (.node 5726257153 (.leaf 2 0x92a9ac68c0) (.leaf 3 0x2d9b258fbc640dfb688ca80)) (.node 5970584113 (.leaf 3 0xb551dc8c3d38e4fe08a240) (.leaf 3 0x10b9b75dac245ced830c140))) (.node 6009437251 (.node 5997190631 (.leaf 3 0x3a191acb8d300ccb180) (.leaf 3 0x20ecec16059328830f65480)) (.node 6034905601 (.leaf 3 0x42dbfcb3231c4040) (.leaf 3 0xc9cff9307dd800a000)))) (.node 6105541003 (.node 6079613443 (.node 6060088717 (.leaf 2 0x2fb7549900) (.leaf 3 0xe28dcca42dabac79118c180)) (.node 6104232221 (.leaf 3 0x1c671848ae935fcc940) (.leaf 3 0x20898e12c4fc5334c0))) (.node 6120585503 (.node 6108479297 (.leaf 3 0x8fd7e26eb26bc036cab4480) (.leaf 3 0x1b60649c9802e1dcc180)) (.node 6126075821 (.leaf 3 0x5b3054c80a8b684c8b1c0) (.leaf 3 0x1ac52d7e98e8a33bda533440)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab20 : GoodC 6136907263 := ⟨(.node 7361807137 (.node 6580206793 (.node 6417797167 (.node 6375468961 (.node 6270894697 (.node 6137315291 (.node 6137301671 (.leaf 2 0x1249e3b3fc9a40) (.leaf 3 0x6b34666973c5840)) (.node 6140448669 (.leaf 3 0xda0a88344017fd0b140) (.leaf 3 0x8ce8fd51b071c240b8584d40))) (.node 6354077281 (.node 6344895763 (.leaf 2 0x8eab044c8c0) (.leaf 3 0x5774e2cb8ce60c934540)) (.node 6359993011 (.leaf 3 0x16ac0d8e216b558eb178b24500) (.leaf 3 0x177507e5cd52d09b397b5500)))) (.node 6408105007 (.node 6386876413 (.node 6386090677 (.leaf 2 0x2771192500) (.leaf 3 0xccd41c76f884a1c0)) (.node 6391074847 (.leaf 3 0x19a84fcd25bec93fe7760a5aa7bc0) (.leaf 3 0x7aafa31e12e21346c0c1c0))) (.node 6416989261 (.node 6413730703 (.leaf 3 0x461c0a9d9869c34a180) (.leaf 3 0xbb5388a181c28b200)) (.node 6417542017 (.leaf 3 0x14d5b729f4995eec7140) (.leaf 3 0x4d933573df4d224ba1ab702c601a4dc0))))) (.node 6442431487 (.node 6425661089 (.node 6418589473 (.node 6418315333 (.leaf 2 0x31fa07200) (.leaf 3 0xb57bf8968b747b80)) (.node 6421299361 (.leaf 3 0xf6b604c704feca880) (.leaf 3 0x2458005ba5e4a7d02232600))) (.node 6441353221 (.node 6440609921 (.leaf 3 0xd56ffe1c6bfa408c2c0) (.leaf 3 0x2bf36402746655e21475640)) (.node 6441639871 (.leaf 3 0x2d53c40024edff8f8568d40) (.leaf 3 0xd55ffa3480211f2600)))) (.node 6464199041 (.node 6450773633 (.node 6442432511 (.leaf 2 0x597ff1526c0) (.leaf 3 0x5aaed5c212e0a6ae07fe3f3640)) (.node 6458953601 (.leaf 3 0xa34f31717c3880) (.leaf 3 0x4de2e8b199887100))) (.node 6466396171 (.node 6465249251 (.leaf 3 0xa1c871482652876600) (.leaf 3 0x6ffd1e2f5844a100)) (.node 6491602749 (.leaf 3 0x7445a44ad190154449880) (.leaf 3 0x1a24cdc632e6aa1db07c4d940)))))) (.node 6910805443 (.node 6650299321 (.node 6618694729 (.node 6583893409 (.node 6581374711 (.leaf 2 0xaafc9270668f40) (.leaf 3 0x8a93d941f18249800)) (.node 6588189721 (.leaf 3 0x1d1ef996488ae5f49980) (.leaf 3 0x4a8dc5ed6332512850c0))) (.node 6638515663 (.node 6621793501 (.leaf 2 0x3e46d8a8c0) (.leaf 3 0x10980697e8867aee0b840)) (.node 6644760961 (.leaf 3 0x33e40c4b914607200) (.leaf 3 0x249a080b12b550f3854b0468e00)))) (.node 6670687201 (.node 6669425863 (.node 6652165273 (.leaf 2 0x1863e4a040) (.leaf 3 0x203dfd28d14f60428c080)) (.node 6669972853 (.leaf 3 0x5d85a93663107940) (.leaf 3 0xdcb7a4c15a34dc2224b6600))) (.node 6673085161 (.node 6672297271 (.leaf 3 0x4af8c9310d1622a124d80) (.leaf 3 0x94304356724f1e1214d5e40)) (.node 6682434607 (.leaf 3 0x8bf9cd2ad01946c5900) (.leaf 3 0x12483c98e1f2890c0))))) (.node 6999818113 (.node 6950572967 (.node 6921565177 (.node 6912160153 (.leaf 2 0x951af940568d80) (.leaf 3 0x14d5bfc3c1ad593f029bd0c0c0)) (.node 6937282441 (.leaf 3 0x62fcbd2c24fb74a100) (.leaf 3 0x248f345a79f454b080))) (.node 6965886847 (.node 6956138689 (.leaf 3 0x44a5742e2532a4a280) (.leaf 3 0x1202d89058b789040)) (.node 6978463231 (.leaf 3 0x1bba8999014f185444c0c0) (.leaf 3 0x344ff1d5a300b26b12631435500)))) (.node 7087700551 (.node 7026212849 (.node 7010407433 (.leaf 2 0xd3f54b800) (.leaf 3 0x29448ea778c698cd4aef74a74640)) (.node 7058366599 (.leaf 3 0x982a2f8c88427a4b140) (.leaf 3 0xf7cfc8b7aac1cb2acc900))) (.node 7099661791 (.node 7095302561 (.leaf 3 0x1ddd0a1692033869435480) (.leaf 3 0x744edf562807f0b0345ba66e40)) (.node 7347624833 (.leaf 3 0xf55d5102d7e728ce34500) (.leaf 3 0xd5f920a68398a74540))))))) (.node 8187218821 (.node 7981542061 (.node 7440687103 (.node 7419383227 (.node 7385981921 (.node 7371271507 (.leaf 2 0x1204ab9735480) (.leaf 3 0x4fb9fc8be6bb1dba1635540)) (.node 7404484389 (.leaf 3 0x2dac8dcc10b53d0b040) (.leaf 3 0x3a5a07e6b306c14bd4480))) (.node 7431371071 (.node 7420288987 (.leaf 2 0x156c749880) (.leaf 3 0x59816140858c098c0)) (.node 7437679471 (.leaf 3 0x6d48c49c92da511305640) (.leaf 3 0x49663c80a490004492d2480)))) (.node 7628997241 (.node 7448014019 (.node 7447607747 (.leaf 2 0xd28418ba40) (.leaf 3 0x1023474bff0240693b0a68802e6d00)) (.node 7475356289 (.leaf 3 0x4ea3189faa806ef94e5500) (.leaf 3 0x6f4902191c607600df4480))) (.node 7755741281 (.node 7735523639 (.leaf 3 0x121f6308d4955dfb90352400) (.leaf 3 0x156f32542f5d3ca880)) (.node 7847018327 (.leaf 3 0x1b4699dac78c8b43d0c0d040) (.leaf 3 0x5c53962ca65e7f00886e3480))))) (.node 8096269249 (.node 8038393819 (.node 8004714463 (.node 7982354971 (.leaf 2 0xcd1cade87940) (.leaf 3 0x21be805083cfaccc940)) (.node 8016245371 (.leaf 3 0x3451ece028d127ecb0a1c0) (.leaf 3 0x2129b683207f6c29ca880))) (.node 8057891131 (.node 8046267323 (.leaf 3 0x3745d1318b66c8b840) (.leaf 3 0x926761614e08d4b840)) (.node 8066747371 (.leaf 3 0x24f40542e6acce5c250164cc0) (.leaf 3 0x1d0f8933fda0a2a36680)))) (.node 8170488121 (.node 8123301889 (.node 8098325089 (.leaf 2 0x7723c4a544d40) (.leaf 3 0x237419a605f36032f2580)) (.node 8168935843 (.leaf 3 0x1a4d7f89235bcc9a40) (.leaf 3 0x55b575946526411168a140))) (.node 8182547209 (.node 8181517147 (.leaf 3 0xa8481118473130a6ae40) (.leaf 3 0x157ec026416d48a180)) (.node 8185988641 (.leaf 3 0x4276e0965682f09b00) (.leaf 3 0x14ade4be252d5ae7f8f35680)))))) (.node 8632924801 (.node 8522760703 (.node 8219600611 (.node 8203511101 (.node 8187265783 (.leaf 2 0x3343900) (.leaf 3 0x389ee050953ce7644c240)) (.node 8218746817 (.leaf 3 0x15cf6f265406748c180) (.leaf 3 0x4fa01d3649ff3ffc98c0))) (.node 8248950337 (.node 8242478089 (.leaf 3 0x65c80a2e1a480e952e124cc0) (.leaf 3 0x1d542c64b2c3087d0a180)) (.node 8251227903 (.leaf 3 0x688c15252a24f7d4a100) (.leaf 3 0x9f87031005e7424e900)))) (.node 8620318633 (.node 8580761863 (.node 8552960161 (.leaf 2 0x19a66d2a44c980) (.leaf 3 0x4a361b0b99e5ec0b280)) (.node 8588877823 (.leaf 3 0x15ff800135e76df8bb4580) (.leaf 3 0xa07ab261db90aa6463c0))) (.node 8623420919 (.node 8622352303 (.leaf 3 0x17a36f9c0133585780c0aca900) (.leaf 3 0xe3f7014058568f34a46940)) (.node 8624991901 (.leaf 3 0x6cd1b34099cd3bc92c0) (.leaf 3 0xcdd5c0a9c64ab4b000))))) (.node 9287579647 (.node 8655470591 (.node 8653328773 (.node 8648638351 (.leaf 2 0x6da0780c100) (.leaf 3 0x668bb1872b254fa6e8b280)) (.node 8655441923 (.leaf 3 0x85d6f2440be3ca100) (.leaf 3 0xb55c07a3d2ccbe00e45540))) (.node 9034344721 (.node 8911964449 (.leaf 3 0x35f11fc710ff800a82e6d80) (.leaf 3 0x137ac72b2486861ecd180)) (.node 9174793323 (.leaf 3 0x689b4745f11f19b4b8a3c69a35440) (.leaf 3 0x42bf1ad7f7d859b95580)))) (.node 9372342247 (.node 9305176063 (.node 9299602051 (.leaf 2 0x46ec840c140) (.leaf 3 0x124c54e31509d0f82ab65c0)) (.node 9333796279 (.leaf 3 0x16ad41aab09be19b5640) (.leaf 3 0x1b6754e3f4b101e4898d200))) (.node 9392334943 (.node 9375026491 (.leaf 3 0x2dabb0c924492862272480) (.leaf 3 0x354a2e509062b68cb34440)) (.node 9439757981 (.leaf 3 0x16fddea324724e0cc140) (.leaf 3 0x48ca2296a9bc9af4b840)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab21 : GoodC 9446539261 := ⟨(.node 11540610727 (.node 10316969161 (.node 9874224641 (.node 9662459647 (.node 9540369309 (.node 9466525183 (.node 9461694427 (.leaf 2 0x2ddb60260d4141f00) (.leaf 3 0xe1789148ac048b800)) (.node 9503522779 (.leaf 3 0x19a11b9a94cc9a14f0fa5500) (.leaf 3 0x213c3417132ee832a2e26540))) (.node 9625927447 (.node 9613317261 (.leaf 2 0xd17f0be62d2480) (.leaf 3 0x28151c25c51b0c040)) (.node 9628999943 (.leaf 3 0x4a8708257e702926c0) (.leaf 3 0x1303d800c8f332f85c204cdd00)))) (.node 9853304779 (.node 9796099801 (.node 9663600381 (.leaf 2 0xb5fc7900) (.leaf 3 0x37bbc808dc91c2008040)) (.node 9852925591 (.leaf 3 0x451e98668d595e754a345c0) (.leaf 3 0x22dd32724d6ec91a5600))) (.node 9870838149 (.node 9860825451 (.leaf 3 0x16690e0a493090b252440) (.leaf 3 0x3a2a7a8242f9a7c98965b3400)) (.node 9871854247 (.leaf 3 0x24488fcc2810d5acb0489900) (.leaf 3 0x133561216df078c0))))) (.node 9967534327 (.node 9920148151 (.node 9909122789 (.node 9892710697 (.leaf 2 0x6aadfb566633500) (.leaf 3 0x17cdf2b30325ac81c0)) (.node 9919309471 (.leaf 3 0x64497d98f5567d47280) (.leaf 3 0x4c89d0526c93f3ce1d6a0adc0))) (.node 9946247743 (.node 9925202099 (.leaf 3 0x1ad01e25f5480468dc0) (.leaf 3 0x30d7d8399153a7c9e4440)) (.node 9951663641 (.leaf 3 0x1f7e8e099147b45c0) (.leaf 3 0x6aa0c0e3e606cb345050b880)))) (.node 10002153391 (.node 9973984147 (.node 9968477359 (.leaf 2 0x28f412624c0) (.leaf 3 0x18ad39950931d62b2480)) (.node 9993794689 (.leaf 3 0x6466461c93039c8b35440) (.leaf 3 0x868ff8b0109c40b345c0))) (.node 10008070837 (.node 10004987903 (.leaf 3 0xdf1eb1592049cf0ab80) (.leaf 3 0x31760250afbf00a8c0)) (.node 10302496201 (.leaf 3 0xa5cfe24399a30fe6ca840) (.leaf 3 0x65a5d9970e5eb34b880)))))) (.node 10724582083 (.node 10422631321 (.node 10355736571 (.node 10352360741 (.node 10346948191 (.leaf 2 0x8bf5bfcc840) (.leaf 3 0x249cbb963546660c921a4ec0)) (.node 10355655099 (.leaf 3 0x355173ff957333365b8a8c0) (.leaf 3 0x11dc0d2056a23d24d40))) (.node 10394107501 (.node 10378594993 (.leaf 3 0x19a802f6058a4e74998096ad80) (.leaf 3 0x68cd44912147447880)) (.node 10400009401 (.leaf 3 0x11e80134135a89840) (.leaf 3 0x4cdc3c8158b8bcf2885e164d40)))) (.node 10462659731 (.node 10434139567 (.node 10428514291 (.leaf 2 0xe82a27bad8dca0c0) (.leaf 3 0x218fb5970430009880)) (.node 10440338701 (.leaf 3 0x785e826d116b924a180) (.leaf 3 0x6a9cf78251268c7f4cb4440))) (.node 10498995103 (.node 10475026981 (.leaf 3 0x1a8ea3dd589f8b75480) (.leaf 3 0x6383644211b48a800)) (.node 10500999449 (.leaf 3 0x10c2c4280b4e70a040) (.leaf 3 0xcd1426a42d8ab9652038d880))))) (.node 11001575413 (.node 10893324601 (.node 10748862031 (.node 10747590127 (.leaf 2 0x2d534ddce0c000) (.leaf 3 0x4ad66ca1d95509100)) (.node 10892626081 (.leaf 3 0x16aa1be80504841a59360b0668e57c0) (.leaf 3 0x6aa8698f1470c0))) (.node 10995296593 (.node 10978404949 (.leaf 3 0x21ee2c2a6a99e79390d8c0) (.leaf 3 0x1a66ec6cab304507bca1aa4fc0)) (.node 10999660543 (.leaf 3 0x48923c522439df4a080) (.leaf 3 0x1521ae54018b88a4600)))) (.node 11410323829 (.node 11119059703 (.node 11019953449 (.leaf 2 0x5b3085008880) (.leaf 3 0x418c0740d8d1b36cb080)) (.node 11128623607 (.leaf 3 0x2c98b02a7163544cae5cb040) (.leaf 3 0x369c8136af9a62b2440))) (.node 11451148801 (.node 11450450047 (.leaf 3 0xa450400683e061ca880) (.leaf 3 0xc98c094270058c0)) (.node 11500729981 (.leaf 3 0xbd0a50b344d6bc470d100) (.leaf 3 0x135be1ed19254f45352600))))))) (.node 12800190421 (.node 12252460993 (.node 12149254783 (.node 11989247167 (.node 11934007223 (.node 11931772971 (.leaf 2 0x9b462def01e4e940) (.leaf 3 0x3e8cafde8903a60195166c00)) (.node 11971871551 (.leaf 3 0x19b464b955acc92f7744b100) (.leaf 3 0xd5339c069707d6a12b24c0))) (.node 12077275153 (.node 12040835551 (.leaf 2 0x3546720090c0) (.leaf 3 0x90ad67cc86960ccb1c0)) (.node 12091095263 (.leaf 3 0x925bcd0a21501c0bccb800) (.leaf 3 0x4b8c2ce6477d2e10c980)))) (.node 12213624457 (.node 12208049443 (.node 12157248863 (.leaf 2 0x2d595e034a140) (.leaf 3 0x4fdd0034cd0f7d709575640)) (.node 12209087383 (.leaf 3 0x9265749943ca8b09880) (.leaf 3 0x1d52fe51c9818c0a0c0))) (.node 12233526241 (.node 12226851547 (.leaf 3 0x3d5a42fa8564b728c82b24c0) (.leaf 3 0x1d33882c113f6f5ca200)) (.node 12248939011 (.leaf 3 0x56cebc5cbeca332eb65c0) (.leaf 3 0x70ea065823f172500))))) (.node 12590724247 (.node 12273114729 (.node 12254745287 (.node 12253111477 (.leaf 2 0x1eccf81809b4540) (.leaf 3 0x298e1a524b369478c0)) (.node 12271322533 (.leaf 3 0x24dc389305a480fc0) (.leaf 3 0xda73f28d14eddc8a080))) (.node 12278398981 (.node 12274593587 (.leaf 3 0x40865330b72b2400) (.leaf 3 0x51370c521388040)) (.node 12280897337 (.leaf 3 0xdc501151ffbf49980) (.leaf 3 0x19fad999a75496bbad4d74500)))) (.node 12749341151 (.node 12717629759 (.node 12710153107 (.leaf 2 0x13926c20d840) (.leaf 3 0x3a2afce1011c582cb880)) (.node 12734818003 (.leaf 3 0x248465b82a07eb1a34a8c0) (.leaf 3 0x92f788102e3fe2b930568dc0))) (.node 12781881347 (.node 12772175263 (.leaf 3 0x2d545cc2440e0140a880) (.leaf 3 0x1f818f966895a56816a54c0)) (.node 12784238589 (.leaf 3 0xff1fc917d0070c0) (.leaf 3 0x4fa4e12c1680b44c040)))))) (.node 13149396991 (.node 12879905251 (.node 12835389817 (.node 12834039727 (.node 12819032791 (.leaf 2 0x61632d8c880) (.leaf 3 0x3caca249b0f0e4c100)) (.node 12834316927 (.leaf 3 0x6f581240fa46280) (.leaf 3 0x568e9dcc71dbef028365c0))) (.node 12842857801 (.node 12838666591 (.leaf 3 0x5e09bcb2dde289240) (.leaf 3 0xb65dcb20150649a6c4b380)) (.node 12851118337 (.leaf 3 0x6f660140bb4270b900) (.leaf 3 0x2576307e51089c0)))) (.node 12883310591 (.node 12882255877 (.node 12880634191 (.leaf 2 0x284b57affe1c0b6adc0) (.leaf 3 0x93ff1c41af68a280)) (.node 12882796543 (.leaf 3 0x87fe88f445c0149200) (.leaf 3 0x122d9fff266ad7c01aa6700))) (.node 12939198463 (.node 12901547261 (.leaf 3 0x45ff8edb36f5ffca980) (.leaf 3 0x48a9f2d806028999f8c8c0)) (.node 12981599011 (.leaf 3 0x6e26e0b7444865804d0c0) (.leaf 3 0x139ec6c4e22ad106b8a900))))) (.node 13275135817 (.node 13189630747 (.node 13165133791 (.node 13160412763 (.leaf 2 0x6a0060180480) (.leaf 3 0x3b12f056164dc6ed14b0c0)) (.node 13171733647 (.leaf 3 0x1a9a790b8b3c1490c0) (.leaf 3 0x2a90b010189224aee4a880))) (.node 13237065727 (.node 13234141363 (.leaf 3 0x18ef30c9a1be5b7cb8c0) (.leaf 3 0x41dbc12c31ce98a34440)) (.node 13274581129 (.leaf 3 0x1366ca0724b5aa7872a6cc940) (.leaf 3 0x568e6018200ce034242c9e40)))) (.node 13338897133 (.node 13296335233 (.node 13276574803 (.leaf 2 0x9280c16ca8c0) (.leaf 3 0xd112750c5483314bcca80)) (.node 13337294287 (.leaf 3 0x1e429e96181ea54b840) (.leaf 3 0x2843eca495e2582524c0))) (.node 13344595189 (.node 13341374401 (.leaf 3 0x29ab9ce3c24a5e94ca34500) (.leaf 3 0x6c95a4e6cc9936121548e00)) (.node 13348599577 (.leaf 3 0x62575151c86dc2a24c0) (.leaf 3 0x9a3500587421b6120c840)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab22 : GoodC 13805963263 := ⟨(.node 16374560767 (.node 14895286529 (.node 14160576511 (.node 14000780707 (.node 13859798681 (.node 13839579001 (.node 13821676801 (.leaf 2 0x56a537a95b5780) (.leaf 3 0x377b2766092b104a82c28493f80)) (.node 13844846809 (.leaf 3 0xf317091246134b0c0) (.leaf 3 0x73ff30a8dcce20b080))) (.node 13902036991 (.node 13862283727 (.leaf 2 0xb67c60a840) (.leaf 3 0x518fe5e2226a6a10c840)) (.node 13958533459 (.leaf 3 0x713cb0cc0477bbf4d280) (.leaf 3 0x23b37b434bb84634580)))) (.node 14049890747 (.node 14013404203 (.node 14004748031 (.leaf 2 0x21049ca080) (.leaf 3 0x196aca960324e54b940)) (.node 14041557979 (.leaf 3 0x644a60c015364983cb800) (.leaf 3 0x196dbcb8cfe648b180))) (.node 14099036191 (.node 14055831521 (.leaf 3 0x7404088875894b180) (.leaf 3 0x5224ec2c1a1c38a02e6d00)) (.node 14154510361 (.leaf 3 0x2f9d8098678c084d04480) (.leaf 3 0x1862e84b8f260c9100))))) (.node 14779397783 (.node 14696822527 (.node 14694149703 (.node 14199813491 (.leaf 2 0xc56b38c940) (.leaf 3 0x56700050e8856cdccd040)) (.node 14696725143 (.leaf 3 0x1164db21f20d158f6b0a080) (.leaf 3 0x850c6c2ac8ac08800))) (.node 14740680121 (.node 14724071191 (.leaf 3 0x86dd92044f6b93324c0) (.leaf 3 0x1aa22374918212d079c0)) (.node 14765017079 (.leaf 3 0xd51fd81866d258cbb4480) (.leaf 3 0x3441faa8aa2a75b1a00c080)))) (.node 14879255137 (.node 14859369607 (.node 14818679191 (.leaf 2 0x32236c92b4c800) (.leaf 3 0x2634885c11dea998354c0)) (.node 14864495981 (.leaf 3 0x797969227765c58164d80) (.leaf 3 0x156ac0461a95248980))) (.node 14892556807 (.node 14881014913 (.leaf 3 0x2ffe3453dee02036580) (.leaf 3 0x12454111630b6edf93a55c0)) (.node 14895117823 (.leaf 3 0x6b97c0a8f7fb890c0) (.leaf 3 0x106da90933d9088900)))))) (.node 16032433409 (.node 15485299057 (.node 15216699661 (.node 14898167743 (.node 14897076611 (.leaf 2 0xb9b3eb19ca200) (.leaf 3 0x2d56ea038a3933e200b7664fc0)) (.node 14938596289 (.leaf 3 0x5e328b2e517994265a25fc0) (.leaf 3 0x9ebbe1b1ccd1c26638c0c0))) (.node 15473554669 (.node 15258986881 (.leaf 3 0x492c4f640c0a79368b040) (.leaf 3 0x954f22157e6ed535d939f9b354c0)) (.node 15477983229 (.leaf 3 0x584b895cd6187eca040) (.leaf 3 0xc6c0a8f95c44b000)))) (.node 15965068927 (.node 15694036653 (.node 15507807703 (.leaf 2 0xd12ff3860c080) (.leaf 3 0x7664fa64426c567d60a8c0)) (.node 15912009727 (.leaf 3 0x8d1b1e59f84e38e0c0) (.leaf 3 0x23190a963545fa49c8d140))) (.node 16011638791 (.node 15984492247 (.leaf 3 0x80e4ac0c8f800741a4e80) (.leaf 3 0x6fcf1e5c000a9e4c940)) (.node 16024251301 (.leaf 3 0xc305b444f69b1535500) (.leaf 3 0xe882ac2c16342d0c9940))))) (.node 16200823687 (.node 16110758527 (.node 16083772183 (.node 16065947323 (.leaf 2 0x1d11b94c8a74540) (.leaf 3 0xbe17805cd512396f0c040)) (.node 16085919329 (.leaf 3 0x3efb31591ab6478880c0) (.leaf 3 0x114b88a1501dc9040))) (.node 16135815271 (.node 16121389033 (.leaf 3 0x35bd22e6329fd9735440) (.leaf 3 0x5a7e1a0bc92027ec0c040)) (.node 16138108927 (.leaf 3 0x16a0ce9c78285bcb70a080) (.leaf 3 0x23fbc2049f43c1340a6af40)))) (.node 16337949601 (.node 16238248321 (.node 16210324831 (.leaf 2 0x5c08a8a1c0) (.leaf 3 0x169fd02a0ddbd0a0c0)) (.node 16247719903 (.leaf 3 0x16ccb7fa2160a2fef4b940) (.leaf 3 0x4fceac4c9ab573b840cb4440))) (.node 16363112329 (.node 16339913059 (.leaf 3 0xd9acb30827380da5580) (.leaf 3 0x1482fc8cd9ad7cfca2c0)) (.node 16366174207 (.leaf 3 0x53fdb3228367380649535600) (.leaf 3 0x57ff87e4c7bc3012f26c0))))))) (.node 18784636201 (.node 17303577601 (.node 17112234889 (.node 16492728463 (.node 16438524793 (.node 16433995657 (.leaf 2 0x19ca9b8991b253c0) (.leaf 3 0x3a23cb478a84c8974b100)) (.node 16476040871 (.leaf 3 0x14d0b2264a498a34500) (.leaf 3 0x13ba9206053c034a880))) (.node 17043546271 (.node 16502439251 (.leaf 2 0x42ac634ba40) (.leaf 3 0xb01836213c16cd480c0)) (.node 17110049219 (.leaf 3 0x63711e3459b413536680) (.leaf 3 0xcd3f60c0540fbfc88c0)))) (.node 17243807809 (.node 17161914271 (.node 17122899841 (.leaf 2 0x124915b3e30b6740) (.leaf 3 0x229a7c1340a6adfe1c164c80)) (.node 17237513347 (.leaf 3 0xd515794e834b66f09c3531524cc0) (.leaf 3 0x8dbc64a8ff713292580))) (.node 17251958233 (.node 17247166141 (.leaf 3 0x8a9ebdbc511f3e04a880) (.leaf 3 0x214d5ba1407c2b46bf9684a840)) (.node 17297260207 (.leaf 3 0x117c8fcc1502950b100) (.leaf 3 0x49f55d8b978d47080))))) (.node 18593742721 (.node 17314034623 (.node 17309756417 (.node 17307394693 (.leaf 2 0x1c077fcb040) (.leaf 3 0x129f422a47fe8fb5540)) (.node 17310940663 (.leaf 3 0xd5fc71aa62a510a900) (.leaf 3 0x48923d9496047e989daa5fc0))) (.node 17901016213 (.node 17700498973 (.leaf 3 0x6a8df07a50cc06e314e980) (.leaf 3 0x3075c262a27288f5dcc840)) (.node 18411872247 (.leaf 3 0x9a538b66a2235788964e8c0) (.leaf 3 0x299a98b5e2c6aa845092c70204cdcc0)))) (.node 18742344169 (.node 18604048381 (.node 18599203201 (.leaf 2 0x109a1952f2400) (.leaf 3 0x227263d2be7b0a880)) (.node 18740113411 (.leaf 3 0x25a804d1a1417d0cb900) (.leaf 3 0x340e504b1ffe1810249c40))) (.node 18771210001 (.node 18743472331 (.leaf 3 0x5ffc68fbdbc282480) (.leaf 3 0x345675c6cb10c679a312440)) (.node 18774787111 (.leaf 3 0x32cd494355c52e8cb000) (.leaf 3 0x16c788a09b747040)))))) (.node 19705834081 (.node 19250218173 (.node 18933085813 (.node 18923388817 (.node 18808885299 (.leaf 2 0x4253481c0) (.leaf 3 0xd693a544eb2d4a99b44be0d980)) (.node 18933034027 (.leaf 3 0x244171e49502bb5bcb880) (.leaf 3 0x6a94a0e40502a40))) (.node 19076193463 (.node 19051380223 (.leaf 3 0x47c5141868a24528d0d9c0) (.leaf 3 0x4322260cb45fb0408b300)) (.node 19102206047 (.leaf 3 0xdc1a043024b4cc4c000) (.leaf 3 0x1a22318cd39c0be447880)))) (.node 19327297533 (.node 19264339711 (.node 19251854893 (.leaf 2 0x6a8fa72433480) (.leaf 3 0x34826c3831261b57095b54c0)) (.node 19324919613 (.leaf 3 0x2740092654b0a420cd200) (.leaf 3 0x17365f82b6ce9113096f5500))) (.node 19702133083 (.node 19591271299 (.leaf 3 0x3fc14ba80480c0) (.leaf 3 0x9278825ad52ff8aff14b5580)) (.node 19705607353 (.leaf 3 0x1fdaca5028a178a900) (.leaf 3 0x1aabfc490854cdff49200))))) (.node 19850068409 (.node 19742724787 (.node 19708359841 (.node 19706600377 (.leaf 2 0x1be8c120580) (.leaf 3 0x35592f0f9568b890109880)) (.node 19729743871 (.leaf 3 0xd1bbd860f7110881a4d80) (.leaf 3 0x1aaedf961e33f04b940))) (.node 19826696761 (.node 19785158227 (.leaf 3 0x27539816121e6b2b2480) (.leaf 3 0x4c111c5b225844ea4c880)) (.node 19838144071 (.leaf 3 0x660b2b713038aa34a040) (.leaf 3 0xbc8b3e5d22461a8ca800)))) (.node 19971885509 (.node 19864071859 (.node 19852822057 (.leaf 2 0x448b24a8c0) (.leaf 3 0xc4c01f250457eb3024c0)) (.node 19935714187 (.leaf 3 0xe18a73e363676e2b11b5580) (.leaf 3 0xf80ac3320bc8032c36640))) (.node 20005133647 (.node 19996584973 (.leaf 3 0x165c804cc8c8ae00b74400) (.leaf 3 0x2fc12858164dbfb909100)) (.node 20018796979 (.leaf 3 0x3444d3848b1466719312440) (.leaf 3 0x3227b7683c42ba18a0c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab23 : GoodC 20632242223 := ⟨(.node 25764487183 (.node 23868014493 (.node 21449191681 (.node 20813855033 (.node 20707211263 (.node 20682597863 (.node 20657537023 (.leaf 2 0x20dce5cb140) (.leaf 3 0x53e988588c31c0a8c0)) (.node 20694081421 (.leaf 3 0x1aaee86392e73d69917754c0) (.leaf 3 0x97564283097719735500))) (.node 20711473151 (.node 20708302163 (.leaf 2 0x91bb2994a1c0) (.leaf 3 0x1eaa43b88990f90bcb0c0)) (.node 20757346303 (.leaf 3 0xd58f251a27fb4304c980) (.leaf 3 0x2385fe460dac2edcc940)))) (.node 20870889343 (.node 20857721443 (.node 20844492673 (.leaf 2 0xd5cb8c10c74480) (.leaf 3 0x10b26c2d46b450dd12cb080)) (.node 20870697161 (.leaf 3 0x49d3da498c18db209000) (.leaf 3 0x1fd047b474de6c9080))) (.node 20963527117 (.node 20925218019 (.leaf 3 0x2d1311b4d49203cf50c200) (.leaf 3 0x42c99c012740ae25124d00)) (.node 21377872801 (.leaf 3 0x19a018ffcf360c8ff2d1b354c0) (.leaf 3 0xaa46f75038a1fc28b36124d00))))) (.node 22065097729 (.node 21988045441 (.node 21666999169 (.node 21493490647 (.leaf 2 0xd336d2d2680) (.leaf 3 0x29e0272870a82a142f2400)) (.node 21820228267 (.leaf 3 0x33fc57c4d8c8e3b51935580) (.leaf 3 0x30717470e493b6c6040))) (.node 22001971273 (.node 21992046463 (.leaf 3 0x92aa28d458459e54a880) (.leaf 3 0x3bb02140c78e04b8c0)) (.node 22003315903 (.leaf 3 0xd12fffa4a1733a491c0) (.leaf 3 0xc7870a2f2445caa28d340)))) (.node 22823385251 (.node 22238840549 (.node 22210740173 (.leaf 2 0x50ba587ce200) (.leaf 3 0x287908b9aa453801cc8c0)) (.node 22271364161 (.leaf 3 0x1fbead4bd19a350f48c080) (.leaf 3 0x7d2289a4159cc98f080))) (.node 23081073313 (.node 22904913931 (.leaf 3 0x64d630546ca93d8e08d900) (.leaf 3 0x744d4f9d73000b8b879b35580)) (.node 23855068969 (.leaf 3 0x1a9a67e592cdabca980) (.leaf 3 0x331fc0c257edf0b080)))))) (.node 25177344019 (.node 24467021251 (.node 24128319967 (.node 23943004873 (.node 23942744101 (.leaf 2 0x942880) (.leaf 3 0x354eafe090d966351c124c00)) (.node 23947610381 (.leaf 3 0x606880168d165770a0c0) (.leaf 3 0xd536652a4c08ed5b28d040))) (.node 24427248913 (.node 24167288071 (.leaf 3 0x8166420c0dcb4acb0c0) (.leaf 3 0x1226fbdfeb3621bc15a4e140)) (.node 24457355287 (.leaf 3 0xea9ea46f1635554dfecb140) (.leaf 3 0x5ab2166df9838251bd24d00)))) (.node 24545259521 (.node 24506199583 (.node 24484983169 (.leaf 2 0xd15c5a098c040) (.leaf 3 0x1bdf0ff2e2881b00c0408d1d00)) (.node 24543677449 (.leaf 3 0x4574892c0b9b2c415ca34540) (.leaf 3 0x21271f111d357ca0c0))) (.node 24560870403 (.node 24549254623 (.leaf 3 0x10db91009eae08b234b000) (.leaf 3 0x2879bab6fd22209d908c140)) (.node 24561794687 (.leaf 3 0x8d600940987f92b5500) (.leaf 3 0x69a93629c28ef0784e8d40))))) (.node 25564823617 (.node 25469640577 (.node 25431791923 (.node 25373599183 (.leaf 2 0xbd472cb080) (.leaf 3 0x267bf09cd49106ac4a34680)) (.node 25437879499 (.leaf 3 0x124c6cb51513cf189880) (.leaf 3 0x901038cc8696120b000))) (.node 25501843967 (.node 25485238081 (.leaf 3 0x45cd5da60b94c814255c0) (.leaf 3 0x11cc2259ab3199f18b5540)) (.node 25551649709 (.leaf 3 0x6e834464a2cf1289a85e8dc0) (.leaf 3 0x14870fe30a88a48280)))) (.node 25682774017 (.node 25670115613 (.node 25667055487 (.leaf 2 0x342f1f3cd800) (.leaf 3 0x19dde898d408d292580)) (.node 25682111011 (.leaf 3 0x1a4d4cfc21515ce15a3f1c13b4b100) (.leaf 3 0x9bf4327249faf20365c0))) (.node 25697972227 (.node 25685590657 (.leaf 3 0x6767c834e7140b0c0) (.leaf 3 0x4c55241a1c12272540)) (.node 25702498433 (.leaf 3 0x347c7939325623ca880) (.leaf 3 0x17df824c77ac28268266cc0))))))) (.node 27917207539 (.node 26553804961 (.node 25970776693 (.node 25860976121 (.node 25769730043 (.node 25766559743 (.leaf 2 0x7c1024a340) (.leaf 3 0xe893ff44010051f9a4fc0)) (.node 25793572769 (.leaf 3 0xaa3200786e01940) (.leaf 3 0xad1a2ab38161c24100b9c0))) (.node 25880075209 (.node 25865203711 (.leaf 2 0x1fe9c05b3440) (.leaf 3 0x502fc25855233323870c0c0)) (.node 25966215103 (.leaf 3 0xd517cdc62c53725979bb54c0) (.leaf 3 0x3a2305b9030fb292b5680)))) (.node 26444787283 (.node 26327552617 (.node 26305645321 (.leaf 2 0x92471a4b10e880) (.leaf 3 0x1636e802e3cf6380c100)) (.node 26352237481 (.leaf 3 0x17f7a254b09f60a880) (.leaf 3 0x5acbf60d34066d5fed4c900))) (.node 26538180121 (.node 26474651521 (.leaf 3 0x2f1e5de5c49bb78cc800) (.leaf 3 0xe50b9c468234691e57f2f2480)) (.node 26549227273 (.leaf 3 0x54f2224c1f989b56c0) (.leaf 3 0x447eac5452b5f0a840))))) (.node 27610240201 (.node 26679179353 (.node 26594926591 (.node 26592668803 (.leaf 2 0x925ce888840) (.leaf 3 0x700548841e68cb100)) (.node 26674575853 (.leaf 3 0x114a2cf8d490a19ca8c100) (.leaf 3 0xc084c8b12360734400))) (.node 26684157943 (.node 26682538291 (.leaf 3 0xd1b06c921a75ca080) (.leaf 3 0x15a3b223444dce4c268608e40)) (.node 26689190131 (.leaf 3 0x32d21d20a825e95cb180) (.leaf 3 0x1ed66ca34f124f3ecb100)))) (.node 27721467841 (.node 27682326271 (.node 27648509953 (.leaf 2 0x10ae13ae90b9c0) (.leaf 3 0x6b79fec645fffc8840)) (.node 27689667211 (.leaf 3 0x5658b4b1fa7cb4b34540) (.leaf 3 0x324c9971879af8ba00))) (.node 27825355237 (.node 27800671741 (.leaf 3 0x28f2f25991b83321635440) (.leaf 3 0x2d539c8b04cc720b800)) (.node 27900455329 (.leaf 3 0x52a5bc188008d344474dc30d000) (.leaf 3 0x96cd7d855a24be5a1985b25bc0)))))) (.node 29698734907 (.node 28317824617 (.node 28026232831 (.node 28004946103 (.node 27917287411 (.leaf 2 0x3cfd879c0) (.leaf 3 0x18850f36274ce7936a65c0)) (.node 28022811661 (.leaf 3 0x10c1ade30215a3297b5580) (.leaf 3 0xaba1b254112180a800))) (.node 28113374199 (.node 28045160203 (.leaf 3 0x506408f44b5dff1312500) (.leaf 3 0x4c7bd450b8285cc98d100)) (.node 28290070423 (.leaf 3 0x4470a01806c400dcd880) (.leaf 3 0xd434d44c5aaa0a6f54c840)))) (.node 29390052281 (.node 28381080641 (.node 28345111303 (.leaf 2 0x1a7cac9735680) (.leaf 3 0xf6c63c0aee578c9c0)) (.node 28394078731 (.leaf 3 0x142a6a662d5afa42473480) (.leaf 3 0xcd3d7de2f83c11b5241705480))) (.node 29640913157 (.node 29555588609 (.leaf 3 0x7a444a4d967effcb200) (.leaf 3 0x1233cc15266dddd1af5600)) (.node 29682292699 (.leaf 3 0x70e5732642af6f48c840) (.leaf 3 0xde65dcb8f1760cb34440))))) (.node 29841464789 (.node 29757330569 (.node 29725569343 (.node 29718739213 (.leaf 2 0x1d96f2f320c280) (.leaf 3 0x10f3d79608d1d52e0596b5500)) (.node 29728999493 (.leaf 3 0xb91404d1de288aa40) (.leaf 3 0xf7fa605c2602b7cc900))) (.node 29790487813 (.node 29762546129 (.leaf 3 0xd92b3e582244f4a8c0) (.leaf 3 0xa320da5830cb8c0c900)) (.node 29791258661 (.leaf 3 0xb26b77d101ba0c7900) (.leaf 3 0xf882c458074f6ca800)))) (.node 30517841209 (.node 30432454561 (.node 29872541653 (.leaf 2 0x923799750ca00) (.leaf 3 0xd52b2ca2107649c66054bb40)) (.node 30433405507 (.leaf 3 0x94ec9306d907b4480) (.leaf 3 0x4a4b14c818c73d3124c0))) (.node 30955945037 (.node 30813683953 (.leaf 3 0x6a9afa11860d54b4a0550e040) (.leaf 3 0x66ab5635961fe7fed4d900)) (.node 31387646593 (.leaf 3 0x3659e09340c33bd0c000) (.leaf 3 0x504e91e88a406c98c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab24 : GoodC 31388072321 := ⟨(.node 39483337253 (.node 34489320601 (.node 32424591361 (.node 32155007329 (.node 31926281857 (.node 31838587681 (.node 31820604289 (.leaf 2 0x9233813f40e900) (.leaf 3 0x365d459403125e837fcb040)) (.node 31924292041 (.leaf 3 0x2d58d286447c4b08980) (.leaf 3 0x12429063e4a6ce5f2a36580))) (.node 31966552063 (.node 31930096423 (.leaf 2 0x1a732fcb080) (.leaf 3 0x205853234d1543ac8140)) (.node 32064753673 (.leaf 3 0x1a70f046419d1fdc6853c0) (.leaf 3 0x4df32166c338aa4a8c0)))) (.node 32275185181 (.node 32185323743 (.node 32169266807 (.leaf 2 0x620dd3cc344c0) (.leaf 3 0x344bfc2f4b0fea389080)) (.node 32255902219 (.leaf 3 0x1596330645ae2e78c840) (.leaf 3 0x490871ee54217944cc9c0))) (.node 32347822457 (.node 32276217823 (.leaf 3 0xa7c4490ec1da4c164cc0) (.leaf 3 0xfaf862cd1187880b0c0)) (.node 32389564591 (.leaf 3 0xb168da5c38e738cc840) (.leaf 3 0x5aada3d658c8913e1bca0c0))))) (.node 32827350379 (.node 32726209051 (.node 32493269023 (.node 32438699179 (.leaf 2 0x5e1cccaa6b6653c0) (.leaf 3 0xbef810307215d6b352580)) (.node 32675883619 (.leaf 3 0x4ffe1c558902c8e0c0) (.leaf 3 0x131c2695b573aaa38b180))) (.node 32744048257 (.node 32731967617 (.leaf 3 0x6a916ea41a39ffdf8ab4680) (.leaf 3 0x11edf1059a8009b80)) (.node 32748875227 (.leaf 3 0x3afef8a2781704b240) (.leaf 3 0x38d2c69a6705112354c0)))) (.node 34245749413 (.node 32998888081 (.node 32829959089 (.leaf 2 0x344404994b180) (.leaf 3 0x146b9c137d109d105cc1c0)) (.node 34224469651 (.leaf 3 0x2f77d197354488d8fac7c164c80) (.leaf 3 0x354cfa50b300358af0c100))) (.node 34355273761 (.node 34323828607 (.leaf 3 0xa536509364350c80c0) (.leaf 3 0x932fff267349578583124c0)) (.node 34481101891 (.leaf 3 0x26b4d71768a64691c8db00) (.leaf 3 0x840d42c49512c2d2480)))))) (.node 37213950337 (.node 34628107231 (.node 34611328529 (.node 34508427553 (.node 34494316501 (.leaf 2 0x24a016ed0bb5a4f00) (.leaf 3 0x35482101a5c285000a8c0)) (.node 34515451903 (.leaf 3 0x9247118940c0d2a8b880) (.leaf 3 0x335a013195dfc84d900))) (.node 34621882363 (.node 34617606537 (.leaf 2 0x6aabd1208b840) (.leaf 3 0x2585dd2a257f1c0aead80)) (.node 34623770581 (.leaf 3 0x5a0861423f0609900) (.leaf 3 0x222a6adb262d17162d2480)))) (.node 36062751017 (.node 35658376321 (.node 35368490947 (.leaf 2 0x141081105500) (.leaf 3 0x4896d9ae8a707e00898c880)) (.node 35713295209 (.leaf 3 0x289cf58d239bc7240) (.leaf 3 0x2e4731e6838f0f11835480))) (.node 37107920767 (.node 36817001883 (.leaf 3 0xe88a13bea6065edeb6c7a3480) (.leaf 3 0x20d2c170e8c3c6645f3480)) (.node 37198354849 (.leaf 3 0xb26e86e0006814d5b0401b2540) (.leaf 3 0x61421e11600bc8200))))) (.node 38196123937 (.node 37617759721 (.node 37473436579 (.node 37332942847 (.leaf 2 0x5c5e79d9b35500) (.leaf 3 0x244616a44c7cd104a900)) (.node 37491239083 (.leaf 3 0xa1b6c42e45f5ce8c040) (.leaf 3 0x231cbe0342e22e90c180))) (.node 37786936951 (.node 37783932499 (.leaf 3 0x249ab8e7e3210d81684e0c0) (.leaf 3 0x7061190f8cf2d2400)) (.node 37866171517 (.leaf 3 0xc0a51bd0bb1b0400) (.leaf 3 0x4bd41ecd0f0f27e63924c0)))) (.node 39406554073 (.node 38515999773 (.node 38498997637 (.leaf 2 0x493ea187ace100) (.leaf 3 0x11fa6269809abf89840)) (.node 39191276911 (.leaf 3 0x2d540386a303c0e117e91b4568d00) (.leaf 3 0x4727921fa64520d880))) (.node 39413564587 (.node 39411459001 (.leaf 3 0x688ca4892b560c5450b000) (.leaf 3 0x172d83c6b77c140400)) (.node 39417020287 (.leaf 3 0xc8ef89a1976a8b040) (.leaf 3 0x4033e9301436d41352700))))))) (.node 42880728673 (.node 41264086729 (.node 39869087707 (.node 39704733773 (.node 39555807673 (.node 39488210607 (.leaf 2 0x6a8890f68b8c0) (.leaf 3 0x158fc9a9a1849154633480)) (.node 39678619573 (.leaf 3 0x131e7f16062b507cd840) (.leaf 3 0x35538fc04cfa5018a840))) (.node 39728133691 (.node 39723294757 (.leaf 2 0x3bc808a745c0) (.leaf 3 0xa27f8fb56383b49100)) (.node 39806204929 (.leaf 3 0x3406e13109f268cda00) (.leaf 3 0x2b85bca8b0fc6a0d040)))) (.node 39993693097 (.node 39912188383 (.node 39874003891 (.leaf 2 0x2f85fca800) (.leaf 3 0x92c70ee8aa10c898b040)) (.node 39943619069 (.leaf 3 0x8f2452191e3d944bb44c0) (.leaf 3 0x126158c1a116cc04b840))) (.node 40038711303 (.node 40023797761 (.leaf 3 0x253c8659a2e9f4ad4c9aa4fc0) (.leaf 3 0x2346544c0c499212480)) (.node 41217273733 (.leaf 3 0x24c5ffccda7dd52bfce473480) (.leaf 3 0x7e79b0a580bb9078c940))))) (.node 41514696691 (.node 41417889789 (.node 41363268967 (.node 41288105983 (.leaf 2 0x66c5040) (.leaf 3 0x20b3260cdaa736ecb8c980)) (.node 41414110657 (.leaf 3 0x19a39c1fc89711b3fa0b840) (.leaf 3 0xcd8b1613b4889800))) (.node 41470013577 (.node 41422864827 (.leaf 3 0x15f8dca0b6b22cb100) (.leaf 3 0x180592a7c688940)) (.node 41509563463 (.leaf 3 0xe501df99b55005e9135440) (.leaf 3 0x284ac921961770b880)))) (.node 41741777281 (.node 41694094081 (.node 41576065177 (.leaf 2 0x15f928c344c0) (.leaf 3 0x6d927eb42dd1379a0d907e8c840)) (.node 41715442873 (.leaf 3 0x5aad3c4082ed1086a0e0c080) (.leaf 3 0x4cc17a584883380c880))) (.node 41850765311 (.node 41844892883 (.leaf 3 0x3455133b346c407a998c940) (.leaf 3 0x1aaa4dd314020c6bcb940)) (.node 41904687049 (.leaf 3 0x68959e70985d3e214d0c0) (.leaf 3 0x3297a12c6a9ca53c0d9e35480)))))) (.node 47977593343 (.node 44424496387 (.node 43984009291 (.node 43359728581 (.node 42942291967 (.leaf 2 0x618985cc880) (.leaf 3 0x67f24810e81bb8490d100)) (.node 43640463553 (.leaf 3 0x91204e2c307448d93854b800) (.leaf 3 0x407e07a6e4900f80f83ab6600))) (.node 44063883551 (.node 44001013813 (.leaf 3 0x1084e2260b450e4c34480) (.leaf 3 0x1bdd75f9a028fb58b840)) (.node 44423246143 (.leaf 3 0x547e44c11f6dc4c840) (.leaf 3 0x259128ab5a0c78c0)))) (.node 47700096859 (.node 45634937419 (.node 44498060293 (.leaf 2 0x46ff47cd0c0) (.leaf 3 0x1637ab7b1e12a7d9532b6740)) (.node 45974514727 (.leaf 3 0x30c5e2ca70258b5d4c840) (.leaf 3 0x1b6565594fa1d781a7392480))) (.node 47885426011 (.node 47736029181 (.leaf 3 0x2d21552c06d94a8c0c0) (.leaf 3 0x5cc7fc0d041d3d48d080)) (.node 47894434331 (.leaf 3 0x5ae980a8d9525e88080) (.leaf 3 0x7aa927818aa096a079975480))))) (.node 49015045657 (.node 48842801023 (.node 48357706921 (.node 48073950849 (.leaf 2 0x58bdf4c0c0) (.leaf 3 0x85933993dc13458ad72fce080)) (.node 48544552927 (.leaf 3 0x49243592b1b0c449d8b840) (.leaf 3 0x307b7411c09d495f8d900))) (.node 48935671747 (.node 48910727167 (.leaf 3 0x18c233e64215d744c980) (.leaf 3 0x2714298c9f9905cb1c0)) (.node 48995662979 (.leaf 3 0x11a37db7c22646dc788800) (.leaf 3 0x35540d8bc5ed54b1ec04c180)))) (.node 50759456281 (.node 49115661823 (.node 49095267647 (.leaf 2 0x299003ccd8c0) (.leaf 3 0x2813449d527cb040)) (.node 50751197473 (.leaf 3 0x4a6c6b443c23ca14f140) (.leaf 3 0x62d8e65a49364ff0b940))) (.node 50882674627 (.node 50832618247 (.leaf 3 0x1bdbf718927cc4840) (.leaf 3 0xa5ac4b10e6cf0cd040)) (.node 50970102523 (.leaf 3 0x22d594e34168b6d0352540) (.leaf 3 0xa5516bd3c46c33ff804c800)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab25 : GoodC 51094359361 := ⟨(.node 63860275711 (.node 55379492863 (.node 52639944193 (.node 51395453023 (.node 51341952481 (.node 51120301303 (.node 51102996341 (.leaf 2 0x63e57ca0c0) (.leaf 3 0x6a96fa7c864c18abca4f3400)) (.node 51334110973 (.leaf 3 0x5dfa00f385fc3610c040) (.leaf 3 0x3453d9cbf49329e7075cab40))) (.node 51364466977 (.node 51342344191 (.leaf 2 0x9a05c8840) (.leaf 3 0x14f9ddb18057bf801105600)) (.node 51370639843 (.leaf 3 0x71eff26138300a000) (.leaf 3 0x126630d24c3035294a5580)))) (.node 51533242351 (.node 51404997367 (.node 51398394433 (.leaf 2 0x156c5c8b0c0) (.leaf 3 0x928b20812e65fb7ca140)) (.node 51530022939 (.leaf 3 0x3aa548d9d2e4c138861b35500) (.leaf 3 0x6f004940fff47880))) (.node 51662135153 (.node 51539607551 (.leaf 3 0x18b5f04d0d74f02f2700) (.leaf 3 0x2320ac86838bcf84cb00)) (.node 51932674971 (.leaf 3 0x334e1bfe219203aa9e4d800) (.leaf 3 0x688a1bddd91e10f929255480))))) (.node 53350148611 (.node 53072939809 (.node 52941799501 (.node 52653711049 (.leaf 2 0x1712690a940) (.leaf 3 0x496d98752343658531170d0c0)) (.node 52965883261 (.leaf 3 0x17811b6ab64bf64b8c0) (.leaf 3 0x3089e763420869ba1b054c0))) (.node 53107076731 (.node 53099917753 (.leaf 3 0x29a3c9ccae829bcb1c0) (.leaf 3 0xadc6055a225931d2edba67c0)) (.node 53180113831 (.leaf 3 0x10c40cf068649f3ca880) (.leaf 3 0x4b3e90a6e489fabb4b840)))) (.node 53375324617 (.node 53358655873 (.node 53355321391 (.leaf 2 0x150d5c3b5b71635540) (.leaf 3 0xc823516b5623607080)) (.node 53361801217 (.leaf 3 0x16d54c519ffc6840) (.leaf 3 0x32c3b64c1626730b040))) (.node 55293074593 (.node 53394379597 (.leaf 3 0x1c03924b99d456cb000) (.leaf 3 0xbad4fa7356a9dad7f6f8f840)) (.node 55358308321 (.leaf 3 0x46918e6d1381a40a0abcbb00) (.leaf 3 0x92540366981418f3cb900)))))) (.node 56705235553 (.node 55967437121 (.node 55616995327 (.node 55398367219 (.node 55388221837 (.leaf 2 0x9cacf8aa00) (.leaf 3 0x2164d1f42ce5085a18254c0)) (.node 55490701121 (.leaf 3 0x35da88b146580c4d34540) (.leaf 3 0xd24c129360cffbdcc080))) (.node 55800579721 (.node 55790786563 (.leaf 3 0x9788d3cc82a34eeab1372500) (.leaf 3 0x2665d3cb1f2fc75aa57c0)) (.node 55824349183 (.leaf 3 0x1aff7f1326ac893ac9940) (.leaf 3 0x2c4a004b8a66ffcb100)))) (.node 56052568403 (.node 56026371883 (.node 56003002149 (.leaf 2 0x1a21b54890c840) (.leaf 3 0x13fa6c2a6e7f1b4c34400)) (.node 56042215021 (.leaf 3 0x18e2dd2c37f8e84c34540) (.leaf 3 0x7433f82ed11a00d02d2440))) (.node 56226746753 (.node 56204438621 (.leaf 3 0x3c14498165e4b28df44c0) (.leaf 3 0xb3f80058a40664cc9c0)) (.node 56503428197 (.leaf 3 0x9b329fc5426817a347d4be30e0c0) (.leaf 3 0xd55bbdd24208747c0e000))))) (.node 59754434497 (.node 59194022263 (.node 58973126273 (.node 56790656017 (.leaf 2 0x2ad381cc100) (.leaf 3 0x1c724849b0ecbe34d8f800)) (.node 59060406263 (.leaf 3 0xadd994296f3f7cd800) (.leaf 3 0x7abd8806e49398a433400))) (.node 59455137673 (.node 59436867583 (.leaf 3 0x315e0ea1b3f30584b900) (.leaf 3 0x83e802a7538808c080)) (.node 59580471259 (.leaf 3 0x36cf5a4804b9765b670d140) (.leaf 3 0x23171be605c723272440)))) (.node 61892668351 (.node 60883604659 (.node 59843792383 (.leaf 2 0xef6078b040) (.leaf 3 0x6c47f1c8e09dac1b44f0c0)) (.node 61496950111 (.leaf 3 0x2c992db9c5cded935fddb9680eb408c40) (.leaf 3 0x3afe7b2e169b12cc1c0))) (.node 63648038653 (.node 62764225921 (.leaf 3 0xbec24d2745546544b0c24540) (.leaf 3 0x1a25a77088a9582090f040)) (.node 63852465421 (.leaf 3 0x3ff72207e7a930e180) (.leaf 3 0x80b275cef0f1b6347900))))))) (.node 74215841533 (.node 68182084489 (.node 65359324993 (.node 64540615807 (.node 64133618403 (.node 64037227399 (.leaf 2 0x4153e930e140) (.leaf 3 0x58a32e43428be860c34480)) (.node 64375750403 (.leaf 3 0x142072c341373cb9ce74400) (.leaf 3 0x80c8c4d0a50199e6f3540))) (.node 64551202453 (.node 64543445767 (.leaf 2 0x44d734a8c0) (.leaf 3 0x4d16b26aa6a4c9735580)) (.node 64953253507 (.leaf 3 0x5d0e0a06c23fff940e940) (.leaf 3 0x43c7465c3f2556cc880)))) (.node 65497620481 (.node 65459872033 (.node 65452707937 (.leaf 2 0x2c9a3216184d980) (.leaf 3 0x3528a2591cf172500)) (.node 65488065283 (.leaf 3 0x15ff84058786108940) (.leaf 3 0x1b700099aa7769f8a840))) (.node 65719905409 (.node 65619357409 (.leaf 3 0x2549edb95c6d22b764488c0) (.leaf 3 0xd439dec6cc14ebd18354c0)) (.node 65904155293 (.leaf 3 0x9246857a736217d494c0468c80) (.leaf 3 0x1f59308d02a12200d040))))) (.node 69030706309 (.node 68953802881 (.node 68646094903 (.node 68423909761 (.leaf 2 0x3368a670e380) (.leaf 3 0x41a4ee1651e5c14ed2f0ca4440)) (.node 68710170691 (.leaf 3 0xd7fa16668efad8ca8c0) (.leaf 3 0xa7ffff2236641ffdf3136700))) (.node 68983175137 (.node 68978965537 (.leaf 3 0xaa6786590a84000c840) (.leaf 3 0x22e1aa504007794255c0)) (.node 68991451093 (.leaf 3 0xfba6f8b3b88040b100) (.leaf 3 0xfb2e41223b0d504ca40)))) (.node 69246779009 (.node 69222246521 (.node 69187992259 (.leaf 2 0x6888094232440) (.leaf 3 0x17f01843245e66ca0c0)) (.node 69239434241 (.leaf 3 0x6aafff7920feafd0b840) (.leaf 3 0x9220101ca91377a8b0c0))) (.node 72167657549 (.node 71359631029 (.leaf 3 0xa78d63b1d2c387dd8cf840) (.leaf 3 0x526b590386ab087ff58d900)) (.node 73398346653 (.leaf 3 0xcd0cfce2313c075fa029bf5540) (.leaf 3 0xe4d01f027301c202ecce080)))))) (.node 78823311751 (.node 75732352987 (.node 74979873193 (.node 74656763017 (.node 74300637181 (.leaf 2 0x1842049940) (.leaf 3 0x14a9a1a9a00d87f18d980)) (.node 74959898113 (.leaf 3 0x506485d442e1029930c000) (.leaf 3 0x165102659e1200c040))) (.node 75571737541 (.node 75026446723 (.leaf 3 0x16fa7819284ce116b5500) (.leaf 3 0x5d9e414643c453d6ce880)) (.node 75731087779 (.leaf 3 0x71eac766cfeff40a800) (.leaf 3 0x62dbe4861f330a840)))) (.node 77010346839 (.node 76404012031 (.node 76285590141 (.leaf 2 0x49df20168d800) (.leaf 3 0x10fae211a30baccb0d840)) (.node 76997160217 (.leaf 3 0x747405f9d115d508b8c0) (.leaf 3 0xcd2764ce2caa71d0a100))) (.node 78382479361 (.node 77309190141 (.leaf 3 0x1399e299c10a8c848d840) (.leaf 3 0x368c5f16355fe50ad94f0c0)) (.node 78677228893 (.leaf 3 0x3769088382ab2c8200) (.leaf 3 0x4c40e830d14038894ce34500))))) (.node 79747722709 (.node 79354451551 (.node 78832984063 (.node 78824304763 (.leaf 2 0x47ff48080) (.leaf 3 0x4934883245023cfcc140)) (.node 78946485797 (.leaf 3 0xf68d215b55407bf95b5680) (.leaf 3 0x688ef828c0dd2a9918e6cc8c0))) (.node 79456667611 (.node 79400001099 (.leaf 3 0x4114e096084d7acb800) (.leaf 3 0x24993fc289a46de270b840)) (.node 79569981943 (.leaf 3 0x1a2e625c48c2b4888c0) (.leaf 3 0x181be49008be49244c0)))) (.node 80077550143 (.node 79770549193 (.node 79756668421 (.leaf 2 0x68c786220b8c0) (.leaf 3 0x4adbb130013c40a100)) (.node 79990214387 (.leaf 3 0x66ab41bf707042b11a0c940) (.leaf 3 0xc8f86f0d0dd9bf54d74480))) (.node 82574477473 (.node 82434545803 (.leaf 3 0x8c25d6387a48bfb6a1ccfb44c0) (.leaf 3 0x3651991803c84839ab5580)) (.node 82775536537 (.leaf 3 0x1662fa41a92141a90a800) (.leaf 3 0xe6e66cb0ec79260d080)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab26 : GoodC 82845655583 := ⟨(.node 106719056767 (.node 97991511713 (.node 88967055883 (.node 84339393959 (.node 83429064703 (.node 83030703031 (.node 82940013971 (.leaf 2 0x83c408900) (.leaf 3 0x3ca89ccf8a61731a05e8ee5498f4d0c0)) (.node 83377952863 (.leaf 3 0x334c2f915a1d0cef6296086ad40) (.leaf 3 0x4e273ccd492354f80c040))) (.node 83483503009 (.node 83431522291 (.leaf 2 0x1792cca880) (.leaf 3 0x10b26c6a06962afd38d0c0)) (.node 83690184881 (.leaf 3 0x5b24fdfcedc138d1685c48080) (.leaf 3 0x1093a8d238132efc4c040)))) (.node 87832249909 (.node 85990896247 (.node 85796618143 (.leaf 2 0x2bc51718f880) (.leaf 3 0xc2860587746cd840)) (.node 87259486009 (.leaf 3 0x3a82a60ca10b6e444f1c0) (.leaf 3 0x10bcad253c1515421725440))) (.node 88008388393 (.node 87997267843 (.leaf 3 0x59324228d1709267b87fbb372440) (.leaf 3 0x18c90f380e878c0)) (.node 88013097631 (.leaf 3 0x344c7da2c5c8404940) (.leaf 3 0x208d02d8f056a6c9344c0))))) (.node 95826529591 (.node 92324838049 (.node 91619546497 (.node 91608668149 (.leaf 2 0x4df245234b65c0) (.leaf 3 0x4e6e13a54d4ca89100)) (.node 92313397303 (.leaf 3 0x1afe78173a33d514a0c0) (.leaf 3 0xcd1c7fff222493094c180))) (.node 95420107801 (.node 92341796821 (.leaf 3 0x5ab0cadea98689980b14bb4580) (.leaf 3 0x6be4138900b7a86a5600)) (.node 95770982003 (.leaf 3 0x124c7400899d0c62c991a35480) (.leaf 3 0x3441686f48d033f758b080)))) (.node 97664379961 (.node 96574865287 (.node 96194220961 (.leaf 2 0x226af604db4440) (.leaf 3 0x451ab2f46da2217dd4c8e84440)) (.node 96961419361 (.leaf 3 0x344042fc6f9d133eeef4d940) (.leaf 3 0x22e16ea6442e160ece840))) (.node 97871581231 (.node 97735391993 (.leaf 3 0x18d8fd5320a6add163c0b000) (.leaf 3 0xc9955f9a21773dd0df4440)) (.node 97941317923 (.leaf 3 0x696c57cd05f2870c0) (.leaf 3 0x247795a680abc6840)))))) (.node 102730016707 (.node 101994534643 (.node 100719333613 (.node 98178658367 (.node 98019687943 (.leaf 2 0x4ffc980c840) (.leaf 3 0xa5638751c35440acecb34600)) (.node 98196651983 (.leaf 3 0xa200dda78cf4468107000) (.leaf 3 0x2f50202c1d317f4673680))) (.node 101765144137 (.node 101514393823 (.leaf 3 0x209ee43368c9e88e38cf180) (.leaf 3 0x13c2b31fa2cd22ea6e676f8e0c0)) (.node 101882464129 (.leaf 3 0x223a8f4584b09cd840) (.leaf 3 0x5b71a4340863b64c345c0)))) (.node 102668213761 (.node 102234361573 (.node 102177540097 (.leaf 2 0x2d5c1499c0) (.leaf 3 0x7e8344c6cdfa81835440)) (.node 102529240063 (.leaf 3 0x16c8dd51a047e3338d8c0) (.leaf 3 0x3b3688136377fa94c0c0))) (.node 102683773891 (.node 102680748031 (.leaf 3 0x2f9ba9841c9d51605540) (.leaf 3 0xa566362cbb0008340)) (.node 102693137143 (.leaf 3 0x310f76547978242e365c0) (.leaf 3 0xb6603cc608d1229d0934640))))) (.node 103865641601 (.node 103058112511 (.node 102797083009 (.node 102742950529 (.leaf 2 0xe60b078c000) (.leaf 3 0x5aafc2ad9c5fabca344c0)) (.node 103057326241 (.leaf 3 0x33f7f22d12790304c040) (.leaf 3 0xd187fe8f35002232580))) (.node 103078920187 (.node 103066238971 (.leaf 3 0x23fb84501800322e0a0668e57c0) (.leaf 3 0x3aa4d100918b54f7fc490c0)) (.node 103464120709 (.leaf 3 0x2d57f2d6491b1fe8c730dc1a4e40) (.leaf 3 0x10b266e1911a8eb44ba290950500)))) (.node 106145857567 (.node 105370752301 (.node 105283108699 (.leaf 2 0x68a22854890f880) (.leaf 3 0xa8efbf971ffbfd332124d40)) (.node 105877135591 (.leaf 3 0x142f67dce5aadf96b8e372580) (.leaf 3 0xb0e54d538112be4f3e34c840))) (.node 106370480641 (.node 106213104889 (.leaf 3 0x287bac8c0a0f9654d100) (.leaf 3 0x70b15a0693128db437863564fc0)) (.node 106710797443 (.leaf 3 0x2f620ea320a733654e040) (.leaf 3 0x822834b9007bf8b000))))))) (.node 130928619649 (.node 118901937151 (.node 111668267671 (.node 110709872929 (.node 106735805227 (.node 106719661063 (.leaf 2 0x12fd049900) (.leaf 3 0x962e364a0d9559e400c2c0)) (.node 106750803931 (.leaf 3 0xaa72e330d159b768a040) (.leaf 3 0x4d37295e100c8229b0d100))) (.node 110795862481 (.node 110758114297 (.leaf 2 0x2645bbcca00) (.leaf 3 0x689ffff753224ffe5f4b000)) (.node 111231897631 (.leaf 3 0x5397cc34ec90a088fb5580) (.leaf 3 0x9273b6472688c05d6c4e840)))) (.node 112419436529 (.node 112084826867 (.node 112007301001 (.leaf 2 0x48b5dd07b4580) (.leaf 3 0x1305a390c816acd44d040)) (.node 112104471947 (.leaf 3 0x27c996508f8e111875480) (.leaf 3 0xf114b6cd344543a9cb180))) (.node 117573793793 (.node 113284611653 (.leaf 3 0x2a744b24e086066a7cf64400) (.leaf 3 0x2147a3007424779478e900)) (.node 118564246219 (.leaf 3 0x591c51e681e690578ea00) (.leaf 3 0x1474128d9aa2e4c63e372540))))) (.node 128287857697 (.node 122805010393 (.node 119484994033 (.node 119140438147 (.leaf 2 0x68b7c82788db45c0) (.leaf 3 0x3db4dc736365c3e9f78d100)) (.node 119687748421 (.leaf 3 0xea99e39919a688455ff8cda4400) (.leaf 3 0xe506f269f0e8b150b800))) (.node 127295713627 (.node 125551928413 (.leaf 3 0x4a350ca4f9baa9660cf0c0) (.leaf 3 0x2d539f8539e9f0af6509800)) (.node 127705036741 (.leaf 3 0x9b3ddfce8313b38cd040) (.leaf 3 0x2885f1b8cbf448225e070f040)))) (.node 129100955167 (.node 128741352119 (.node 128595660367 (.leaf 2 0x19a4478ddf0e840) (.leaf 3 0x1c5da40d018bd9a8d000)) (.node 129060260089 (.leaf 3 0x7f6331a836035b328c0c0) (.leaf 3 0x377ae02c05928c8640bc0))) (.node 130904261953 (.node 129104100889 (.leaf 3 0xb555ffb815355b83c09100) (.leaf 3 0x220c18fff84c000)) (.node 130905419647 (.leaf 3 0x2d97b3744a1bffbc9040) (.leaf 3 0x59269898173e100b940)))))) (.node 137994174421 (.node 136347525247 (.node 131312015959 (.node 130991277601 (.node 130972499971 (.leaf 2 0x8693779ebca180) (.leaf 3 0x1a2ecff8946885d403cb840)) (.node 130996502467 (.leaf 3 0x15e92755d2f132140344b9c0) (.leaf 3 0x1aaa8e292e0c2a526ce1c0))) (.node 131507831111 (.node 131440337023 (.leaf 3 0x48c309f1b06eb7bcb880) (.leaf 3 0x4eb0fdc64047f7c4cb4540)) (.node 131911098721 (.leaf 3 0x138fb0c0d861951a5e3480) (.leaf 3 0x75d513650b27bcc000)))) (.node 137437511683 (.node 136915920181 (.node 136364134561 (.leaf 2 0x1fefc0292400) (.leaf 3 0x3c9fc81a689666c0703a36540)) (.node 137421389857 (.leaf 3 0x19efff12e0b271b39b6d4e800) (.leaf 3 0x1a341fde493f0002625c0))) (.node 137924902783 (.node 137917007857 (.leaf 3 0x65106800766ce2fff89b4700) (.leaf 3 0x260ae04c37b4c82f2680)) (.node 137974769399 (.leaf 3 0x1277fa330170e254c180) (.leaf 3 0x924fe01ef296aa02a149800))))) (.node 149957717863 (.node 143106730649 (.node 138460920067 (.node 138061807573 (.leaf 2 0xa07a760d1c0) (.leaf 3 0x4bbba14926ba42298e9c0)) (.node 138478352449 (.leaf 3 0x28eaad0c04935f00bf2d2500) (.leaf 3 0x2c5e92523e054f4b8250100))) (.node 148404504931 (.node 146476748557 (.leaf 3 0x10ef11d99f0afcdce8d880) (.leaf 3 0x15e763d14f491fd9214c0c0)) (.node 149910541309 (.leaf 3 0xae503b24f0d956ed38a100) (.leaf 3 0x139d2985c15c7cd8c840)))) (.node 152411567071 (.node 151358355949 (.node 149969444377 (.leaf 2 0x68be448f0b840) (.leaf 3 0x997add3e6aba32a71cd880)) (.node 152253592419 (.leaf 3 0x875c6f64ec93351efcc080) (.leaf 3 0x688954549321072b56ce040))) (.node 156736405723 (.node 154064871489 (.leaf 3 0x4821ba0e07ca23b68a0e900) (.leaf 3 0x121c1750e4eb44508de799354c0)) (.node 156765857719 (.leaf 3 0x38c9902c023ef4cc000) (.leaf 3 0x720be3713c0cdb0009980)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab27 : GoodC 157626667321 := ⟨(.node 210616049353 (.node 191615007803 (.node 166837759321 (.node 159485688049 (.node 158230764691 (.node 157932890761 (.node 157645610539 (.leaf 2 0x272920ca40) (.leaf 3 0x121bfde5c66a43a4cb4440)) (.node 157951314271 (.leaf 3 0x1a2a5e598980e27bd4b880) (.leaf 3 0x49223fb2cc0989a095096ad80))) (.node 158893178953 (.node 158705140327 (.leaf 2 0x2495ed73763b2440) (.leaf 3 0x4ef35b18e899561b0b880)) (.node 159139963903 (.leaf 3 0x527ffda64977f7140568d00) (.leaf 3 0x19aba76fee1c09667ac8d940)))) (.node 165051292873 (.node 159555407521 (.node 159495445381 (.leaf 2 0x22c18c4a840) (.leaf 3 0x28d7e58c9aa21bca54c840)) (.node 160053745447 (.leaf 3 0x12c4a66670d53c7a159ce280) (.leaf 3 0x3c12f3f3608b825d790000))) (.node 165976539103 (.node 165664810567 (.leaf 3 0x1ff1c779d2b9a840b900) (.leaf 3 0x83709a9c1c3cf743236540)) (.node 166061408101 (.leaf 3 0x17a06c5cc862d9348d24680) (.leaf 3 0xd5170bf971bcd1d10f938e080))))) (.node 175936372693 (.node 171543855103 (.node 166966535167 (.node 166958463493 (.leaf 2 0x2810da4332440) (.leaf 3 0x2b469a7ab141d91618b8c0)) (.node 167381986049 (.leaf 3 0x1c301cc53a436fe1325540) (.leaf 3 0x1983f0d14fbaa88329fccf4440))) (.node 173489954773 (.node 173332549939 (.leaf 3 0x1227b8ef90c8de40070d200) (.leaf 3 0x13db61e66ad53809c8000)) (.node 174561826093 (.leaf 3 0x309bee8074164dde736f58f040) (.leaf 3 0x1e073031c082412550f900)))) (.node 183207262207 (.node 175995618433 (.node 175994233021 (.leaf 2 0x1186318c8c0) (.leaf 3 0x32a11a12d5ca13889800)) (.node 178161875821 (.leaf 3 0x874f2989d1ca5af6bcf940) (.leaf 3 0x2d5a4b5a9ed3c5bd901025034500))) (.node 184660697131 (.node 183240753151 (.leaf 3 0x6acb7da3234b3044c100) (.leaf 3 0xa8693f76de8432647f00a09f04c0)) (.node 191541805381 (.leaf 3 0xd539c24aed0ab9990900) (.leaf 3 0x314c7e01b48987d749a00)))))) (.node 204546253467 (.node 195855085687 (.node 194388060961 (.node 193055044781 (.node 192289528027 (.leaf 2 0x4335d740e880) (.leaf 3 0x3549cfc058d0ca029b84f000)) (.node 193121488921 (.leaf 3 0xf6e1221a689b96a49980) (.leaf 3 0x1a2b916ad93699da3450e000))) (.node 195736138777 (.node 195622367497 (.leaf 3 0x1b419b0b8ef47ac00f34540) (.leaf 3 0x354e4c9d5e6c1648fc2e36540)) (.node 195758804347 (.leaf 3 0x2964de18055f8e8b800) (.leaf 3 0x5eb0d0335389980)))) (.node 197879458241 (.node 196379962491 (.node 196049596663 (.leaf 2 0xe3381824e100) (.leaf 3 0x2d4953991f5b494b900)) (.node 196462766081 (.leaf 3 0x9b2308610f2708a840) (.leaf 3 0xcd660452664b435cca800))) (.node 203530698691 (.node 203028772129 (.leaf 3 0x730855d78873cd99ce7c9840) (.leaf 3 0x10d79b1b688951a7f43b2440)) (.node 204013535711 (.leaf 3 0x9748cf8367bfbff7ce040) (.leaf 3 0x66f09d31c92c73abcace900))))) (.node 206090278081 (.node 205368334111 (.node 205343261731 (.node 204803043253 (.leaf 2 0x4d8d6591c35440) (.leaf 3 0x265ab1a273a2c161b158e800)) (.node 205361410783 (.leaf 3 0x25900945fe937c62164d80) (.leaf 3 0x24842f0498cfc31a40b8c0))) (.node 205487273983 (.node 205385056207 (.leaf 3 0x27a05c980f761280a6af00) (.leaf 3 0x1bffd0a6c8fd06a00)) (.node 205619859457 (.leaf 3 0x3116ff96689cbb1808d940) (.leaf 3 0xcd9bc20002758fdffca900)))) (.node 206158036927 (.node 206123247881 (.node 206114652481 (.leaf 2 0x21fb680c0c0) (.leaf 3 0x398040971b397fd7ca9c0)) (.node 206156857343 (.leaf 3 0x9dfff719cd211ae30c080) (.leaf 3 0x245c0fb206cfc00a04e8d40))) (.node 206928241417 (.node 206765349881 (.leaf 3 0x3356c6a710fff02636540) (.leaf 3 0x3c6b538c935d460c6f3480)) (.node 207731294207 (.leaf 3 0x68768fae780efcb3f3725c0) (.leaf 3 0x733c0f63614523f99500c0))))))) (.node 257879564191 (.node 224195356201 (.node 213463228273 (.node 212431431277 (.node 210806465923 (.node 210616450999 (.leaf 2 0x6abc17709940) (.leaf 3 0x1368c7397ee5d19c8d60c940)) (.node 211596809203 (.leaf 3 0x1da3dc93618933f0ce24400) (.leaf 3 0x50af5b4c85ef45674f34540))) (.node 212740959619 (.node 212606445913 (.leaf 2 0xa0a6cca8c0) (.leaf 3 0x64349e51a30fe2450c840)) (.node 213438056287 (.leaf 3 0xe37ba8b24591405558f080) (.leaf 3 0x49236a0454c803068c900)))) (.node 221513775103 (.node 220920563713 (.node 213500997103 (.leaf 2 0x5aad2c10ca940) (.leaf 3 0x1e5a29d34171d71cc080)) (.node 221458610041 (.leaf 3 0x83eb6d61d086ae78a8a50380b6adc0) (.leaf 3 0x80741952fc3880))) (.node 223030974421 (.node 221566158721 (.leaf 3 0x349ad7c9073224aabccc200) (.leaf 3 0x2a546c904d6f3a8e000)) (.node 223735421473 (.leaf 3 0x1d67f7061a2bf5ea281c35500) (.leaf 3 0x7dac569d07a61d38d940))))) (.node 237832836097 (.node 227360585009 (.node 224798654623 (.node 224215545559 (.leaf 2 0x1207ca840) (.leaf 3 0x6aa2e25eaf3a115f1a98e080)) (.node 226475913241 (.leaf 3 0x1a261a5a839c134a5e84d800) (.leaf 3 0x1eaa0b22c749e431f956cd800))) (.node 236420761453 (.node 235585420951 (.leaf 3 0x85cdaa724fe6099bbd07a10840) (.leaf 3 0x331905f674249b14b0e880)) (.node 237749913727 (.leaf 3 0x191131290d4742e14a898e800) (.leaf 3 0x6ad188e64169bafb0340a6ad80)))) (.node 254560713307 (.node 238981707257 (.node 238096107553 (.leaf 2 0x2c269c00e040) (.leaf 3 0x15ffe429c9b3844808800)) (.node 245625766201 (.leaf 3 0x1121be14e09f43544d040) (.leaf 3 0x100cde7d729d8211e8987cd0f900))) (.node 256118129749 (.node 255441102823 (.leaf 3 0x16aa2e0ddb21e0e23428cd800) (.leaf 3 0x491ed2ae60e5aa4fc2c309140)) (.node 257387310409 (.leaf 3 0x877bf22a7cbd80e64c840) (.leaf 3 0x6a119cbbd6c1a035bafe8d800)))))) (.node 274827034723 (.node 261944983561 (.node 261455386111 (.node 259394882911 (.node 258207955531 (.leaf 2 0x244f0cf8e940) (.leaf 3 0x244b7868e968075d9cf040)) (.node 261437231233 (.leaf 3 0x22db2338e7c9f437a180480) (.leaf 3 0x46957a060712d80a9c0))) (.node 261826447543 (.node 261808024483 (.leaf 3 0x2d533fec7026366f22409040) (.leaf 3 0x8b09df1e02a606ccc929a2a0b6adc0)) (.node 261856989571 (.leaf 3 0x11e184265bbb0d4c100) (.leaf 3 0x1821cf6dc74aac0)))) (.node 263758770721 (.node 261992970493 (.node 261959000131 (.leaf 2 0x215a3596105970440) (.leaf 3 0x366b62000191f5fdf2a0a6adc0)) (.node 263000375107 (.leaf 3 0xec1d78f9e9b320449c0) (.leaf 3 0x8bb044c0d95e98100c0c0))) (.node 272729643007 (.node 272695050367 (.leaf 3 0x620d3529c21a5f3bcdb4500) (.leaf 3 0x2d5bf40f8264d78f00a880)) (.node 273966399361 (.leaf 3 0xe26586c81f14f7cf04a200) (.leaf 3 0x9181f65ce0d4e70d1cf040))))) (.node 276890120449 (.node 275904521833 (.node 274842517603 (.node 274842181897 (.leaf 2 0x8c48140c180) (.leaf 3 0x6e0c21f3a440c6aec0)) (.node 275800213543 (.leaf 3 0x1821c4ffff3891c0) (.leaf 3 0x15c58420d10078f74d080))) (.node 275951648701 (.node 275934328801 (.leaf 3 0xd14d10002d6aa7dec30b840) (.leaf 3 0x125936244dd52ce0bfcc1c0)) (.node 275988348799 (.leaf 3 0x16a9abd500323b00030c180) (.leaf 3 0x47b4a780f1a833fa38008e200)))) (.node 297587101687 (.node 285892538497 (.node 282933590089 (.leaf 2 0xfe7ef84d080) (.leaf 3 0x34441dbccb2406a98a96bbf9e354c0)) (.node 294535881459 (.leaf 3 0x1c7df61c50faabe698dfce840) (.leaf 3 0x61130257903aa4228a50683e8c80))) (.node 302288679877 (.node 299875986049 (.leaf 3 0x1c32ce34040057c5252540) (.leaf 3 0x6898be03991e0c6aab81a0568dc0)) (.node 302293693783 (.leaf 3 0x92902c9819784a040) (.leaf 3 0x3071a8664d4d7bafce940)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab28 : GoodC 302917401637 := ⟨(.node 426876096001 (.node 369366460927 (.node 330920417281 (.node 315839851721 (.node 309179842633 (.node 307615666717 (.node 304822091647 (.leaf 2 0x36ca8454f880) (.leaf 3 0x5a419d2674262dd4fce940)) (.node 308127998207 (.leaf 3 0x1a26ae08920eb460fa031312440) (.leaf 3 0x15e6b5320ad199a5cd54d900))) (.node 313475201023 (.node 309235281023 (.leaf 2 0x3a30420000c840) (.leaf 3 0x5f1f405f2075936693725734c0)) (.node 314562777667 (.leaf 3 0x93225c6e46848c8114c980) (.leaf 3 0xe8cf029b013a0a6ae5c31db78f080)))) (.node 317444740831 (.node 317091697921 (.node 315849326097 (.leaf 2 0x5f71d0a840) (.leaf 3 0x1aa4495de5278a5704d1e7b3440)) (.node 317417903071 (.leaf 3 0x111f93e602328717cea40) (.leaf 3 0x12a72e664b5dd382e124dc0))) (.node 318972151807 (.node 317787873391 (.leaf 3 0x449c21d380579caace240) (.leaf 3 0xa5c93ff4f49127ed8a34500)) (.node 320158983189 (.leaf 3 0x3fce94a8d8995e9ef3d63d24c0) (.leaf 3 0x44d20238288d532120f8ce74400))))) (.node 346631137063 (.node 333931069673 (.node 333260051393 (.node 332569568293 (.leaf 2 0x46e9049ce8c0) (.leaf 3 0x5b1f648c90e9c36b4f080)) (.node 333552353503 (.leaf 3 0xa69bfe1868b70305c0733440) (.leaf 3 0x5496d25dd1d44ce709940))) (.node 338437701167 (.node 334805375809 (.leaf 3 0x41dd8e551e9225c9b711cf5540) (.leaf 3 0x212298d24fa4f25f292580)) (.node 343141645513 (.leaf 3 0x17243e534d12ae2627110744c0) (.leaf 3 0xe366c909669fb8d000)))) (.node 355413991297 (.node 351988130359 (.node 351308958367 (.leaf 2 0x1e67a8fb4f800) (.leaf 3 0x38667dcd8406fbf6cf100)) (.node 352724189183 (.leaf 3 0x4a7f21d24cfa91090d000) (.leaf 3 0x201d391e100408d1d3232bf71d45500))) (.node 366481506301 (.node 366478710229 (.leaf 3 0x164c8cb504aa5111419755cf000) (.leaf 3 0x2269fe508fff58a840)) (.node 369300078463 (.leaf 3 0x2dae08b13e9bf8a412540) (.leaf 3 0x4afd51443307fc204cb80)))))) (.node 410736558247 (.node 392681821633 (.node 387828512251 (.node 382574589697 (.node 381887383679 (.leaf 2 0x5c848a4191280) (.leaf 3 0x1038521c3a19ae90a100)) (.node 383099146361 (.leaf 3 0x432eeb94eb4423bf1ff382440) (.leaf 3 0x1c17bff3d034592c9f0cd0c0))) (.node 391291428001 (.node 390874481953 (.leaf 3 0x23e70f71a06894d2e52c3a124d40) (.leaf 3 0x1636eb71a36deec8b980)) (.node 391486361647 (.leaf 3 0xa4902c9a0eb14d5cd800) (.leaf 3 0x6d388270e03a0bc699254c0)))) (.node 408685232233 (.node 407526735871 (.node 392763015167 (.leaf 2 0xe7a90cb4400) (.leaf 3 0x8693b1a54b238841fe5230c5082e6e00)) (.node 407763943297 (.leaf 3 0x56260c9ce0403891585500) (.leaf 3 0x21bd74641e1b2bf5081b9c35700))) (.node 410169376577 (.node 408756965941 (.leaf 3 0xb555579640d054fd1e99b5500) (.leaf 3 0x15cf3755076b509f33e51b2480)) (.node 410686523461 (.leaf 3 0x23f40e127b0871dce9c0) (.leaf 3 0x617a134c285faf74d080))))) (.node 412313616381 (.node 411239883007 (.node 410921830531 (.node 410737578403 (.leaf 2 0x962c71435480) (.leaf 3 0x152d5c0102e09a031ab93dcb8a080)) (.node 411192893443 (.leaf 3 0x1b528209a0568dbffbf15ce4c40) (.leaf 3 0x17f9d00b051a023cd140))) (.node 412246600193 (.node 412231663777 (.leaf 3 0x1341fedfcc8f00b1248f140) (.leaf 3 0xa980d973f40089940)) (.node 412265717859 (.leaf 3 0x455a808d031b67200bbcb0c0) (.leaf 3 0x6100043468bf38a040)))) (.node 421181080393 (.node 413842732799 (.node 412315549697 (.leaf 2 0x15f00911500) (.leaf 3 0xbec1f009d1f1ffc99c0)) (.node 420751759489 (.leaf 3 0xc88ca151c0f4f4bcf900) (.leaf 3 0x1226af85c8c89af34069d354c0))) (.node 424787882083 (.node 421232855551 (.leaf 3 0x4c348b8cdab345696cc880) (.leaf 3 0x1d182ff3238f6b600500c0)) (.node 426767758927 (.leaf 3 0x24fd30207078da923ceb4500) (.leaf 3 0x4f2f19864a3aacbc3726c0))))))) (.node 545356792573 (.node 476200734721 (.node 448211528773 (.node 443183449801 (.node 441841382161 (.node 426920612653 (.leaf 2 0x2c6c7f96080ad1d80) (.leaf 3 0x1692687899101a06f150f080)) (.node 442865898493 (.leaf 3 0x6ebfa353b254c941cb0c0) (.leaf 3 0x61b85f636342abff8e180))) (.node 446353661953 (.node 444878578987 (.leaf 2 0xe548e2a719cb080) (.leaf 3 0x27e0664e86ad4f9cd0c0)) (.node 447968730569 (.leaf 3 0x124c089dff9da55e135000d180) (.leaf 3 0x4c29a623405d64d94e000)))) (.node 472475568127 (.node 452640470917 (.node 448420546967 (.leaf 2 0x883fb8df8d840) (.leaf 3 0x9ef2b2f9d11508fa14f880)) (.node 470240836607 (.leaf 3 0x555245a9d0141612c3b2440) (.leaf 3 0x12244fe9a24f3a5e01e75580))) (.node 475607748541 (.node 473799929843 (.leaf 3 0x17e7e04b9371009180) (.leaf 3 0x28110f9d002ce7468f840)) (.node 475663870949 (.leaf 3 0x8538c0068062622724c0) (.leaf 3 0x54e41400edaa69203ca900))))) (.node 519946184353 (.node 510820337701 (.node 478392116049 (.node 476605285669 (.leaf 2 0x4b0ae404e800) (.leaf 3 0x3549b8c0c0d1e0d36f8d040)) (.node 509129816449 (.leaf 3 0x299b449064125265d8d1351040) (.leaf 3 0x31d6a2c383656128d00d280))) (.node 513037999489 (.node 512113318273 (.leaf 3 0x10512a710f034ab2f8d040) (.leaf 3 0x24408208d4d0d9af63c410e000)) (.node 516419485663 (.leaf 3 0x1af3e967809f3a90320854c0) (.leaf 3 0x1bc11c84d493133ef2c100c0)))) (.node 523890049027 (.node 523619594527 (.node 522874584361 (.leaf 2 0x493522b690101c0) (.leaf 3 0x114afeed0f4aa46bfffa20c840)) (.node 523679884369 (.leaf 3 0x178e508c97ebb815254c0) (.leaf 3 0xe7e49e64707e24a900))) (.node 523985940991 (.node 523921547203 (.leaf 3 0x6894036409a140fcc840) (.leaf 3 0x2d1b3c4c258fccbcd140)) (.node 525754616521 (.leaf 3 0x1249baaa893924dc699c34f280) (.leaf 3 0x3471e4fabf1d16573a080f8c0)))))) (.node 604578512701 (.node 553846057411 (.node 551828434243 (.node 549650809627 (.node 547597174129 (.leaf 2 0xbefc7040) (.leaf 3 0x8bfd44847fcf534e800)) (.node 549686607871 (.leaf 3 0x7e1384d5f47b5cc940) (.leaf 3 0x2243ffd80fc9800104a200))) (.node 551976653791 (.node 551901718271 (.leaf 3 0x18184e08d864277cb0c0) (.leaf 3 0x9f801e879900563500)) (.node 553711576447 (.leaf 3 0x24a7ae9f0672d53feb1840e1c0) (.leaf 3 0x5f7618268309804a880)))) (.node 593619641443 (.node 576945134861 (.node 553945743003 (.leaf 2 0x1a8017cc344c0) (.leaf 3 0x13f3b4e0d0617bc10a91140)) (.node 587186617093 (.leaf 3 0x5296aafe045d14e9c975ce100) (.leaf 3 0xd100a8ce4ba864b696689f0f840))) (.node 597327085567 (.node 595174380769 (.leaf 3 0x16ab9035db29e0cd3a7fcd840) (.leaf 3 0x424af0a8c01f24584026540)) (.node 599860969471 (.leaf 3 0xb263d0036118bba4090180) (.leaf 3 0x1a35907cd0ba0354432b81e04c0))))) (.node 637856154731 (.node 630611212027 (.node 616101551099 (.node 609014541089 (.leaf 2 0x55233122c3a99fb5640) (.leaf 3 0xcd79c006c7411af1bd0800)) (.node 626988081079 (.leaf 3 0x6005fdfb14430bc8c94d0080) (.leaf 3 0x7b11101201b344c8f91372400))) (.node 631798354081 (.node 630671086153 (.leaf 3 0x11874621a688b23e0cb840) (.leaf 3 0x3549e8972f9d0810d5d8b3a1a30f040)) (.node 632954787799 (.leaf 3 0x1eaa111942b24def9774d000) (.leaf 3 0x1c46531a2e2e190bcfb40)))) (.node 666519991433 (.node 659885064121 (.node 639810059659 (.leaf 2 0x865459c75480) (.leaf 3 0x24466223c771101b528494f240)) (.node 662218006651 (.leaf 3 0x1a22f7a230c9aa2628fa20e900) (.leaf 3 0x5e944cfc7cd34da510eb4540))) (.node 669610751617 (.node 667867414217 (.leaf 3 0x1161380007a49a016ecb880) (.leaf 3 0x1a7d360287d7d9539475600)) (.node 676875402143 (.leaf 3 0x6692c3fa664f8aa75d684f0c0) (.leaf 3 0x1aa7286c5c950883bdc861d754c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab29 : GoodC 684052926199 := ⟨(.node 1103538159487 (.node 850529610883 (.node 815061794689 (.node 738598704391 (.node 704106112981 (.node 702404862559 (.node 686242735231 (.leaf 2 0x1f1967b53f2440) (.leaf 3 0x5aa649492181e573c04d900)) (.node 703698388873 (.leaf 3 0x92604171f03e2e6d9909b35440) (.leaf 3 0xa7edb94688b7463c0e900))) (.node 728126999423 (.node 704901068251 (.leaf 2 0x404548840) (.leaf 3 0x24c59809b1db6f2113a365c0)) (.node 732963012601 (.leaf 3 0x920fd3fea826c0359f95050800) (.leaf 3 0x85bd8c5989f5407fd0940)))) (.node 784157503543 (.node 772484990087 (.node 763454020897 (.leaf 2 0x6cbba9f09b4640) (.leaf 3 0x38cac3574204750f7d90000)) (.node 779301864961 (.leaf 3 0x679294a890468798454b880) (.leaf 3 0x95133b09a5a53c1ecace061f35500))) (.node 812151182641 (.node 785429017221 (.leaf 3 0x10da77810f89ffabc4d0c0) (.leaf 3 0x8c4e8dc248c2d5ff22f10940)) (.node 815028498463 (.leaf 3 0x11c95ddd3e2df1d344e280) (.leaf 3 0xbf20405913a5750c8c0))))) (.node 824462541283 (.node 821543314051 (.node 821329162333 (.node 815128314241 (.leaf 2 0xec23a9352480) (.leaf 3 0x71444bc240a1d21f9fd0000)) (.node 821473324591 (.leaf 3 0x36cd83fbd7cd8d82f9ccd100) (.leaf 3 0x2d5878d94a49b7281d2440))) (.node 824314984447 (.node 821674661887 (.leaf 3 0x58a6c854b66a68a840) (.leaf 3 0x49567ce831bb55d304411389ba57c0)) (.node 824393614147 (.leaf 3 0xf2288f308ff8804660d265fc0) (.leaf 3 0x3afe5243f630f53424c0)))) (.node 847086552331 (.node 824632147967 (.node 824497406209 (.leaf 2 0x1c7fc28b0c0) (.leaf 3 0x2bcfff04df45407ff00d100)) (.node 841778964769 (.leaf 3 0x4bfa1e4050ae00001508eadc0) (.leaf 3 0x3a498b58ab348f8c5797874f100))) (.node 849221530111 (.node 847188721663 (.leaf 3 0x1250dafe43124bfa31f5f8d840) (.leaf 3 0x920dae01868baf721913fa6740)) (.node 849707270143 (.leaf 3 0x47951d49d26700223608ec0) (.leaf 3 0x20feaf0d15b888614f240)))))) (.node 951332533829 (.node 893346381811 (.node 883687311361 (.node 853758967807 (.node 853535517853 (.leaf 2 0x2795d180e900) (.leaf 3 0x13569e06e49dcb4308d880)) (.node 854004334591 (.leaf 3 0x1fffb7c320ad1a4000000d900) (.leaf 3 0x16ca2632146128cb9ece1c0))) (.node 886064887969 (.node 885838985209 (.leaf 3 0x73aa4e7cfb44afe64789840) (.leaf 3 0x13b880497ba00cab44c0)) (.node 892652830723 (.leaf 3 0x9246e961c5a00d65e3389e04c0) (.leaf 3 0x6ffffb373a62ad2b0ce180)))) (.node 906274303889 (.node 899627958147 (.node 895968103669 (.leaf 2 0x42aa080052f2400) (.leaf 3 0x3544f5752d0f34460f012f0f040)) (.node 906165402971 (.leaf 3 0x10afe49750995fc70c0) (.leaf 3 0xd90f89b1181f88b840))) (.node 948343004993 (.node 943522654849 (.leaf 3 0x160cd71e9c07dd6f57e11840) (.leaf 3 0x635b014a800d1d0234e880)) (.node 951110214751 (.leaf 3 0xe886205cf0d8a411210d000) (.leaf 3 0xc9d8a4816d5cc8cf634d900))))) (.node 1047840497923 (.node 1024476916117 (.node 980686014479 (.node 952389879841 (.leaf 2 0x2acad931000b180) (.leaf 3 0x5ce2f6627813c89013b54c0)) (.node 1004416127427 (.leaf 3 0x3c5e8b21424aa611f8d0000) (.leaf 3 0x262579e2368a6d71d2b2400))) (.node 1045755433087 (.node 1039584237763 (.leaf 3 0x6e54b4a0e8a2297636510c0) (.leaf 3 0x125538b605c2def2d8bd0840)) (.node 1047427140457 (.leaf 3 0xb675b5000b2be18b34d140) (.leaf 3 0xa8df8308e8d96e8d259735440)))) (.node 1095174456713 (.node 1050558690361 (.node 1047963893761 (.leaf 2 0x45625819ba5600) (.leaf 3 0x68ab7555123b6aa39c70060f900)) (.node 1056156112003 (.leaf 3 0x3a220d7a90250932eb1f7cf040) (.leaf 3 0xfdf022a60202219f52000))) (.node 1099373740291 (.node 1099301897731 (.leaf 3 0x83e7196253630086833500) (.leaf 3 0x49907fa84c27787c7cd040)) (.node 1099500093463 (.leaf 3 0xd1cffef6551ffff2736680) (.leaf 3 0x2e83fd484805fdfffd0b300))))))) (.node 1546722733121 (.node 1271077497343 (.node 1199721586303 (.node 1178288967469 (.node 1104286570507 (.node 1103793716257 (.leaf 2 0x53cdb0380b265fc0) (.leaf 3 0xb8ccf7e6da24e657bcc880)) (.node 1107891486003 (.leaf 3 0x2909c6aff4055b592ff3d2440) (.leaf 3 0x126c18d2d8122508504e21605298b5540))) (.node 1190348761411 (.node 1187239659649 (.leaf 2 0x1aa261a08980) (.leaf 3 0x4cd5e0eb876672482961dff0f800)) (.node 1194650753203 (.leaf 3 0x583ffa26746496b82ce840) (.leaf 3 0x18842473d216880f60508db44c0)))) (.node 1231968520193 (.node 1213589366137 (.node 1202202906361 (.leaf 2 0x4349bac2fc9880) (.leaf 3 0x1d04ea18d00693516ed1040)) (.node 1217666458531 (.leaf 3 0x7885d513c3540468dd0080) (.leaf 3 0x9a8526803e507ae6b8e100))) (.node 1261167240343 (.node 1236946976767 (.leaf 3 0x1ae9069dcf8969c640d0c0) (.leaf 3 0x14dc0002e6ffdb8000452480)) (.node 1266177015289 (.leaf 3 0x6cfa107364223e24210040) (.leaf 3 0x344bef482002b12510d800))))) (.node 1405062995617 (.node 1325262129313 (.node 1279774605547 (.node 1275639885391 (.leaf 2 0x1ff3fdee88f8c0) (.leaf 3 0x60b8f591b20fe9d292800fc0)) (.node 1320458445763 (.leaf 3 0x124a8fc4aab28c6cf6868c840) (.leaf 3 0x19cd3df73a11409ca345c0))) (.node 1333050474493 (.node 1325531674461 (.leaf 3 0x1fc8359c3807f850a0c0) (.leaf 3 0xc4fd0ec3640fdf8f350000)) (.node 1373980357669 (.leaf 3 0x2fcab419aa33edbc8189e0568d00) (.leaf 3 0x2114d9277234e6ca8454f900)))) (.node 1422755651137 (.node 1407490981759 (.node 1407229614337 (.leaf 2 0x549a9768e040) (.leaf 3 0xd51386d171b0ac2300b8c0)) (.node 1410896681911 (.leaf 3 0x4481f74e0204e9a3f412400) (.leaf 3 0x78d32c4e3448eba512591000))) (.node 1477276771723 (.node 1460755045517 (.leaf 3 0xf80a4715c8c4a78dc80e800) (.leaf 3 0x250cc1e0742287f462d08c0)) (.node 1533308010371 (.leaf 3 0x12b6d311942170e02c1092180) (.leaf 3 0x85d45e794880cd1d9cd5befcf940)))))) (.node 1685170675711 (.node 1642732475743 (.node 1571048388607 (.node 1562763178903 (.node 1547664621463 (.leaf 2 0x4b3e5300f040) (.leaf 3 0x244d79f3786c976e6b2e10940)) (.node 1568380814113 (.leaf 3 0xc6ed2c004017a07ab150000) (.leaf 3 0xcd0389159e900c63f9bcd000))) (.node 1635750047263 (.node 1624804752763 (.leaf 3 0x8bf88b64d22b00ff8b100) (.leaf 3 0x78e48400e10ab4581091344c0)) (.node 1640672812291 (.leaf 3 0x21446591084d535936049bb54c0) (.leaf 3 0xfa5ffe649b2c81803f86700)))) (.node 1643852195497 (.node 1642939199641 (.node 1642879540831 (.leaf 2 0x184d144e100) (.leaf 3 0x1ac0002857b4340c140)) (.node 1642955014111 (.leaf 3 0x40bedf8b81822d0b2c0) (.leaf 3 0x481d3184f495fe0002d2700))) (.node 1648993239811 (.node 1644966719491 (.leaf 3 0xcbba4281c1da98a761e35440) (.leaf 3 0x11f0e4b4b17ef90100)) (.node 1655380843609 (.leaf 3 0xb904b83a78c01ff948e840) (.leaf 3 0x252251a8623688406a4fbc422400))))) (.node 1785403938883 (.node 1707299203651 (.node 1694364516253 (.node 1692774473623 (.leaf 2 0x4a494ae96b5500) (.leaf 3 0x2173fb4c3824a9da779fb54c0)) (.node 1701052406791 (.leaf 3 0x38b1b704edaa63a0b09c508c0) (.leaf 3 0x1e1a3c72202d172dc01e354c0))) (.node 1767373984969 (.node 1767041943973 (.leaf 3 0x7b5e6f43c799fc77ce34480) (.leaf 3 0x172a23e09c3e23fdb8d880)) (.node 1771463390329 (.leaf 3 0x3ccc37ce2031a5000b980) (.leaf 3 0xc7cedeb442250f707990f100)))) (.node 1793576648641 (.node 1786379239423 (.node 1785627544543 (.leaf 2 0x499564bce140) (.leaf 3 0x689b1b7ee99e85587f0895b5500)) (.node 1793348866213 (.leaf 3 0x124a84e94b0536cf62d21a54c0) (.leaf 3 0x278e9261c07f3cfcb800))) (.node 1887089739643 (.node 1816396956193 (.leaf 3 0x4d740700a219a86201f432440) (.leaf 3 0x13663960fc48365aaa4f7e0f040)) (.node 1889936605057 (.leaf 3 0x354a799b3038733c741c90000) (.leaf 3 0x3a25c1c1287a209c81ab2108c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab30 : GoodC 1902599250049 := ⟨(.node 4199605987553 (.node 2745492303361 (.node 2199006445567 (.node 2075302127137 (.node 2043524449927 (.node 1904817994889 (.node 1904574050371 (.leaf 2 0xfd89efcd100) (.leaf 3 0x9289fc5e58d5584e5040e100)) (.node 1948157405503 (.leaf 3 0x18d44ccb210b13c44b0f8c0) (.leaf 3 0x141f3ce1c492834bbaed391040))) (.node 2051410095457 (.node 2045597886907 (.leaf 2 0xdffff4b0c0) (.leaf 3 0x124c2b0fa98a406ffe61335540)) (.node 2065644383743 (.leaf 3 0x497a9de6a0035a1714c432440) (.leaf 3 0x499d4ed330e344452b190d11200)))) (.node 2095613092087 (.node 2091507822979 (.node 2091250125187 (.leaf 2 0x56a5fe17354c0) (.leaf 3 0x2b93e015a54e1477e5c164c80)) (.node 2094715405633 (.leaf 3 0xc3be940a09b33cdefca980) (.leaf 3 0x4eddec43c007e0080e040))) (.node 2112046043983 (.node 2095687917601 (.leaf 3 0x5ecc222f246fc8dccd200) (.leaf 3 0x1c71b3c8d0c94c943fc4e040)) (.node 2198746432261 (.leaf 3 0xcdfe999922173b7aaa4ab65c0) (.leaf 3 0x58000131b2fcdff471c35600))))) (.node 2473901162493 (.node 2377602207499 (.node 2215107760417 (.node 2207076318973 (.leaf 2 0x2d0b84602845bc0) (.leaf 3 0x152554e047c7f3f39fceac0)) (.node 2356287051663 (.leaf 3 0xfb8fcab014894a4752f3d2400) (.leaf 3 0x42bb13f408ca1df4bf4e880))) (.node 2399007888391 (.node 2389308342271 (.leaf 3 0xf7ee061942170959ced0140) (.leaf 3 0x1a2e001708c6dd0e92235580)) (.node 2404438237507 (.leaf 3 0x92452bde9110daab3f957e4eb44c0) (.leaf 3 0x900296c068854af7acad2435440)))) (.node 2539016946937 (.node 2516951634943 (.node 2507801608063 (.leaf 2 0x4f927b638a3e5500) (.leaf 3 0x3bb8fbcc023429f144e900)) (.node 2522683970689 (.leaf 3 0x60996006c68745d8050840) (.leaf 3 0x4943a0f101085a200cad37210980))) (.node 2562005266577 (.node 2556241668017 (.leaf 3 0x1ef1d751900df19d566d1000) (.leaf 3 0x1443a94e040d1989ffb6210040)) (.node 2651063348919 (.leaf 3 0xc02ce40d9aa294558b0e12840) (.leaf 3 0x9223896de1c68948626a2a51800)))))) (.node 3370128983161 (.node 3136953978293 (.node 2954576789503 (.node 2843321825999 (.node 2749123575697 (.leaf 2 0x34ee02b090040) (.leaf 3 0x1aa27a8b10c1a40b449ff3451840)) (.node 2931824788897 (.leaf 3 0x8ba2529cb4a2099fa9650080) (.leaf 3 0x44fff57a1a3093d4c4b840))) (.node 3112255708801 (.node 3056939134943 (.leaf 3 0x4d99706fbe02a94484ffface940) (.leaf 3 0x20e2c4fbca203f0d52a020d2000)) (.node 3125449334767 (.leaf 3 0x47e83ffce06008489411180) (.leaf 3 0x81e09bd7221f8a74220f940)))) (.node 3281348559871 (.node 3270055721437 (.node 3248460587809 (.leaf 2 0x924651c0a290880) (.leaf 3 0x2727dfaf2441212cfb59f0480)) (.node 3270617594381 (.leaf 3 0x1362253e6416c1c8a840) (.leaf 3 0x626b35e9e88202c9cd7c12d647f3580))) (.node 3297833653441 (.node 3285910028221 (.leaf 3 0xda1e650280233e40c4ea40) (.leaf 3 0x3b2d11c20f81c5db0e1db5680)) (.node 3298508832767 (.leaf 3 0x95506c65803870964690e000) (.leaf 3 0x1aa29e4fe0a88813dad16f28a3580))))) (.node 3623318448289 (.node 3543638564863 (.node 3398819356447 (.node 3388068288019 (.leaf 2 0x7a1a41f0e040) (.leaf 3 0xd152976b7f544ce397a34e0c0)) (.node 3534083887123 (.leaf 3 0x7345c32e0098b754da3354c0) (.leaf 3 0x4f469080042248d0af0d8f000))) (.node 3571255087489 (.node 3570824906881 (.leaf 3 0x7448b05683668c24b5d39950880) (.leaf 3 0xd2c02f08ea27effcb000)) (.node 3573405974527 (.leaf 3 0x4882ec02d30facdf40030b65c0) (.leaf 3 0x119d531d268c6cab2eeff30518c0)))) (.node 4087045002133 (.node 3809539686913 (.node 3779873209481 (.leaf 2 0x14480c1ed2eb93000) (.leaf 3 0xf778b63d07451d218a1bc8f3480)) (.node 3824517381887 (.leaf 3 0x5aaba743f2e0b28d07010100) (.leaf 3 0x6701d987d10739511fd953080))) (.node 4183027597183 (.node 4156959887359 (.leaf 3 0xbb21e66611806712dfc11040) (.leaf 3 0x54e1a618b69101cb8cb9a11345c0)) (.node 4189740595297 (.leaf 3 0x1e1207e0742e2ae92050b00) (.leaf 3 0x11c84002e4fdfbfe79f35440))))))) (.node 6830877016063 (.node 5685479599061 (.node 4798015863169 (.node 4397476016137 (.node 4379930287871 (.node 4208245863427 (.leaf 2 0x4857efcc880) (.leaf 3 0x128845fbcf0b3504188d1080)) (.node 4397207525377 (.leaf 3 0x4be153a6da24dbfb7247b3480) (.leaf 3 0x5faffcc270ff7bc88c0))) (.node 4415200918561 (.node 4397999325283 (.leaf 2 0xfa2870ba80) (.leaf 3 0xa443bcbcf0f40fc427d1200)) (.node 4697481276941 (.leaf 3 0x190908950406a90c6d768d940) (.leaf 3 0x308b6171e92076cb80e491080)))) (.node 5098276947931 (.node 4929483764747 (.node 4843467390331 (.leaf 2 0x83f5dffb9a435440) (.leaf 3 0x7aaf433bc1950c923dd0dc4a234e4c40)) (.node 5044756862209 (.leaf 3 0x1ffb64448832a17ed2900) (.leaf 3 0x10b25df28403162a8d85d2140))) (.node 5336837656063 (.node 5119108186111 (.leaf 3 0x44a3fbcae8882ccb2e990a4440) (.leaf 3 0x4f177f1600982e682a20a00540)) (.node 5629930644907 (.leaf 3 0x106d42485c8c3cd9955f814091980) (.leaf 3 0x1248f4f784068c5f7a994c800))))) (.node 6524223094657 (.node 6129583328647 (.node 5909141955979 (.node 5695750040161 (.leaf 2 0x1173b054f000) (.leaf 3 0x50b664b3448cc07b8a04d2600)) (.node 6105611444033 (.leaf 3 0x48908000784dad252e124d00) (.leaf 3 0x23c2f0609479a8242f017d08c0))) (.node 6286496900701 (.node 6253605960487 (.leaf 3 0x1151ba2a734924160b3db691040) (.leaf 3 0x86d65ad8513444ba1fa1391000)) (.node 6508000134931 (.leaf 3 0x24e33a50b0a1fc2405793040) (.leaf 3 0x135ca6a4e0152cbb0e11040)))) (.node 6579772490497 (.node 6544179744481 (.node 6540127895551 (.leaf 2 0x1b085df0fd1080) (.leaf 3 0x35195ff1801cd401332500)) (.node 6571786691551 (.leaf 3 0x37220e99c0cbf6cde411880) (.leaf 3 0x38abb6701f19c6cd8ba80))) (.node 6751167856669 (.node 6605567228929 (.leaf 3 0x3cfcbe8e9b874f3c411040) (.leaf 3 0xd156a7535a4849e7900a83d2b4440)) (.node 6793332889729 (.leaf 3 0x5615ba34a230c6f6b178f800) (.leaf 3 0x40e0ce86212492bf45feeece880)))))) (.node 8796067856383 (.node 8253633299641 (.node 7145460525151 (.node 7069502263783 (.node 7068632967589 (.leaf 2 0x2fff07880) (.leaf 3 0x38417a1a3c39b6648c0c0)) (.node 7097470453807 (.leaf 3 0x44f286ce3e3daae2bcb44b6600) (.leaf 3 0xb2c02f08ea117dbbca8492440))) (.node 7250215173701 (.node 7195680800767 (.leaf 3 0x95e313002302ad1237451800) (.leaf 3 0x4ec3d80812412014f82cf900)) (.node 7618334629001 (.leaf 3 0x394a5ace224205e60a73753840) (.leaf 3 0x3c50b387834e124c06cfe32a51040)))) (.node 8382743707777 (.node 8365989404833 (.node 8299712257561 (.leaf 2 0x307479e51a20568cc0) (.leaf 3 0x1fda1f1fbd18a717ef5a51040)) (.node 8378911065409 (.leaf 3 0x1b9804b36a23389710bb4400) (.leaf 3 0xf0bce5654031b617cc080))) (.node 8794916266537 (.node 8383775112703 (.leaf 3 0x2eff00101e03fffe84a140) (.leaf 3 0x7e7fd7c26a409ff83003053a40)) (.node 8794949820703 (.leaf 3 0xbbdfbe60687fe74c840) (.leaf 3 0x5ab387f7146977cf08a980))))) (.node 10614985588633 (.node 10090757226463 (.node 9425145693961 (.node 8830452758527 (.leaf 2 0x2702ffdfe51ac0) (.leaf 3 0x144bd2970e69c1cdfaf9ce4724c0)) (.node 9686896905871 (.leaf 3 0x4116097769467bad910052840) (.leaf 3 0x49df48e4ba4e23e1919d6d21448c80))) (.node 10225566594629 (.node 10206507227443 (.leaf 3 0x9d2d920c8c04850ffff92a40) (.leaf 3 0xb54e1fce366ca545008ce840)) (.node 10557654219859 (.leaf 3 0x9266690d936365dda5e500d1000) (.leaf 3 0xd112e4e0608921999b18712143253c0)))) (.node 11727408201601 (.node 11006833190887 (.node 10627928570491 (.leaf 2 0x9f31bd9b51040) (.leaf 3 0xd68ab3220a692c7fbcf6b092880)) (.node 11725172660191 (.leaf 3 0x468c9324ac79a11b31fddd9b53840) (.leaf 3 0x6801312e205bf5b850040))) (.node 12508762731079 (.node 12359483041921 (.leaf 3 0x603e8006869fbf8060129c0) (.leaf 3 0xc3cb685a891a22973b139f12840)) (.node 13017818093257 (.leaf 3 0xbd55e381c088e1c35442b53900) (.leaf 3 0x124be00d0bd75126cf800)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab31 : GoodC 13023663780451 := ⟨(.node 57140132513791 (.node 26287272114223 (.node 17452466585599 (.node 13658982056323 (.node 13143623335903 (.node 13080322893877 (.node 13048446185503 (.leaf 2 0xaaa7138751800) (.leaf 3 0x71380e192ed0001fbd1980)) (.node 13128199432987 (.leaf 3 0x50b07190249ab276f886840) (.leaf 3 0xf5f4d58d12e8b150791000))) (.node 13191992043521 (.node 13149546869233 (.leaf 2 0x24805ffd070f900) (.leaf 3 0x3025f5a03c437ec445a12040)) (.node 13587544481773 (.leaf 3 0x2b65da0a2a32045ed8c00138c0) (.leaf 3 0x2000fa9fa119be17e0291980)))) (.node 14345996073331 (.node 14176773445633 (.node 13661381302273 (.leaf 2 0x20a73cb48fa80) (.leaf 3 0x32282c1fec9c114470aab50140)) (.node 14284944640033 (.leaf 3 0x108c98f81c90007d4fe0092800) (.leaf 3 0x13be3e254227b465ef2d20c0))) (.node 16348207207873 (.node 15238267142143 (.leaf 3 0x5176c62e18501c4db54b90380) (.leaf 3 0x102cffff390b445740000c91280)) (.node 16764450100963 (.leaf 3 0x678592c7834e1529d536712240) (.leaf 3 0x688798fded0f9f228737cf000))))) (.node 21371594211017 (.node 17660904341503 (.node 17589836988961 (.node 17454609760129 (.leaf 2 0x493f40f05f9fcc249cc0) (.leaf 3 0x9e016ad3c110cd1fbd189e6202535440)) (.node 17590038552577 (.leaf 3 0x7f3b02831e79d00e040) (.leaf 3 0x30022dff00946cbeb704210f940))) (.node 19791151628291 (.node 18793055118083 (.leaf 3 0xb7381f80aa43546413ffacf140) (.leaf 3 0x21500c9a5004a48eb6a4c9c3440)) (.node 20488056169093 (.leaf 3 0x201473f1764d24bf65081d0a9e3440) (.leaf 3 0x345084fb474f4814efa6837b94240)))) (.node 25053302294017 (.node 23358179019013 (.node 21427544678411 (.leaf 2 0x18d73898812744c0) (.leaf 3 0x46eedc07516a0424208d6bd2840)) (.node 23639453499391 (.leaf 3 0x266c13ac1529679ea46f5134400) (.leaf 3 0x18560a4f454e09919acbee14340))) (.node 26160645799921 (.node 26081711095681 (.leaf 3 0x68b52024dff3ea0c6e5a1f37d28c0) (.leaf 3 0xd54def7a1c8232806f1c0d840)) (.node 26282533961731 (.leaf 3 0x17dffa201e0568d784ffff2110c0) (.leaf 3 0x2d97dd2eb7e3c5ba80d2010000)))))) (.node 35045857052671 (.node 30509300172929 (.node 27318139473487 (.node 26382876803071 (.node 26293789786111 (.leaf 2 0x28f73000d900) (.leaf 3 0x192eb19c504a8409fe00286164cc0)) (.node 27170113056181 (.leaf 3 0xd4f7451c44810c229e77b54200) (.leaf 3 0x1a238a68d0a5463e61e15814436600))) (.node 28587083792371 (.node 28384710854623 (.leaf 3 0x797a48876d28209c6323e4236540) (.leaf 3 0x198efffcd0165039f0453080)) (.node 30442428372481 (.leaf 3 0x47e63085889cf0da0ce5cd2c1a4f40) (.leaf 3 0x9e228f88f24080dd088d800)))) (.node 33464237671201 (.node 33030170976331 (.node 32696220503977 (.leaf 2 0x35f15b21fba8f5500) (.leaf 3 0x10ce6d45262705c67820f11a00)) (.node 33251841544063 (.leaf 3 0x13c92e40d11158ff902d3040) (.leaf 3 0x1173b00671202b4c978e0f1034480))) (.node 33648717182089 (.node 33515681389321 (.leaf 3 0xdce00599c1619075f0f800) (.leaf 3 0x21e8e0f3ea3336e5000d800)) (.node 34905232760833 (.leaf 3 0x2c9aee1800270848f89d96e94900) (.leaf 3 0x1befdec33811a34d05845f10080))))) (.node 46909259536417 (.node 35339496695179 (.node 35179606869571 (.node 35177827944451 (.leaf 2 0xbd6048b00128468d00) (.leaf 3 0x25ffb8006ed54f8000a0c0)) (.node 35184036020737 (.leaf 3 0x1243847f0dc410b2669cf3640e840) (.leaf 3 0x11c2121000129eeefbfcd1c0))) (.node 40754340266371 (.node 38379686920321 (.leaf 3 0x124d3f04a8d24410152a05fed5000) (.leaf 3 0x3e8792caf949aa7cba8ea7e1280440)) (.node 42743514509887 (.leaf 3 0xe84640be8463c8e09966aca5368d80) (.leaf 3 0x699c0273c97348dc0004b5531c0)))) (.node 53905027123201 (.node 52572547162207 (.node 51571600097767 (.leaf 2 0x5320379b5c15040) (.leaf 3 0x6ea6264f734e413d6309c914100)) (.node 52587579572221 (.leaf 3 0x629b6d7e842dfff48c800) (.leaf 3 0x13f1ff1000e0d2ee0030113140))) (.node 54638958790723 (.node 53966458334743 (.leaf 3 0xd1142fe43e1034507ffb6efd1040) (.leaf 3 0x1dac07ce034c07f005d87e854fa6700)) (.node 56708600666329 (.leaf 3 0x392f367d09857c874b818d4ac0) (.leaf 3 0x24906e2079a0c8ec63ce553800))))))) (.node 265589827837951 (.node 105129333784021 (.node 70368542818303 (.node 67035580596223 (.node 60409539844351 (.node 57167297642563 (.leaf 2 0x4565f000da00) (.leaf 3 0x26f12c00220b61ab4a07d3840)) (.node 62398697922427 (.leaf 3 0x5b6f64c482415be458f9c93840) (.leaf 3 0x4902542fbf00941349d78d51095000))) (.node 70359497903131 (.node 67070075076607 (.leaf 2 0x17200f0c0519c0) (.leaf 3 0x25dc165f9a980e384a39112980)) (.node 70368004933123 (.leaf 3 0x3380858ce029abbe3de7c8e000) (.leaf 3 0x84b7eef9cb54d9ffc7cd000)))) (.node 85043875715233 (.node 80245655633953 (.node 77386049625727 (.leaf 2 0x1a9340565f555b80) (.leaf 3 0x2a18d435e4526a893d10feb913980)) (.node 81479506108727 (.leaf 3 0x5aa91e20c4f634e1105fc4823140c0) (.leaf 3 0x52a3e7916855097322fe0a13040))) (.node 91132027480063 (.node 89924114937259 (.leaf 3 0x6890e8ca15e94aa11836d9b8693840) (.leaf 3 0x4b0f3c35314011bb7fd7d49c164c80)) (.node 100378729250329 (.leaf 3 0x5babd8dc7e2868964acc00c40558c0) (.leaf 3 0x6274d7dbf65481074e9e0a6d50c0))))) (.node 141286830506011 (.node 114279553714441 (.node 105531641429503 (.node 105148587064831 (.leaf 2 0x242f72a04591100) (.leaf 3 0x12bffbfc27c36bf440a8a485640)) (.node 108439943076271 (.leaf 3 0x1034191b9b0552bfffc08021b5500) (.leaf 3 0xbcaed3da635458c9206dca941c0))) (.node 134140148056063 (.node 132819336083047 (.leaf 3 0xc2ada9cc309ac0d9d6f95b2f55800) (.leaf 3 0x2f3704f2f98a06d4cb000e8c0)) (.node 140711445970951 (.leaf 3 0xbf756096092801f7f0c17ffd5940) (.leaf 3 0x400fe17f61a8b54f10851bf21b5580)))) (.node 189113970987169 (.node 163591279288963 (.node 152167704948607 (.leaf 2 0x52629fe7aa535480) (.leaf 3 0x252642a32e2a1a068fe12eb532580)) (.node 179870186678869 (.leaf 3 0x2c8b820ea60a4249829c1813d93d5840) (.leaf 3 0x429fc33c3800c5e3fb416d60c0))) (.node 217525061055571 (.node 210296631099769 (.leaf 3 0xb115f257e75813c3525a321560c0) (.leaf 3 0x16f03573222a56664e002ed0d4100)) (.node 241907623993921 (.leaf 3 0x1cf04554c3a54a43f4b3587756100) (.leaf 3 0x17fdd216eeed50979779578155080)))))) (.node 1456733798998273 (.node 562877475788833 (.node 400057514849689 (.node 281472829095937 (.node 267713000292739 (.leaf 2 0x16e32a000023354c0) (.leaf 3 0x68a7fb57f62e35214f80c717bf16080)) (.node 341526657890689 (.leaf 3 0x7b38d49d6412d24003fffcf8c0) (.leaf 3 0x8657010d9b05710dcb803c33f592500))) (.node 481455870869761 (.node 457063542552961 (.leaf 3 0xb839b28f6f0ac8d87c4b05ee2c35440) (.leaf 3 0x7414901fa52b1992b0041193900)) (.node 528800927776777 (.leaf 3 0xbf155c8af1fad1c2bbd120a055800) (.leaf 3 0x1f89b8a03aaa835fc240828dd6800)))) (.node 841257336224257 (.node 653127621307471 (.node 562879086460927 (.leaf 2 0x3ff9d000f800) (.leaf 3 0x22c7f9073a1e3ee060392100)) (.node 784659733989889 (.leaf 3 0xe5e176c13e02d126237013992195f2400) (.leaf 3 0x23f33721e8bd585adf1f70834170c0))) (.node 1117100617760641 (.node 869546606479489 (.leaf 3 0x124d03819199ae2ad354d73069e8bfd5000) (.leaf 3 0x2891fe75e3d6b0006ab3bf0b9d5840)) (.node 1125897758834689 (.leaf 3 0xb552001ffef2127be7cf001855800) (.leaf 3 0x214c5f4808c85c1bd89fc2bcfe18000))))) (.node 6938762884612081 (.node 2601983133474811 (.node 2092574637629857 (.node 1734690721153021 (.leaf 2 0x9ab676a9d50181c0) (.leaf 3 0x20e9d0bc3c4552dd9c66032f04c0)) (.node 2251793370185731 (.leaf 3 0x1c2dff3404c120d8f47df0c18080) (.leaf 3 0x2221d7c3c4f6c602000dc10024d6040))) (.node 3904973645285473 (.node 3348556273942531 (.leaf 3 0x104b68735ed18c42373281cf604d8880) (.leaf 3 0x89ac630e008c249dbc79a7affed79c0)) (.node 4521155804793169 (.leaf 3 0x2491f4398203d3cc02c0e0c187f7c18800) (.leaf 3 0x784ffa0e0f9542c9b77610c48fd15d98468c40)))) (.node 20802320960746579 (.node 8584917881463337 (.node 7313928271699969 (.leaf 2 0x93b23f4216a00) (.leaf 3 0x6ff3af9a4e683231be7fd0011980)) (.node 13353870557233537 (.leaf 3 0x7198a34ab8880cda2280142e00bab18800) (.leaf 3 0x7f30687e6050c44bbf43a05c7bfd7800))) (.node 107658115529834563 (.node 36024192814022143 (.leaf 3 0xc96eda8d62518db137fd34b5105e99140) (.leaf 3 0x754ed2ee27ffd8d855573953b00451a900)) (.node 166929777730834477 (.leaf 3 0x53a41004fd21d7702a637ba84ce821a000) (.leaf 3 0x10fb8e315cb3ff6c0505d1cca76efadc0c0)))))))), by decide +kernel⟩
private def tabRoot : GoodC 0 := (GoodC.join 1224579073 (GoodC.join 40363531 (GoodC.join 3623299 (GoodC.join 468481 (GoodC.join 76367 tab0 tab1) (GoodC.join 1605151 tab2 tab3)) (GoodC.join 13671523 (GoodC.join 7560293 tab4 tab5) (GoodC.join 24845047 tab6 tab7))) (GoodC.join 243643931 (GoodC.join 101130109 (GoodC.join 64061713 tab8 tab9) (GoodC.join 156043861 tab10 tab11)) (GoodC.join 540471851 (GoodC.join 378578999 tab12 tab13) (GoodC.join 805300007 tab14 tab15)))) (GoodC.join 31388072321 (GoodC.join 6136907263 (GoodC.join 2607233311 (GoodC.join 1771925137 tab16 tab17) (GoodC.join 4058835037 tab18 tab19)) (GoodC.join 13805963263 (GoodC.join 9446539261 tab20 tab21) (GoodC.join 20632242223 tab22 tab23))) (GoodC.join 302917401637 (GoodC.join 82845655583 (GoodC.join 51094359361 tab24 tab25) (GoodC.join 157626667321 tab26 tab27)) (GoodC.join 1902599250049 (GoodC.join 684052926199 tab28 tab29) (GoodC.join 13023663780451 tab30 tab31)))))

private noncomputable def pool (w : ℕ) : RowData := seekC tabRoot.t 0 w

private theorem pool_valid (w : ℕ) : (pool w).valid = true := seekC_valid w tabRoot.t 0 tabRoot.ok

private structure Seal where
  N : ℕ
  t : ℕ
  O : List ℕ
  dead : Dead N t O

private def cached (cs : List Seal) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => Nat.beq c.N N && Nat.beq c.t t && c.O == O)

private theorem cached_sound (cs : List Seal) (N t : ℕ) (O : List ℕ) :
    cached cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  obtain ⟨⟨hn,ht⟩,ho⟩ := h
  simpa only [←hn,←ht,←ho] using c.dead

private def pack {N t : ℕ} {O : List ℕ} (h : Dead N t O) : Seal := ⟨N,t,O,h⟩

private theorem replay {N t : ℕ} {O : List ℕ} (cs : List Seal)
    (yes : orderedP pool (cached cs) 42 N t O = true) : Dead N t O := by
  have h := orderedF_eq pool (cached cs) 42 N t O
  rw [← orderedR_eq, orderedP_imp pool (cached cs) 42 N t O yes] at h
  exact ordered_sound pool pool_valid (cached cs) (cached_sound cs) 42 N t O h.symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done0 : PLift (Dead 150344 113 [150343,15583,6143,5503,1663,12241,16381,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal0 := pack done0.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Dead 3256832 122 [3256831,24481,15583,3,127,1663,16381,131071,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal1 := pack done1.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Dead 1048574 113 [1048573,131071,16381,6361,1663,127,3,15583,24481]) := ⟨replay [seal1] (by decide +kernel)⟩
private def seal2 := pack done2.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Dead 524288 112 [524287,24481,15583,3,127,1663,6361,16381,131071]) := ⟨replay [seal2] (by decide +kernel)⟩
private def seal3 := pack done3.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Dead 15584 75 [15583,12241,1663,127,3,8191,12721]) := ⟨replay [] (by decide +kernel)⟩
private def seal4 := pack done4.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Dead 12242 69 [12241,6361,1663,487,127,3,8191]) := ⟨replay [seal3,seal4] (by decide +kernel)⟩
private def seal5 := pack done5.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Dead 833830784 148 [833830783,3405823,24571,12241,487,127,16381,131071,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal6 := pack done6.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Dead 524288 122 [524287,50893,24571,12241,1663,487,127,16381,131071]) := ⟨replay [seal6] (by decide +kernel)⟩
private def seal7 := pack done7.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Dead 4194272 127 [4194271,50893,24481,6143,1663,487,127,16381,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal8 := pack done8.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Dead 1048574 122 [1048573,131071,16381,127,487,1663,6143,24481,50893]) := ⟨replay [seal8] (by decide +kernel)⟩
private def seal9 := pack done9.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Dead 16382 80 [16381,127,487,1663,3181,6143,12241]) := ⟨replay [seal7,seal9] (by decide +kernel)⟩
private def seal10 := pack done10.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Dead 524288 134 [524287,97927,24571,1663,127,15583,25447,131071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal11 := pack done11.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Dead 524288 114 [524287,50893,24571,1663,127,8191,15583,391711]) := ⟨replay [] (by decide +kernel)⟩
private def seal12 := pack done12.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Dead 50894 90 [50893,24571,12241,1663,127,8191,15583]) := ⟨replay [seal12] (by decide +kernel)⟩
private def seal13 := pack done13.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Dead 16382 85 [16381,12241,6143,3181,1663,127,15583]) := ⟨replay [] (by decide +kernel)⟩
private def seal14 := pack done14.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Dead 15584 84 [15583,8191,127,1663,3181,6143,12241]) := ⟨replay [seal11,seal13,seal14] (by decide +kernel)⟩
private def seal15 := pack done15.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Dead 1048448 128 [1048447,391711,6361,127,487,1663,6143,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal16 := pack done16.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Dead 783422 122 [783421,6361,127,487,1663,6143,8191,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal17 := pack done17.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Dead 262112 102 [262111,12241,6361,127,487,1663,6143,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal18 := pack done18.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Dead 12242 80 [12241,6361,127,487,1663,6143,8191]) := ⟨replay [seal16,seal17,seal18] (by decide +kernel)⟩
private def seal19 := pack done19.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Dead 6122 54 [6121,3,127,487,1663,3181]) := ⟨replay [seal5,seal10,seal15,seal19] (by decide +kernel)⟩
private def seal20 := pack done20.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Dead 16382 71 [16381,5843,127,1663,3181,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal21 := pack done21.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Dead 12242 71 [12241,6361,5843,127,1663,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal22 := pack done22.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Dead 3182 53 [3181,1663,487,127,3,3061]) := ⟨replay [seal20,seal21,seal22] (by decide +kernel)⟩
private def seal23 := pack done23.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Dead 15584 76 [15583,8191,1663,127,37,2063,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal24 := pack done24.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Dead 150344 97 [150343,6121,2063,1663,8191,15583,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal25 := pack done25.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Dead 12242 72 [12241,8191,1663,487,2063,9397]) := ⟨replay [] (by decide +kernel)⟩
private def seal26 := pack done26.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Dead 1664 51 [1663,487,127,43,37,3,1531]) := ⟨replay [seal0,seal23,seal24,seal25,seal26] (by decide +kernel)⟩
private def seal27 := pack done27.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done28 : PLift (Dead 15584 81 [15583,12241,5503,6091,8191,15391]) := ⟨replay [] (by decide +kernel)⟩
private def seal28 := pack done28.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done29 : PLift (Dead 50894 70 [50893,24481,8191,6091,13,487]) := ⟨replay [] (by decide +kernel)⟩
private def seal29 := pack done29.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done30 : PLift (Dead 25448 69 [25447,12241,487,13,6091,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal30 := pack done30.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done31 : PLift (Dead 16382 66 [16381,6091,13,487,3181,12241]) := ⟨replay [seal30] (by decide +kernel)⟩
private def seal31 := pack done31.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done32 : PLift (Dead 1048448 116 [1048447,131071,15583,6091,13,12241,25447,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal32 := pack done32.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done33 : PLift (Dead 25448 73 [25447,12241,13,6091,8191,15583]) := ⟨replay [seal32] (by decide +kernel)⟩
private def seal33 := pack done33.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done34 : PLift (Dead 24482 71 [24481,3181,13,6091,8191,15583]) := ⟨replay [] (by decide +kernel)⟩
private def seal34 := pack done34.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done35 : PLift (Dead 12242 65 [12241,3181,487,13,6091,8191]) := ⟨replay [seal29,seal31,seal33,seal34] (by decide +kernel)⟩
private def seal35 := pack done35.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done36 : PLift (Dead 6362 52 [6361,6091,13,487,6121]) := ⟨replay [] (by decide +kernel)⟩
private def seal36 := pack done36.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done37 : PLift (Dead 3182 48 [3181,487,13,1523,3061]) := ⟨replay [seal35,seal36] (by decide +kernel)⟩
private def seal37 := pack done37.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done38 : PLift (Dead 8192 69 [8191,3181,1531,487,1663,6091]) := ⟨replay [] (by decide +kernel)⟩
private def seal38 := pack done38.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done39 : PLift (Dead 16777184 119 [16777183,15583,6121,1663,1523,37,43,8191,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal39 := pack done39.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done40 : PLift (Dead 131072 90 [131071,8191,43,37,1523,1663,6121,15583]) := ⟨replay [seal39] (by decide +kernel)⟩
private def seal40 := pack done40.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done41 : PLift (Dead 8192 69 [8191,3061,487,43,37,1663,6091]) := ⟨replay [] (by decide +kernel)⟩
private def seal41 := pack done41.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done42 : PLift (Dead 3062 54 [3061,487,43,37,1523,1663]) := ⟨replay [seal40,seal41] (by decide +kernel)⟩
private def seal42 := pack done42.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done43 : PLift (Dead 1532 46 [1531,487,43,37,13,1523]) := ⟨replay [seal28,seal37,seal38,seal42] (by decide +kernel)⟩
private def seal43 := pack done43.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done44 : PLift (Dead 15584 77 [15583,8191,127,37,1117,6143,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal44 := pack done44.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done45 : PLift (Dead 15584 78 [15583,9397,6143,1117,8191,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal45 := pack done45.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done46 : PLift (Dead 9398 72 [9397,6143,1117,487,6121,8191]) := ⟨replay [seal45] (by decide +kernel)⟩
private def seal46 := pack done46.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done47 : PLift (Dead 6122 47 [6121,487,127,37,3,1117]) := ⟨replay [seal44,seal46] (by decide +kernel)⟩
private def seal47 := pack done47.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done48 : PLift (Dead 150344 85 [150343,1117,5843,8191,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal48 := pack done48.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done49 : PLift (Dead 18794 65 [18793,1117,5843,8191,12241]) := ⟨replay [seal48] (by decide +kernel)⟩
private def seal49 := pack done49.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done50 : PLift (Dead 1532 47 [1531,1117,37,487,1523]) := ⟨replay [] (by decide +kernel)⟩
private def seal50 := pack done50.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done51 : PLift (Dead 24482 71 [24481,15583,13,1031,8191,18793]) := ⟨replay [] (by decide +kernel)⟩
private def seal51 := pack done51.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done52 : PLift (Dead 8192 62 [8191,1031,13,37,127,487,6121]) := ⟨replay [seal51] (by decide +kernel)⟩
private def seal52 := pack done52.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done53 : PLift (Dead 3062 48 [3061,1031,13,37,127,487]) := ⟨replay [seal52] (by decide +kernel)⟩
private def seal53 := pack done53.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done54 : PLift (Dead 15584 73 [15583,8191,1531,1031,1663,9397]) := ⟨replay [] (by decide +kernel)⟩
private def seal54 := pack done54.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done55 : PLift (Dead 8192 63 [8191,3301,43,487,1531,3547]) := ⟨replay [] (by decide +kernel)⟩
private def seal55 := pack done55.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done56 : PLift (Dead 16382 64 [16381,887,13,43,127,487,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal56 := pack done56.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done57 : PLift (Dead 524288 111 [524287,24481,127,43,13,887,15583,131071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal57 := pack done57.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done58 : PLift (Dead 1048448 114 [1048447,152563,24481,127,13,15583,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal58 := pack done58.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done59 : PLift (Dead 131072 86 [131071,15583,8191,887,13,43,127,24481]) := ⟨replay [seal57,seal58] (by decide +kernel)⟩
private def seal59 := pack done59.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done60 : PLift (Dead 524288 94 [524287,8191,5503,487,127,13,6121,56767]) := ⟨replay [] (by decide +kernel)⟩
private def seal60 := pack done60.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done61 : PLift (Dead 8192 69 [8191,5503,487,127,13,887,6121]) := ⟨replay [seal60] (by decide +kernel)⟩
private def seal61 := pack done61.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done62 : PLift (Dead 15584 68 [15583,3547,127,43,13,3061,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal62 := pack done62.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done63 : PLift (Dead 3062 48 [3061,887,13,43,127,487]) := ⟨replay [seal56,seal59,seal61,seal62] (by decide +kernel)⟩
private def seal63 := pack done63.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done64 : PLift (Dead 524288 117 [524287,131071,16381,1663,43,127,487,56767,195967]) := ⟨replay [] (by decide +kernel)⟩
private def seal64 := pack done64.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done65 : PLift (Dead 1048574 120 [1048573,48991,487,127,43,1663,16381,131071,908287]) := ⟨replay [] (by decide +kernel)⟩
private def seal65 := pack done65.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done66 : PLift (Dead 1048574 115 [1048573,131071,15583,1663,43,127,1531,8191,56767]) := ⟨replay [] (by decide +kernel)⟩
private def seal66 := pack done66.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done67 : PLift (Dead 2096894 129 [2096893,131071,1663,43,127,1531,56767,524287,1994623]) := ⟨replay [] (by decide +kernel)⟩
private def seal67 := pack done67.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done68 : PLift (Dead 1816544 126 [1816543,524287,1531,127,43,1663,15583,131071,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal68 := pack done68.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done69 : PLift (Dead 1048448 121 [1048447,131071,15583,1663,43,127,1531,56767,524287]) := ⟨replay [seal67,seal68] (by decide +kernel)⟩
private def seal69 := pack done69.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done70 : PLift (Dead 524288 114 [524287,56767,8191,1531,127,43,1663,15583,131071]) := ⟨replay [seal66,seal69] (by decide +kernel)⟩
private def seal70 := pack done70.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done71 : PLift (Dead 56768 78 [56767,8191,1531,127,43,1663,15583]) := ⟨replay [seal70] (by decide +kernel)⟩
private def seal71 := pack done71.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done72 : PLift (Dead 131072 94 [131071,15583,1663,887,43,127,8191,48991]) := ⟨replay [] (by decide +kernel)⟩
private def seal72 := pack done72.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done73 : PLift (Dead 8192 67 [8191,1531,487,127,43,887,1663]) := ⟨replay [seal64,seal65,seal71,seal72] (by decide +kernel)⟩
private def seal73 := pack done73.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done74 : PLift (Dead 1532 47 [1531,487,127,43,13,887]) := ⟨replay [seal55,seal63,seal73] (by decide +kernel)⟩
private def seal74 := pack done74.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done75 : PLift (Dead 6362 47 [6361,1531,487,13,761]) := ⟨replay [] (by decide +kernel)⟩
private def seal75 := pack done75.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done76 : PLift (Dead 262112 82 [262111,761,13,37,43,487,6121,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal76 := pack done76.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done77 : PLift (Dead 8192 60 [8191,761,13,37,43,487,6121]) := ⟨replay [seal76] (by decide +kernel)⟩
private def seal77 := pack done77.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done78 : PLift (Dead 3062 46 [3061,761,13,37,43,487]) := ⟨replay [seal77] (by decide +kernel)⟩
private def seal78 := pack done78.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done79 : PLift (Dead 762 43 [761,383,13,37,43,487]) := ⟨replay [seal75,seal78] (by decide +kernel)⟩
private def seal79 := pack done79.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done80 : PLift (Dead 488 42 [487,127,43,37,13,3,383]) := ⟨replay [seal27,seal43,seal47,seal49,seal50,seal53,seal54,seal74,seal79] (by decide +kernel)⟩
private def seal80 := pack done80.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done81 : PLift (Dead 28352 78 [28351,16381,12241,43,15607,26407]) := ⟨replay [] (by decide +kernel)⟩
private def seal81 := pack done81.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done82 : PLift (Dead 28352 78 [28351,8191,5503,1951,3301,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal82 := pack done82.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done83 : PLift (Dead 1048448 118 [1048447,131071,12241,1951,443,5503,26407,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal83 := pack done83.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done84 : PLift (Dead 12242 72 [12241,3301,1951,443,5503,8191]) := ⟨replay [seal82,seal83] (by decide +kernel)⟩
private def seal84 := pack done84.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done85 : PLift (Dead 8192 71 [8191,5503,443,1951,3301,6121]) := ⟨replay [seal84] (by decide +kernel)⟩
private def seal85 := pack done85.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done86 : PLift (Dead 3302 50 [3301,1951,443,43,3061]) := ⟨replay [seal81,seal85] (by decide +kernel)⟩
private def seal86 := pack done86.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done87 : PLift (Dead 28352 64 [28351,1951,43,127,1663,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal87 := pack done87.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done88 : PLift (Dead 2096894 125 [2096893,453631,1663,127,43,1951,6121,131071,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal88 := pack done88.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done89 : PLift (Dead 783488 123 [783487,453631,8191,1663,127,43,1951,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal89 := pack done89.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done90 : PLift (Dead 524288 116 [524287,131071,6121,1951,43,127,1663,8191,453631]) := ⟨replay [seal88,seal89] (by decide +kernel)⟩
private def seal90 := pack done90.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done91 : PLift (Dead 1048574 112 [1048573,262111,1663,443,127,43,1951,6121,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal91 := pack done91.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done92 : PLift (Dead 262112 92 [262111,1663,443,127,43,1951,6121,131071]) := ⟨replay [seal91] (by decide +kernel)⟩
private def seal92 := pack done92.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done93 : PLift (Dead 249728 94 [249727,8191,1663,443,127,43,6121,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal93 := pack done93.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done94 : PLift (Dead 8192 70 [8191,1663,443,127,43,1951,6121]) := ⟨replay [seal90,seal92,seal93] (by decide +kernel)⟩
private def seal94 := pack done94.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done95 : PLift (Dead 3062 56 [3061,1663,443,127,43,1951]) := ⟨replay [seal87,seal94] (by decide +kernel)⟩
private def seal95 := pack done95.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done96 : PLift (Dead 12242 60 [12241,443,127,61,1117,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal96 := pack done96.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done97 : PLift (Dead 50648 67 [50647,5503,443,127,383,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal97 := pack done97.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done98 : PLift (Dead 8192 64 [8191,487,383,13,127,443,5503]) := ⟨replay [seal97] (by decide +kernel)⟩
private def seal98 := pack done98.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done99 : PLift (Dead 384 39 [383,3,13,37,43,61,127]) := ⟨replay [seal80,seal86,seal95,seal96,seal98] (by decide +kernel)⟩
private def seal99 := pack done99.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done100 : PLift (Dead 131072 82 [131071,311,43,61,8191,24481,75181]) := ⟨replay [] (by decide +kernel)⟩
private def seal100 := pack done100.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done101 : PLift (Dead 16382 61 [16381,127,61,43,37,311,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal101 := pack done101.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done102 : PLift (Dead 12242 60 [12241,311,37,43,61,127,8191]) := ⟨replay [seal100,seal101] (by decide +kernel)⟩
private def seal102 := pack done102.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done103 : PLift (Dead 18794 61 [18793,8191,61,43,311,6121]) := ⟨replay [] (by decide +kernel)⟩
private def seal103 := pack done103.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done104 : PLift (Dead 6122 46 [6121,311,37,43,61,127]) := ⟨replay [seal102,seal103] (by decide +kernel)⟩
private def seal104 := pack done104.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done105 : PLift (Dead 1532 44 [1531,311,37,43,61,127]) := ⟨replay [seal104] (by decide +kernel)⟩
private def seal105 := pack done105.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done106 : PLift (Dead 18794 64 [18793,1663,3,487,8221,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal106 := pack done106.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done107 : PLift (Dead 18794 68 [18793,8191,1663,3,8221,15583]) := ⟨replay [] (by decide +kernel)⟩
private def seal107 := pack done107.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done108 : PLift (Dead 15584 77 [15583,8191,127,37,1663,6143,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal108 := pack done108.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done109 : PLift (Dead 8222 72 [8221,6143,1663,37,127,487,8191]) := ⟨replay [seal108] (by decide +kernel)⟩
private def seal109 := pack done109.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done110 : PLift (Dead 8192 71 [8191,4111,487,127,37,1663,6143]) := ⟨replay [seal109] (by decide +kernel)⟩
private def seal110 := pack done110.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done111 : PLift (Dead 75182 67 [75181,8221,5843,1663,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal111 := pack done111.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done112 : PLift (Dead 23372 65 [23371,8191,127,37,1663,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal112 := pack done112.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done113 : PLift (Dead 4112 47 [4111,487,127,37,3,1663]) := ⟨replay [seal106,seal107,seal110,seal111,seal112] (by decide +kernel)⟩
private def seal113 := pack done113.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done114 : PLift (Dead 131072 75 [131071,8191,487,37,13,6091,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal114 := pack done114.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done115 : PLift (Dead 8222 58 [8221,6091,13,37,487,8191]) := ⟨replay [seal114] (by decide +kernel)⟩
private def seal115 := pack done115.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done116 : PLift (Dead 8192 57 [8191,4111,487,37,13,6091]) := ⟨replay [seal115] (by decide +kernel)⟩
private def seal116 := pack done116.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done117 : PLift (Dead 4112 42 [4111,487,37,13,1523]) := ⟨replay [seal116] (by decide +kernel)⟩
private def seal117 := pack done117.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done118 : PLift (Dead 524288 89 [524287,16381,887,257,13,127,487,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal118 := pack done118.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done119 : PLift (Dead 15584 57 [15583,887,257,13,127,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal119 := pack done119.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done120 : PLift (Dead 8192 52 [8191,487,127,13,257,887]) := ⟨replay [seal118,seal119] (by decide +kernel)⟩
private def seal120 := pack done120.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done121 : PLift (Dead 263072 89 [263071,28351,127,13,8191,15607,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal121 := pack done121.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done122 : PLift (Dead 262112 89 [262111,28351,8221,127,13,15607,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal122 := pack done122.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done123 : PLift (Dead 1952 40 [1951,257,13,127,443]) := ⟨replay [seal121,seal122] (by decide +kernel)⟩
private def seal123 := pack done123.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done124 : PLift (Dead 4112 44 [4111,13,37,61,127,383]) := ⟨replay [] (by decide +kernel)⟩
private def seal124 := pack done124.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done125 : PLift (Dead 263072 88 [263071,131071,3847,61,127,383,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal125 := pack done125.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done126 : PLift (Dead 262112 83 [262111,8221,383,127,61,3847,131071]) := ⟨replay [seal125] (by decide +kernel)⟩
private def seal126 := pack done126.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done127 : PLift (Dead 8222 61 [8221,383,127,61,3847,8191]) := ⟨replay [seal126] (by decide +kernel)⟩
private def seal127 := pack done127.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done128 : PLift (Dead 26408 61 [26407,4111,383,61,37,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal128 := pack done128.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done129 : PLift (Dead 75182 68 [75181,16447,1951,13,383,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal129 := pack done129.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done130 : PLift (Dead 131072 82 [131071,16381,1951,13,37,127,383,16447]) := ⟨replay [] (by decide +kernel)⟩
private def seal130 := pack done130.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done131 : PLift (Dead 131072 90 [131071,75181,15607,257,13,8191,98047]) := ⟨replay [] (by decide +kernel)⟩
private def seal131 := pack done131.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done132 : PLift (Dead 16448 67 [16447,8191,383,127,37,13,15607]) := ⟨replay [] (by decide +kernel)⟩
private def seal132 := pack done132.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done133 : PLift (Dead 16382 62 [16381,383,127,37,13,257,15607]) := ⟨replay [] (by decide +kernel)⟩
private def seal133 := pack done133.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done134 : PLift (Dead 131072 82 [131071,8191,383,127,257,1951,61561]) := ⟨replay [] (by decide +kernel)⟩
private def seal134 := pack done134.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done135 : PLift (Dead 123122 66 [123121,8191,383,127,257,1951]) := ⟨replay [] (by decide +kernel)⟩
private def seal135 := pack done135.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done136 : PLift (Dead 15392 63 [15391,1951,257,127,383,8191]) := ⟨replay [seal134,seal135] (by decide +kernel)⟩
private def seal136 := pack done136.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done137 : PLift (Dead 8192 58 [8191,383,127,37,13,257,1951]) := ⟨replay [seal129,seal130,seal131,seal132,seal133,seal136] (by decide +kernel)⟩
private def seal137 := pack done137.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done138 : PLift (Dead 1952 45 [1951,257,13,37,127,383]) := ⟨replay [seal137] (by decide +kernel)⟩
private def seal138 := pack done138.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done139 : PLift (Dead 524288 109 [524287,131071,8191,383,61,1663,37591,263167]) := ⟨replay [] (by decide +kernel)⟩
private def seal139 := pack done139.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done140 : PLift (Dead 1048574 105 [1048573,262111,37591,1663,257,61,383,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal140 := pack done140.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done141 : PLift (Dead 524288 104 [524287,131071,383,61,257,1663,37591,262111]) := ⟨replay [seal140] (by decide +kernel)⟩
private def seal141 := pack done141.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done142 : PLift (Dead 131072 80 [131071,8191,383,61,257,1663,37591]) := ⟨replay [seal139,seal141] (by decide +kernel)⟩
private def seal142 := pack done142.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done143 : PLift (Dead 37592 63 [37591,1663,257,61,383,8191]) := ⟨replay [seal142] (by decide +kernel)⟩
private def seal143 := pack done143.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done144 : PLift (Dead 1048448 93 [1048447,31231,1663,257,37,127,383,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal144 := pack done144.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done145 : PLift (Dead 1664 47 [1663,257,37,61,127,383]) := ⟨replay [seal143,seal144] (by decide +kernel)⟩
private def seal145 := pack done145.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done146 : PLift (Dead 2405792 93 [2405791,131071,1531,13,61,16447,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal146 := pack done146.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done147 : PLift (Dead 37592 51 [37591,1531,13,61,16447]) := ⟨replay [seal146] (by decide +kernel)⟩
private def seal147 := pack done147.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done148 : PLift (Dead 1532 42 [1531,257,13,37,61,127]) := ⟨replay [seal147] (by decide +kernel)⟩
private def seal148 := pack done148.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done149 : PLift (Dead 37592 52 [37591,311,61,257,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal149 := pack done149.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done150 : PLift (Dead 258 33 [257,3,13,37,61,127]) := ⟨replay [seal113,seal117,seal120,seal123,seal124,seal127,seal128,seal138,seal145,seal148,seal149] (by decide +kernel)⟩
private def seal150 := pack done150.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done151 : PLift (Dead 3182 51 [3181,1663,127,3,191,1951]) := ⟨replay [] (by decide +kernel)⟩
private def seal151 := pack done151.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done152 : PLift (Dead 6092 48 [6091,1951,191,13,3181]) := ⟨replay [] (by decide +kernel)⟩
private def seal152 := pack done152.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done153 : PLift (Dead 194912 86 [194911,8191,1663,191,61,6361,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal153 := pack done153.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done154 : PLift (Dead 1524 40 [1523,61,43,37,13,191]) := ⟨replay [seal152,seal153] (by decide +kernel)⟩
private def seal154 := pack done154.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done155 : PLift (Dead 2795522 112 [2795521,1048573,131071,16381,13,191,1951,56767]) := ⟨replay [] (by decide +kernel)⟩
private def seal155 := pack done155.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done156 : PLift (Dead 524288 109 [524287,56767,1951,191,13,127,5503,16381,131071]) := ⟨replay [seal155] (by decide +kernel)⟩
private def seal156 := pack done156.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done157 : PLift (Dead 131072 92 [131071,15607,5503,127,13,191,8191,56767]) := ⟨replay [] (by decide +kernel)⟩
private def seal157 := pack done157.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done158 : PLift (Dead 56768 75 [56767,8191,191,13,127,5503,15607]) := ⟨replay [seal157] (by decide +kernel)⟩
private def seal158 := pack done158.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done159 : PLift (Dead 8192 66 [8191,1951,191,13,127,887,5503]) := ⟨replay [seal156,seal158] (by decide +kernel)⟩
private def seal159 := pack done159.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done160 : PLift (Dead 131072 59 [131071,887,127,61,191,1117]) := ⟨replay [] (by decide +kernel)⟩
private def seal160 := pack done160.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done161 : PLift (Dead 888 41 [887,127,61,43,13,191]) := ⟨replay [seal159,seal160] (by decide +kernel)⟩
private def seal161 := pack done161.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done162 : PLift (Dead 262112 82 [262111,15607,191,13,37,43,761,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal162 := pack done162.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done163 : PLift (Dead 131072 77 [131071,8191,761,43,37,13,191,15607]) := ⟨replay [seal162] (by decide +kernel)⟩
private def seal163 := pack done163.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done164 : PLift (Dead 131072 82 [131071,1951,191,43,761,8191,123127]) := ⟨replay [] (by decide +kernel)⟩
private def seal164 := pack done164.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done165 : PLift (Dead 8192 57 [8191,761,43,37,13,191,1951]) := ⟨replay [seal163,seal164] (by decide +kernel)⟩
private def seal165 := pack done165.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done166 : PLift (Dead 762 39 [761,61,43,37,13,191]) := ⟨replay [seal165] (by decide +kernel)⟩
private def seal166 := pack done166.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done167 : PLift (Dead 192 38 [191,3,13,37,43,61,127]) := ⟨replay [seal151,seal154,seal161,seal166] (by decide +kernel)⟩
private def seal167 := pack done167.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done168 : PLift (Dead 15608 63 [15607,6121,1031,103,37,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal168 := pack done168.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done169 : PLift (Dead 6122 47 [6121,1951,1031,103,37]) := ⟨replay [seal168] (by decide +kernel)⟩
private def seal169 := pack done169.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done170 : PLift (Dead 16382 59 [16381,3547,43,61,103,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal170 := pack done170.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done171 : PLift (Dead 8192 57 [8191,3547,43,61,103,6121]) := ⟨replay [seal170] (by decide +kernel)⟩
private def seal171 := pack done171.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done172 : PLift (Dead 3062 41 [3061,887,103,61,43]) := ⟨replay [seal171] (by decide +kernel)⟩
private def seal172 := pack done172.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done173 : PLift (Dead 8192 59 [8191,1951,887,103,43,3061]) := ⟨replay [] (by decide +kernel)⟩
private def seal173 := pack done173.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done174 : PLift (Dead 524288 107 [524287,131071,823,61,43,16381,56821,391711]) := ⟨replay [] (by decide +kernel)⟩
private def seal174 := pack done174.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done175 : PLift (Dead 4194272 110 [4194271,283111,56821,16381,61,12241,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal175 := pack done175.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done176 : PLift (Dead 131072 83 [131071,12241,823,61,43,16381,56821]) := ⟨replay [seal174,seal175] (by decide +kernel)⟩
private def seal176 := pack done176.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done177 : PLift (Dead 12242 62 [12241,7103,823,61,43,8191]) := ⟨replay [seal176] (by decide +kernel)⟩
private def seal177 := pack done177.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done178 : PLift (Dead 131072 89 [131071,20983,8191,37,823,12241,24571]) := ⟨replay [] (by decide +kernel)⟩
private def seal178 := pack done178.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done179 : PLift (Dead 524288 110 [524287,131071,8191,37,823,6143,24481,167863]) := ⟨replay [] (by decide +kernel)⟩
private def seal179 := pack done179.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done180 : PLift (Dead 20984 70 [20983,8191,37,823,6143,12241]) := ⟨replay [seal178,seal179] (by decide +kernel)⟩
private def seal180 := pack done180.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done181 : PLift (Dead 131072 94 [131071,16381,37,43,823,6143,12241,31231]) := ⟨replay [] (by decide +kernel)⟩
private def seal181 := pack done181.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done182 : PLift (Dead 24572 70 [24571,12241,823,61,43,37,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal182 := pack done182.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done183 : PLift (Dead 24482 69 [24481,6143,823,61,43,37,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal183 := pack done183.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done184 : PLift (Dead 12242 67 [12241,6143,823,61,43,37,8191]) := ⟨replay [seal180,seal181,seal182,seal183] (by decide +kernel)⟩
private def seal184 := pack done184.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done185 : PLift (Dead 4194272 129 [4194271,1048447,31231,3,5503,24481,1048573,3897721]) := ⟨replay [] (by decide +kernel)⟩
private def seal185 := pack done185.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done186 : PLift (Dead 524288 109 [524287,31231,823,37,3,5503,8191,24481,131071]) := ⟨replay [seal185] (by decide +kernel)⟩
private def seal186 := pack done186.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done187 : PLift (Dead 524288 114 [524287,131071,24481,5503,3,37,823,31231,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal187 := pack done187.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done188 : PLift (Dead 131072 90 [131071,24481,8191,5503,3,37,823,31231]) := ⟨replay [seal186,seal187] (by decide +kernel)⟩
private def seal188 := pack done188.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done189 : PLift (Dead 131072 84 [131071,16381,5503,3,37,61,823,97927]) := ⟨replay [] (by decide +kernel)⟩
private def seal189 := pack done189.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done190 : PLift (Dead 60902 65 [60901,12241,61,3,5503,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal190 := pack done190.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done191 : PLift (Dead 16382 64 [16381,5503,3,37,61,823,12241]) := ⟨replay [seal189,seal190] (by decide +kernel)⟩
private def seal191 := pack done191.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done192 : PLift (Dead 783422 112 [783421,14207,8191,5503,61,823,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal192 := pack done192.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done193 : PLift (Dead 262112 92 [262111,14207,5503,61,823,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal193 := pack done193.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done194 : PLift (Dead 14208 70 [14207,8191,5503,61,823,12241]) := ⟨replay [seal192,seal193] (by decide +kernel)⟩
private def seal194 := pack done194.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done195 : PLift (Dead 12242 63 [12241,823,61,37,3,5503,8191]) := ⟨replay [seal188,seal191,seal194] (by decide +kernel)⟩
private def seal195 := pack done195.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done196 : PLift (Dead 7104 55 [7103,5503,61,823,6121]) := ⟨replay [] (by decide +kernel)⟩
private def seal196 := pack done196.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done197 : PLift (Dead 131072 87 [131071,12241,823,37,5503,6143,31231]) := ⟨replay [] (by decide +kernel)⟩
private def seal197 := pack done197.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done198 : PLift (Dead 12242 61 [12241,823,61,37,5503,6143]) := ⟨replay [seal197] (by decide +kernel)⟩
private def seal198 := pack done198.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done199 : PLift (Dead 974432 97 [974431,8191,6121,61,5503,6143,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal199 := pack done199.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done200 : PLift (Dead 8192 73 [8191,6121,823,61,37,5503,6143]) := ⟨replay [seal199] (by decide +kernel)⟩
private def seal200 := pack done200.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done201 : PLift (Dead 131072 77 [131071,12241,37,4937,8191,20983]) := ⟨replay [] (by decide +kernel)⟩
private def seal201 := pack done201.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done202 : PLift (Dead 12242 57 [12241,61,43,37,4937,8191]) := ⟨replay [seal201] (by decide +kernel)⟩
private def seal202 := pack done202.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done203 : PLift (Dead 12242 57 [12241,823,43,3,4513,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal203 := pack done203.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done204 : PLift (Dead 131072 81 [131071,823,61,37,4127,8191,97927]) := ⟨replay [] (by decide +kernel)⟩
private def seal204 := pack done204.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done205 : PLift (Dead 12242 61 [12241,823,61,37,4127,8191]) := ⟨replay [seal204] (by decide +kernel)⟩
private def seal205 := pack done205.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done206 : PLift (Dead 524288 101 [524287,31231,6361,3061,823,3,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal206 := pack done206.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done207 : PLift (Dead 131072 65 [131071,823,61,3,12241,50893]) := ⟨replay [] (by decide +kernel)⟩
private def seal207 := pack done207.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done208 : PLift (Dead 6122 43 [6121,823,61,3,3181]) := ⟨replay [seal207] (by decide +kernel)⟩
private def seal208 := pack done208.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done209 : PLift (Dead 3062 41 [3061,823,61,43,37,3]) := ⟨replay [seal177,seal184,seal195,seal196,seal198,seal200,seal202,seal203,seal205,seal206,seal208] (by decide +kernel)⟩
private def seal209 := pack done209.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done210 : PLift (Dead 131072 89 [131071,8191,823,37,5503,15607,73483]) := ⟨replay [] (by decide +kernel)⟩
private def seal210 := pack done210.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done211 : PLift (Dead 16382 69 [16381,823,37,3,1531,5503,15607]) := ⟨replay [] (by decide +kernel)⟩
private def seal211 := pack done211.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done212 : PLift (Dead 14208 72 [14207,5503,1531,823,1951,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal212 := pack done212.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done213 : PLift (Dead 8192 65 [8191,1951,823,37,3,1531,5503]) := ⟨replay [seal210,seal211,seal212] (by decide +kernel)⟩
private def seal213 := pack done213.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done214 : PLift (Dead 131072 83 [131071,8191,823,37,1531,4127,15607]) := ⟨replay [] (by decide +kernel)⟩
private def seal214 := pack done214.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done215 : PLift (Dead 1048574 103 [1048573,1951,823,3,1531,3181,131071,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal215 := pack done215.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done216 : PLift (Dead 131072 76 [131071,3181,1531,3,823,1951,8191]) := ⟨replay [seal215] (by decide +kernel)⟩
private def seal216 := pack done216.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done217 : PLift (Dead 3182 46 [3181,1531,3,823,1951]) := ⟨replay [seal216] (by decide +kernel)⟩
private def seal217 := pack done217.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done218 : PLift (Dead 1952 45 [1951,823,43,37,3,1531]) := ⟨replay [seal213,seal214,seal217] (by decide +kernel)⟩
private def seal218 := pack done218.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done219 : PLift (Dead 1532 40 [1531,3,37,43,61,823]) := ⟨replay [seal209,seal218] (by decide +kernel)⟩
private def seal219 := pack done219.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done220 : PLift (Dead 524288 95 [524287,8191,1031,383,37,823,1951,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal220 := pack done220.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done221 : PLift (Dead 8192 59 [8191,1031,383,37,823,1951]) := ⟨replay [seal220] (by decide +kernel)⟩
private def seal221 := pack done221.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done222 : PLift (Dead 824 38 [823,61,43,37,3,383]) := ⟨replay [seal219,seal221] (by decide +kernel)⟩
private def seal222 := pack done222.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done223 : PLift (Dead 8192 52 [8191,1531,61,617,3181]) := ⟨replay [] (by decide +kernel)⟩
private def seal223 := pack done223.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done224 : PLift (Dead 48992 58 [48991,2467,61,43,37,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal224 := pack done224.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done225 : PLift (Dead 1532 38 [1531,37,43,61,617]) := ⟨replay [seal223,seal224] (by decide +kernel)⟩
private def seal225 := pack done225.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done226 : PLift (Dead 618 36 [617,61,43,37,383]) := ⟨replay [seal225] (by decide +kernel)⟩
private def seal226 := pack done226.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done227 : PLift (Dead 5504 45 [5503,383,3,37,103,487]) := ⟨replay [] (by decide +kernel)⟩
private def seal227 := pack done227.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done228 : PLift (Dead 8192 53 [8191,383,3,103,487,6361]) := ⟨replay [] (by decide +kernel)⟩
private def seal228 := pack done228.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done229 : PLift (Dead 131072 91 [131071,15583,103,383,8191,24571,50893]) := ⟨replay [] (by decide +kernel)⟩
private def seal229 := pack done229.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done230 : PLift (Dead 8192 63 [8191,3181,383,103,487,6143]) := ⟨replay [seal229] (by decide +kernel)⟩
private def seal230 := pack done230.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done231 : PLift (Dead 6362 51 [6361,383,103,487,6143]) := ⟨replay [] (by decide +kernel)⟩
private def seal231 := pack done231.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done232 : PLift (Dead 5844 41 [5843,103,383,3181]) := ⟨replay [] (by decide +kernel)⟩
private def seal232 := pack done232.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done233 : PLift (Dead 8192 53 [8191,487,103,43,37,3,1531]) := ⟨replay [] (by decide +kernel)⟩
private def seal233 := pack done233.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done234 : PLift (Dead 488 38 [487,103,43,37,3,383]) := ⟨replay [seal227,seal228,seal230,seal231,seal232,seal233] (by decide +kernel)⟩
private def seal234 := pack done234.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done235 : PLift (Dead 384 35 [383,3,37,43,61,103]) := ⟨replay [seal169,seal172,seal173,seal222,seal226,seal234] (by decide +kernel)⟩
private def seal235 := pack done235.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done236 : PLift (Dead 888 32 [887,103,61,257]) := ⟨replay [] (by decide +kernel)⟩
private def seal236 := pack done236.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done237 : PLift (Dead 786272 99 [786271,131071,8191,823,61,37,257,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal237 := pack done237.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done238 : PLift (Dead 131072 75 [131071,8191,823,61,37,257,24571]) := ⟨replay [seal237] (by decide +kernel)⟩
private def seal238 := pack done238.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done239 : PLift (Dead 131072 63 [131071,4937,257,37,61,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal239 := pack done239.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done240 : PLift (Dead 824 32 [823,61,37,3,257]) := ⟨replay [seal238,seal239] (by decide +kernel)⟩
private def seal240 := pack done240.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done241 : PLift (Dead 20984 50 [20983,191,3,37,103,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal241 := pack done241.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done242 : PLift (Dead 16382 48 [16381,191,3,37,43,61,103]) := ⟨replay [] (by decide +kernel)⟩
private def seal242 := pack done242.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done243 : PLift (Dead 14208 54 [14207,191,43,61,103,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal243 := pack done243.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done244 : PLift (Dead 4194272 102 [4194271,13183,191,3,37,43,61,524221,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal244 := pack done244.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done245 : PLift (Dead 1048574 97 [1048573,524221,131071,61,43,37,3,191,13183]) := ⟨replay [seal244] (by decide +kernel)⟩
private def seal245 := pack done245.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done246 : PLift (Dead 524288 96 [524287,13183,191,3,37,43,61,131071,524221]) := ⟨replay [seal245] (by decide +kernel)⟩
private def seal246 := pack done246.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done247 : PLift (Dead 4194272 114 [4194271,262111,13183,191,3,37,43,499711,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal247 := pack done247.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done248 : PLift (Dead 499712 89 [499711,131071,43,37,3,191,13183,262111]) := ⟨replay [seal247] (by decide +kernel)⟩
private def seal248 := pack done248.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done249 : PLift (Dead 262112 76 [262111,13183,191,3,37,43,61,131071]) := ⟨replay [seal246,seal248] (by decide +kernel)⟩
private def seal249 := pack done249.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done250 : PLift (Dead 131072 71 [131071,8191,61,43,37,3,191,13183]) := ⟨replay [seal249] (by decide +kernel)⟩
private def seal250 := pack done250.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done251 : PLift (Dead 8192 47 [8191,103,61,43,37,3,191]) := ⟨replay [seal241,seal242,seal243,seal250] (by decide +kernel)⟩
private def seal251 := pack done251.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done252 : PLift (Dead 24572 47 [24571,191,37,43,61,103]) := ⟨replay [] (by decide +kernel)⟩
private def seal252 := pack done252.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done253 : PLift (Dead 192 34 [191,3,37,43,61,103]) := ⟨replay [seal251,seal252] (by decide +kernel)⟩
private def seal253 := pack done253.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done254 : PLift (Dead 104 28 [103,61,43,37,3,3]) := ⟨replay [seal235,seal236,seal240,seal253] (by decide +kernel)⟩
private def seal254 := pack done254.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done255 : PLift (Dead 8192 62 [8191,6143,1951,2063,7591]) := ⟨replay [] (by decide +kernel)⟩
private def seal255 := pack done255.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done256 : PLift (Dead 262112 90 [262111,9343,6143,1663,61,2063,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal256 := pack done256.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done257 : PLift (Dead 8192 61 [8191,2063,73,61,1663,6143]) := ⟨replay [seal256] (by decide +kernel)⟩
private def seal257 := pack done257.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done258 : PLift (Dead 15608 61 [15607,8191,1663,3,3,43,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal258 := pack done258.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done259 : PLift (Dead 1606784 108 [1606783,262111,131071,3,3,1663,249727,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal259 := pack done259.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done260 : PLift (Dead 1048574 102 [1048573,262111,131071,3,3,1663,12553,249727]) := ⟨replay [] (by decide +kernel)⟩
private def seal260 := pack done260.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done261 : PLift (Dead 131072 70 [131071,8191,1951,3,3,1663,12553]) := ⟨replay [seal259,seal260] (by decide +kernel)⟩
private def seal261 := pack done261.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done262 : PLift (Dead 131072 89 [131071,24571,1663,73,1951,8191,33023]) := ⟨replay [] (by decide +kernel)⟩
private def seal262 := pack done262.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done263 : PLift (Dead 524288 103 [524287,25111,8191,1951,3,1663,24571,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal263 := pack done263.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done264 : PLift (Dead 131072 84 [131071,24571,1663,3,1951,8191,25111]) := ⟨replay [seal263] (by decide +kernel)⟩
private def seal264 := pack done264.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done265 : PLift (Dead 24572 64 [24571,1663,3,43,73,1951,8191]) := ⟨replay [seal262,seal264] (by decide +kernel)⟩
private def seal265 := pack done265.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done266 : PLift (Dead 16382 63 [16381,6143,1663,3,43,73,1951]) := ⟨replay [] (by decide +kernel)⟩
private def seal266 := pack done266.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done267 : PLift (Dead 15608 65 [15607,6143,1663,3,43,73,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal267 := pack done267.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done268 : PLift (Dead 6144 49 [6143,1663,3,43,73,1951]) := ⟨replay [seal265,seal266,seal267] (by decide +kernel)⟩
private def seal268 := pack done268.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done269 : PLift (Dead 33810432 114 [33810431,131071,73,3,1663,16381,249727,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal269 := pack done269.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done270 : PLift (Dead 33548288 114 [33548287,131071,73,3,3,1663,5503,249727,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal270 := pack done270.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done271 : PLift (Dead 1048574 103 [1048573,249727,16381,5503,1663,3,3,73,131071]) := ⟨replay [seal269,seal270] (by decide +kernel)⟩
private def seal271 := pack done271.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done272 : PLift (Dead 524288 102 [524287,131071,73,3,3,1663,5503,16381,249727]) := ⟨replay [seal271] (by decide +kernel)⟩
private def seal272 := pack done272.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done273 : PLift (Dead 131072 76 [131071,1951,73,3,3,1663,5503,16381]) := ⟨replay [seal272] (by decide +kernel)⟩
private def seal273 := pack done273.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done274 : PLift (Dead 16382 59 [16381,5503,1663,3,3,73,1951]) := ⟨replay [seal273] (by decide +kernel)⟩
private def seal274 := pack done274.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done275 : PLift (Dead 4194272 121 [4194271,2096893,524287,15607,5503,3,3,73,3405823]) := ⟨replay [] (by decide +kernel)⟩
private def seal275 := pack done275.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done276 : PLift (Dead 1048448 104 [1048447,131071,73,3,3,1663,5503,15607,524287]) := ⟨replay [seal275] (by decide +kernel)⟩
private def seal276 := pack done276.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done277 : PLift (Dead 499424 83 [499423,5503,1663,3,3,73,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal277 := pack done277.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done278 : PLift (Dead 131072 78 [131071,8191,73,3,3,1663,5503,15607]) := ⟨replay [seal276,seal277] (by decide +kernel)⟩
private def seal278 := pack done278.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done279 : PLift (Dead 15608 61 [15607,5503,1663,3,3,73,8191]) := ⟨replay [seal278] (by decide +kernel)⟩
private def seal279 := pack done279.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done280 : PLift (Dead 2096894 106 [2096893,524287,131071,1663,3,73,1951,264127]) := ⟨replay [] (by decide +kernel)⟩
private def seal280 := pack done280.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done281 : PLift (Dead 131072 73 [131071,4127,1663,3,73,1951,8191]) := ⟨replay [seal280] (by decide +kernel)⟩
private def seal281 := pack done281.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done282 : PLift (Dead 8192 56 [8191,1951,73,3,1663,4127]) := ⟨replay [seal281] (by decide +kernel)⟩
private def seal282 := pack done282.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done283 : PLift (Dead 1952 38 [1951,73,43,3,3,1663]) := ⟨replay [seal258,seal261,seal268,seal274,seal279,seal282] (by decide +kernel)⟩
private def seal283 := pack done283.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done284 : PLift (Dead 1152 33 [1151,13,43,61,73]) := ⟨replay [] (by decide +kernel)⟩
private def seal284 := pack done284.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done285 : PLift (Dead 1118 27 [1117,3,3,61,73]) := ⟨replay [] (by decide +kernel)⟩
private def seal285 := pack done285.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done286 : PLift (Dead 1952 34 [1951,73,13,3,1031]) := ⟨replay [] (by decide +kernel)⟩
private def seal286 := pack done286.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done287 : PLift (Dead 1032 29 [1031,3,13,61,73]) := ⟨replay [seal286] (by decide +kernel)⟩
private def seal287 := pack done287.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done288 : PLift (Dead 74 26 [73,61,43,13,3,3]) := ⟨replay [seal255,seal257,seal283,seal284,seal285,seal287] (by decide +kernel)⟩
private def seal288 := pack done288.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done289 : PLift (Dead 8192 49 [8191,1663,61,71,3181]) := ⟨replay [] (by decide +kernel)⟩
private def seal289 := pack done289.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done290 : PLift (Dead 44 25 [3,3,13,37,43,61]) := ⟨replay [seal99,seal105,seal150,seal167,seal254,seal288,seal289] (by decide +kernel)⟩
private def seal290 := pack done290.down

private theorem no_solution : Dead 44 25 [3,3,13,37,43,61] := seal290.dead

theorem root_implies_leaf (dead : Dead 44 25 [3,3,13,37,43,61]) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro Q primes ha below near
  apply dead Q
  refine ⟨fun q hq => ⟨(primes q hq).1, by have := (primes q hq).2.1; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q h hq
    have := (primes q hq).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro q h hq
    have := (primes q hq).2.2
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at h
    omega
  · intro q hq
    have := (primes q hq).2.1
    omega
  · obtain ⟨a,ha⟩ := ha
    have e : ([3,3,13,37,43,61] : List ℕ).prod = 11354967 := by decide
    exact ⟨a, by rw [e]; exact ha⟩
  · have e : 3*([3,3,13,37,43,61] : List ℕ).prod = 34064901 := by decide
    rw [e]
    change 33554432*(∏ q ∈ Q,(q+1)) < 34064901*∏ q ∈ Q,q
    change 2^25*(∏ q ∈ Q,(q+1)) < 3*11354967*(∏ q ∈ Q,q) at below
    omega
  · have e : 3*([3,3,13,37,43,61] : List ℕ).prod = 34064901 := by decide
    rw [e]
    change 2^64*34064901*(∏ q ∈ Q,q) ≤ (2^64+1)*33554432*∏ q ∈ Q,(q+1)
    change 2^256*(3*11354967)*(∏ q ∈ Q,q) ≤ (2^256+1)*(2^25)*(∏ q ∈ Q,(q+1)) at near
    change 2^25*(∏ q ∈ Q,(q+1)) < 3*11354967*(∏ q ∈ Q,q) at below
    linarith

end Supply43H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H2 :=
  Supply43H2.root_implies_leaf Supply43H2.no_solution
