import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1

/-! This is the case of @mkahugu's reduction splitting by 47/61/103 in which none of 47, 61, 103
lies in the set. The supply here is 3²·13·31·37·43, with every remaining prime above 43 and other
than 47, 61 and 103. A least remaining prime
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

namespace Supply43H4
open Finset
open scoped BigOperators

private def fixed : Finset ℕ := {47, 61, 103, 137, 547}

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
  Nat.ble 2 p && (Nat.ble L p && Nat.blt p H) && (Nat.blt 547 p || !(Nat.beq p 47 || (Nat.beq p 61 || (Nat.beq p 103 || (Nat.beq p 137 || (Nat.beq p 547))))))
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
  Nat.ble 2 p && (Nat.ble L p && Nat.blt p H) && (Nat.blt 547 p || !(Nat.beq p 47 || (Nat.beq p 61 || (Nat.beq p 103 || (Nat.beq p 137 || (Nat.beq p 547))))))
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
private def tab0 : GoodC 0 := ⟨(.node 412567 (.node 52813 (.node 5503 (.node 559 (.node 127 (.node 39 (.node 13 (.leaf 3 0x28417683051140d30c5fe4170f364cd5952040c307ff1bc1) (.leaf 3 0x12520c204432d93354c164ffacf214071548ec7c0)) (.node 73 (.leaf 3 0x11a982c0f6ada781b4540) (.node 111 (.leaf 2 0x89194744140c0b6aeb3c0) (.leaf 2 0x8d20a4f283946c40)))) (.node 283 (.node 219 (.leaf 3 0x18ff864e4124f3051bacbc0) (.node 257 (.leaf 2 0x3a2584b54c0) (.leaf 2 0x12498b0a0695e8d223e9fc0))) (.node 383 (.leaf 3 0xa4c861c4ff055b287c0) (.node 403 (.leaf 2 0x4881d405b50de7fc0) (.leaf 2 0x9103875b27fc0))))) (.node 1651 (.node 933 (.node 743 (.leaf 3 0xa0ed11c25ad4859513e6fc0) (.node 771 (.leaf 2 0x90a9e6c40) (.leaf 2 0x4cd898233400))) (.node 1117 (.leaf 3 0x7ab46b3d4306e9b4735e02800) (.node 1333 (.leaf 2 0x920e0e038186ceafc0) (.leaf 2 0x1512dd021a83f57f188032466bc0)))) (.node 3341 (.node 2483 (.leaf 3 0x5fcb0541917e8b67b1f8210f2697c0) (.node 3139 (.leaf 2 0x201a6f2114ab0695481be97c0) (.leaf 2 0x5011a3f4442181615a0407e73c0))) (.node 3967 (.leaf 3 0x22c2687c08985053573bea44900) (.node 4979 (.leaf 2 0x88621c249f43e408030282c9e9fc0) (.leaf 2 0x16d86a96af47fc44840)))))) (.node 18761 (.node 9343 (.node 7933 (.node 6277 (.leaf 3 0x204db6a82da83fa7f90410fd1125ba9fc0) (.node 7873 (.leaf 2 0x40ed0239df488b9293c0) (.leaf 2 0x153768fec37ab467bc0))) (.node 8213 (.leaf 3 0xbdb84a927d8fe0205bc430aa4693c0) (.node 8773 (.leaf 2 0xa0a96cc0c533357fa7f0276ec66abc0) (.leaf 2 0x41b3939eff225a26bc0)))) (.node 13373 (.node 12169 (.leaf 3 0x20768ce7b70a8585090b27d17930adb2abc0) (.node 12553 (.leaf 2 0x21c202c2b44c249feafc81c14a0981e63c0) (.leaf 2 0x35ab39e944daaafc0))) (.node 16447 (.leaf 3 0x2d955e618c85852991e73c7450c0) (.node 17329 (.leaf 2 0x1d136148bc0) (.leaf 2 0xc10569634951a42bfe9fcbc2c142029abf80))))) (.node 32887 (.node 24481 (.node 20659 (.leaf 3 0xaa4663d4340e36693c4c2c57c0) (.node 24257 (.leaf 2 0x754ffc2c140cec0) (.leaf 2 0x4da03aae3688eabc0))) (.node 27959 (.leaf 3 0x20c0693a1f440b8349a1f3b1410146ce8fc0) (.node 30367 (.leaf 2 0x10d5ab6858c0) (.leaf 2 0x3d53fe380c924fc0)))) (.node 48641 (.node 39727 (.leaf 3 0x730635766179ba8bc0) (.node 40807 (.leaf 2 0x821c63c0) (.leaf 2 0x1ead19cfc38b35480))) (.node 49087 (.leaf 3 0x1061b341e7c4a803380) (.node 51553 (.leaf 2 0x418d60ce8bc6e2c7fc0) (.leaf 2 0x2c2b4079ef21477c0))))))) (.node 170581 (.node 103051 (.node 72343 (.node 63487 (.node 60727 (.leaf 3 0x1309278746346bcec5418156ce6fc0) (.node 62983 (.leaf 2 0x16ca1f839277c0) (.leaf 2 0x21fe0248fc0))) (.node 70993 (.leaf 3 0x5abc1fc68282ad9ca792a3097c0) (.node 71539 (.leaf 2 0x356d6a1abcff810a0568e80) (.leaf 2 0x141020467bc0)))) (.node 94891 (.node 79573 (.leaf 3 0x34d9a0ffb14e95140ab6673c0) (.node 81601 (.leaf 2 0x354d7f605800) (.leaf 2 0x4196cd77e7630142028d9e67c0))) (.node 98047 (.leaf 3 0x834186ce8fcd4508b9196a0aec0) (.node 102331 (.leaf 2 0x6c9af2c06280) (.leaf 2 0x90b0ab664fc0))))) (.node 125857 (.node 114049 (.node 106483 (.leaf 3 0x298193f8225895f1c3b80) (.node 106873 (.leaf 2 0x3d5a1e25227fc0) (.leaf 2 0x18f31a3483c0))) (.node 120523 (.leaf 3 0x1aa8191633f978c05081215a26d01fe5fc0) (.node 121453 (.leaf 2 0x5092a4a0f9afb614b6700) (.leaf 2 0x996ecf7c1a2ea6683c0)))) (.node 141943 (.node 131071 (.leaf 3 0x13c890505b573de1f1613a73c0) (.node 138619 (.leaf 2 0x73c50502a1814d5eafc0) (.leaf 2 0x32180cd1e77e541926680))) (.node 159133 (.leaf 3 0xd9d0fb1cdbaaff620d5b263c0) (.node 163189 (.leaf 2 0x16af343a80) (.leaf 2 0x934fac6b4600)))))) (.node 289591 (.node 240973 (.node 206281 (.node 189281 (.leaf 3 0x3d5e4d51db67a080b3667fc0) (.node 194437 (.leaf 2 0xd01a6b12bba6bc0) (.leaf 2 0x20f7e8b1b26fc0))) (.node 213347 (.leaf 3 0xfb5ab31f6c1643a182347a1f3383534349e80) (.node 223453 (.leaf 2 0x2c2668fcc18735b365fc0) (.leaf 2 0x584d4890da5700)))) (.node 254851 (.node 242911 (.leaf 3 0x834180d27a2fb90b2dd39fc185bc0) (.node 253951 (.leaf 2 0x16f5811c1baa7c0) (.leaf 2 0x10a101737f230a08064334a927e7fc0))) (.node 263167 (.leaf 3 0x218a2472dfc028ec83c9d27e2e1b36640) (.node 268567 (.leaf 2 0x6dd2fe4186fc0) (.leaf 2 0x264c91e25c0))))) (.node 341119 (.node 318253 (.node 300103 (.leaf 3 0x234ffae43057d4342a5bc0) (.node 316381 (.leaf 2 0x563673f70c7300) (.leaf 2 0x741b4286f47e721606580))) (.node 338539 (.leaf 3 0xa55f85b563f80d5b25fc0) (.node 340861 (.leaf 2 0x428d9368f35ea19a464a9b407e5bc0) (.leaf 2 0x19a32bea18870568e6bc0)))) (.node 388747 (.node 379471 (.leaf 3 0xa8708f01ed599f5ab1c12164e73c0) (.node 379553 (.leaf 2 0x86a0e53f858d4c0e6bc0) (.leaf 2 0x6daa34854e4fd1f85b8ec5600))) (.node 398653 (.leaf 3 0x2190d0a8693e9fd04196a94f8c245bc0) (.node 401749 (.leaf 2 0xdba6fdfd19b6740) (.leaf 2 0xaa3c3814164e7bc0)))))))) (.node 1354153 (.node 803497 (.node 581591 (.node 524221 (.node 456193 (.node 427531 (.leaf 3 0x459959cf6625b74bfe208e35700) (.node 432233 (.leaf 2 0xeaa8c132740) (.leaf 2 0xdb257f210747d023abec0))) (.node 507811 (.leaf 3 0x1533e3941fb64ffe5b079c0) (.node 509857 (.leaf 2 0x2dd41ed0f8635667c0) (.leaf 2 0x4ebf40e01c164e63c0)))) (.node 572311 (.node 537133 (.leaf 3 0x73c0e19038289d4f843818b7687c0) (.node 567943 (.leaf 2 0x4ab07e47b44c0) (.leaf 2 0x1ad59bfef0634540))) (.node 574801 (.leaf 3 0x20c9af50d0613c2e460282c9e40) (.node 579109 (.leaf 2 0x10b265ff8f192480) (.leaf 2 0xe1648e77f689b54e4e5fc0))))) (.node 754447 (.node 677077 (.node 599549 (.leaf 3 0x63e7d876699f7e86000) (.node 630491 (.leaf 2 0x5ab4482ba257c0) (.leaf 2 0x3d5a9263463c0))) (.node 699007 (.leaf 3 0x875b039df0410f354afa141a2580) (.node 724963 (.leaf 2 0x2d94bea00692a6fc0) (.leaf 2 0xa0bd1f297c3c57c0)))) (.node 778399 (.node 758941 (.leaf 3 0x217c58485e8e7fe59192480) (.node 776221 (.leaf 2 0xaf06b5065fc0) (.leaf 2 0x1eb265bc7a2c77096ae6fc0))) (.node 783487 (.leaf 3 0x8505d239df37434a6727350c36640) (.node 797179 (.leaf 2 0x5beb22c83c0) (.leaf 2 0x1501d239ff5071b24fc0)))))) (.node 1044067 (.node 912379 (.node 851863 (.node 825019 (.leaf 3 0x16aaa2207b103883c0) (.node 825343 (.leaf 2 0x2382467c0) (.leaf 2 0x5cdc33cc7daa67c0))) (.node 855061 (.leaf 3 0xb549f9f0a14f7d0b5b25fc0) (.node 892351 (.leaf 2 0xb5620052c0) (.leaf 2 0xbf9b45daa5bc0)))) (.node 1015423 (.node 964171 (.leaf 3 0x1a4e9209820c0) (.node 1007491 (.leaf 2 0xa81b38593e57d31f20366c0) (.leaf 2 0x86f1b86b565bc0))) (.node 1019519 (.leaf 3 0x30f8b4bac31a277c0) (.node 1040257 (.leaf 2 0xe844180) (.leaf 2 0x31751813a8fc0))))) (.node 1157341 (.node 1106947 (.node 1048573 (.leaf 3 0xb1613a0f09e356c9cff879257c0) (.node 1052287 (.leaf 2 0x16a8acff9c4320cb669fc0) (.leaf 2 0x1a26be3091b263c0))) (.node 1135501 (.leaf 3 0x61cd59cf9530fced5cf905980) (.node 1149457 (.leaf 2 0x5ba6bc74076999494203e6fc0) (.leaf 2 0xd122041c0)))) (.node 1200631 (.node 1169683 (.leaf 3 0xec96f5471c2df6c286bc0) (.node 1195813 (.leaf 2 0x90a0b3679df07b8fdb257c0) (.leaf 2 0x366ca7c163007b566bc0))) (.node 1270531 (.leaf 3 0x9ffc3c92ffb2f90081055203e53c0) (.node 1305511 (.leaf 2 0xe79f0a831ad40593e83c0) (.leaf 2 0x90e250c10d415e5fc0))))))) (.node 2148253 (.node 1649023 (.node 1554607 (.node 1508893 (.node 1449853 (.leaf 3 0x618140c6a0fa2f5450849980c0a16e8d1e5bc0) (.node 1503743 (.leaf 2 0x754a7e0b061548e77c0) (.leaf 2 0x14aaa001b9a5fc0))) (.node 1517221 (.leaf 3 0x7ba6bc7a2fd52fe8586880) (.node 1518001 (.leaf 2 0x4927e942a164ec0) (.leaf 2 0x1239c0c4e4e00)))) (.node 1568767 (.node 1556881 (.leaf 3 0x77c23194a93ff87925bc0) (.node 1564481 (.leaf 2 0x2b46fa84900) (.leaf 2 0x7bc9f18bba8fc0))) (.node 1606783 (.leaf 3 0x20d264fddd43c07cd9cf690b35580) (.node 1637203 (.leaf 2 0x4e55c7daa6bc0) (.leaf 2 0x67d49c7040))))) (.node 1943539 (.node 1776601 (.node 1703923 (.leaf 3 0x16f3368834857a6a16b6600) (.node 1710127 (.leaf 2 0x349c8791a0a1648e67c0) (.leaf 2 0x3b66d212540))) (.node 1882723 (.leaf 3 0x668e91418aa3bb3dfdd06940) (.node 1900831 (.leaf 2 0x4eee70ab5540) (.leaf 2 0x3a9003e164cc0)))) (.node 2080387 (.node 2029567 (.leaf 3 0x28d999fdefc80c340734680) (.node 2036633 (.leaf 2 0x34507c0059aa83c0) (.leaf 2 0xc3219766c0))) (.node 2096893 (.leaf 3 0x6c97f3e15b64a7f211a1625673c0) (.node 2105087 (.leaf 2 0x83029ab9bfdfa3487c0) (.leaf 2 0xd7d8b65640)))))) (.node 2611261 (.node 2401151 (.node 2318053 (.node 2271001 (.leaf 3 0x42c29413cafd3a4416175c8840) (.node 2289247 (.leaf 2 0x1df0e18f1315a4e67c0) (.leaf 2 0x4ab1b28e9257c0))) (.node 2373247 (.leaf 3 0x33e3c2887ce0a3c53c0) (.node 2397623 (.leaf 2 0x92e0e927bc0) (.leaf 2 0x42891cb7c383037c568fc0)))) (.node 2527681 (.node 2460653 (.leaf 3 0x730e30d424283cdfdc3880) (.node 2522347 (.leaf 2 0x3a224486adaa66e57c0) (.leaf 2 0x19ff871b257c0))) (.node 2546053 (.leaf 3 0x26e95f7e8b05859b398fa221d25c0) (.node 2547583 (.leaf 2 0x6ef3dc5b4600) (.leaf 2 0x146cf389020b6680))))) (.node 2900131 (.node 2726887 (.node 2708269 (.leaf 3 0x377bf263c49011206700) (.node 2708401 (.leaf 2 0x1a3ca18b70565fc0) (.leaf 2 0xd54ec404b508e4fc0))) (.node 2729941 (.leaf 3 0x3c995fa58bb5694091b25fc0) (.node 2795521 (.leaf 2 0x41da331ea185bc0) (.leaf 2 0x29ab798664414202c9e6fc0)))) (.node 3036001 (.node 3033451 (.leaf 3 0x131c08088e57d22b65c0) (.node 3035737 (.leaf 2 0x67fbc5100) (.leaf 2 0x15f81453c0))) (.node 3104887 (.leaf 3 0x249eeb127661030468dc0) (.node 3109213 (.leaf 2 0x5fc1a0d926bc0) (.leaf 2 0x87cc663c53c0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab1 : GoodC 3135487 := ⟨(.node 13182601 (.node 7299133 (.node 4795627 (.node 3801661 (.node 3416521 (.node 3271291 (.node 3188461 (.leaf 3 0x5e8c9f8401aeaa50459aa8fc0) (.leaf 3 0x295750713327c284fc0)) (.node 3301363 (.leaf 3 0x369c50afe1487900) (.node 3405823 (.leaf 2 0xacf4089c0) (.leaf 2 0x5fe542fd5b769bc0)))) (.node 3583351 (.node 3420253 (.leaf 3 0x3a2451aa4fd1c190a6af80) (.node 3552499 (.leaf 2 0x3ffb1ec89c0) (.leaf 2 0x63a487800))) (.node 3763369 (.leaf 3 0xe82a0a2793fe14805148940) (.node 3765229 (.leaf 2 0x52445880) (.leaf 2 0xc1b288240))))) (.node 4542001 (.node 4176649 (.node 3884767 (.leaf 3 0x3544ec2e158a3708044c0) (.node 4063201 (.leaf 2 0x80bc3c5fc0) (.leaf 2 0x1aa53d4607025fc0))) (.node 4209917 (.leaf 3 0x8768ce7e880e832468bc4d63c166cf40) (.node 4431193 (.leaf 2 0xd53bfb0296c46663c0) (.leaf 2 0xd929f61088980)))) (.node 4634551 (.node 4579327 (.leaf 3 0x282b6142563a310b5780) (.node 4632799 (.leaf 2 0x48593f10007b80) (.leaf 2 0x20ac1b393e5bc81c5bc0))) (.node 4636663 (.leaf 3 0x4671635ea18201814d5e67c0) (.node 4746493 (.leaf 2 0x1af3250852a4fc0) (.leaf 2 0x6c10e07daa6bc0)))))) (.node 6209773 (.node 5094491 (.node 5045443 (.node 4805809 (.leaf 3 0x4859394f8b0359533e3e280c36657c0) (.node 5043737 (.leaf 2 0x33ffd226a0cc0) (.leaf 2 0x151c1606f564fc0))) (.node 5062261 (.leaf 3 0x11fa2c2220c4384fc0) (.node 5090443 (.leaf 2 0x41ad4239af5e28f05480) (.leaf 2 0x23082c5fc0)))) (.node 5457817 (.node 5222737 (.leaf 3 0x2164caf91231dd5c48840) (.node 5411851 (.leaf 2 0x25849c0) (.leaf 2 0x2d939e8a59035500))) (.node 5636053 (.leaf 3 0x21614a299e6bc0b1891aa63db85380) (.node 6014971 (.leaf 2 0x22ae80cc4883c0) (.leaf 2 0x6d9c8df881aa5fc0))))) (.node 6547231 (.node 6273923 (.node 6227119 (.leaf 3 0x59b3e518b227b8edb273c0) (.node 6234049 (.leaf 2 0x6ced5031a24fc0) (.leaf 2 0xd543e08990080608d1e5bc0))) (.node 6378067 (.leaf 3 0x3d9b1f142bf6106f45c0) (.node 6428629 (.leaf 2 0x57c83380) (.leaf 2 0xd7a8635740)))) (.node 6814873 (.node 6602713 (.leaf 3 0x32fa82b4798f73e880c771810249f40) (.node 6758431 (.leaf 2 0xd64872c0) (.leaf 2 0x1309e3c6fc0))) (.node 6915697 (.leaf 3 0x545f8f4304b572ff5a2853c0) (.node 7106413 (.leaf 2 0x3aa4d4a248544d00) (.leaf 2 0x2e59239af4a248040))))))) (.node 9850061 (.node 8861161 (.node 8125441 (.node 7713091 (.node 7528417 (.leaf 3 0x6ccdce0416cba705921548cc0) (.node 7543927 (.leaf 2 0x2e048d35440) (.leaf 2 0x2164d923a49000))) (.node 8059801 (.leaf 3 0xd55bcd8f1eb0841d64f80) (.node 8117281 (.leaf 2 0x2cead1ce7be8306bc0) (.leaf 2 0xe7beb1a1ba7fc0)))) (.node 8360791 (.node 8147011 (.leaf 3 0x10234854c221820493ff51fc2c927fc0285fc0) (.node 8158177 (.leaf 2 0x405680f9ffe3614249e40) (.leaf 2 0x19031e48164e00))) (.node 8425093 (.leaf 3 0x5c78305bf04420b65c0) (.node 8593861 (.leaf 2 0x6893f740b1548f00) (.leaf 2 0x27f48835480))))) (.node 9290431 (.node 9151489 (.node 9084007 (.leaf 3 0x64c4b1213058e9b257c0) (.node 9087103 (.leaf 2 0x5fda62c2c2657c0) (.leaf 2 0x1efe6488240))) (.node 9195517 (.leaf 3 0x1a35bbb1e0a9ab91a06780) (.node 9265741 (.leaf 2 0x142d4ae63fbd22026740) (.leaf 2 0x2d5c128b088668e67c0)))) (.node 9605041 (.node 9568183 (.leaf 3 0x6db335e121e4a0d9b29e0a448840) (.node 9592741 (.leaf 2 0x73bb87b40) (.leaf 2 0x18a184fc0))) (.node 9611617 (.leaf 3 0x364a79d81a983098668e4fc0) (.node 9842611 (.leaf 2 0x2ac12164f31f827448164d40) (.leaf 2 0x55d7379f586240)))))) (.node 11600003 (.node 10444957 (.node 10207613 (.node 10104361 (.leaf 3 0x5ab9818c48984cdfd9ea6485fc0) (.node 10179223 (.leaf 2 0x6dd35fef590354c0) (.leaf 2 0x64823453c0))) (.node 10363327 (.leaf 3 0x408d1e9fd0d92e427e4877780) (.node 10438651 (.leaf 2 0x24990e32232540) (.leaf 2 0x12542ca3ac9e00)))) (.node 10834591 (.node 10577407 (.leaf 3 0x505357b20276c9dfb04340) (.node 10833247 (.leaf 2 0x7f3a4252500) (.leaf 2 0x33511d24e00))) (.node 11184127 (.leaf 3 0x1b649fa1459520b11058349f80) (.node 11598823 (.leaf 2 0x334657d49d91925fc0) (.leaf 2 0x75704334700))))) (.node 12452413 (.node 12126017 (.node 12031441 (.leaf 3 0x66ed190c998605340) (.node 12121433 (.leaf 2 0x39523be166c06657c0) (.leaf 2 0x5b253eb62c5bc0))) (.node 12143041 (.leaf 3 0x1276978d354a79fb0efb267c0) (.node 12144031 (.leaf 2 0x925c62853c0) (.leaf 2 0x6db333e3bad26106ce40)))) (.node 12855967 (.node 12535807 (.leaf 3 0x18166ce73ce2d11361c5900) (.node 12574103 (.leaf 2 0x110cd1f8818d1b263c0) (.leaf 2 0xabb2629275500))) (.node 13094461 (.leaf 3 0x24ea651a7c42b2413a77c0) (.node 13097383 (.leaf 2 0x366cbc534c891ec0) (.leaf 2 0x13e85840)))))))) (.node 20877301 (.node 16315423 (.node 15204361 (.node 13631383 (.node 13559663 (.node 13202143 (.leaf 3 0x893fef0366cd9be8e4b24657c0) (.node 13520383 (.leaf 2 0xcd36f048180) (.leaf 2 0x41e4cc7b8e31a267c0))) (.node 13572941 (.leaf 3 0x3386013f870c0) (.node 13621633 (.leaf 2 0x44a7c405980) (.leaf 2 0x4e5523f7f91a7bb4693c0)))) (.node 14165897 (.node 13663949 (.leaf 3 0x4fe8923cac6acb7843daa63c0) (.node 13679731 (.leaf 2 0x19b2c6faa5bc0) (.leaf 2 0x2141b9285780))) (.node 14304133 (.leaf 3 0x1ead1cc92d22b65ed643c943663c0) (.node 14598271 (.leaf 2 0x670b6ae4fdb22c156cf40) (.leaf 2 0x3de3909840))))) (.node 16123903 (.node 15537409 (.node 15424531 (.leaf 3 0x3ced4922bdc5a40) (.node 15425293 (.leaf 2 0x8f87096ae80) (.leaf 2 0x12d415c9fde0adb25bc0))) (.node 15574331 (.leaf 3 0x4ab6300cc7f01b0b36657c0) (.node 16121761 (.leaf 2 0x199887280) (.leaf 2 0x281a4fdf0e36740)))) (.node 16252861 (.node 16248823 (.leaf 3 0x20f6ad0fec70e19fac644473c0) (.node 16250851 (.leaf 2 0xcc6cf0682c6fc0) (.leaf 2 0x1d2bfcf161ba57c0))) (.node 16294021 (.leaf 3 0xd385084933e4186bc0) (.node 16308337 (.leaf 2 0x8668ec745180) (.leaf 2 0x160206000)))))) (.node 19060919 (.node 17967073 (.node 16842751 (.node 16646017 (.leaf 3 0xd129f0886b80ab55c0) (.node 16716121 (.leaf 2 0x72704400d265fc0) (.leaf 2 0x22fdd0c8200))) (.node 17187439 (.leaf 3 0xdb362b1645f362816166c11e6fc0) (.node 17732569 (.leaf 2 0x610dc9435500) (.leaf 2 0x726189300)))) (.node 18313951 (.node 18167671 (.leaf 3 0x12841901996d12b5500) (.node 18170893 (.leaf 2 0xc56244fc0) (.leaf 2 0x1331ddb88980))) (.node 18538423 (.leaf 3 0x48b1e4d9208d6b144053c0) (.node 18986881 (.leaf 2 0x16f4381240b6ae00) (.leaf 2 0x4921e32452267c0))))) (.node 19723873 (.node 19218643 (.node 19204183 (.leaf 3 0x1521290b57877811f5540) (.node 19211191 (.leaf 2 0x6c80bb5540) (.leaf 2 0xb56d221936640))) (.node 19682741 (.leaf 3 0x2d540ba32463eec93a55c0) (.node 19697639 (.leaf 2 0x1127fe84940) (.leaf 2 0xb9b71e86100)))) (.node 20369011 (.node 20221321 (.leaf 3 0x608d1f1c2e3c2c91edf9bc9900) (.node 20356783 (.leaf 2 0x10b9b31f91888800) (.leaf 2 0x10d78384fc0))) (.node 20711413 (.leaf 3 0x289c114a49fd92feab5100740) (.node 20726653 (.leaf 2 0x2c60871c0) (.leaf 2 0x8321a4e7bc8bf49180))))))) (.node 26404351 (.node 24260671 (.node 22368223 (.node 21667207 (.node 21346733 (.leaf 3 0xb564118a4c20d9f29f8e35500) (.node 21666487 (.leaf 2 0x19acfc9940) (.leaf 2 0x2e0c53c0))) (.node 21831583 (.leaf 3 0x5b3275a048bed162580) (.node 21839743 (.leaf 2 0xb660308d0334653c0) (.leaf 2 0xee07db24fc0)))) (.node 23197523 (.node 22544341 (.leaf 3 0x33ea4c24b6c98fe140d6af40) (.node 23095813 (.leaf 2 0x1341a04c5bc0) (.leaf 2 0x18ca088800))) (.node 24062851 (.leaf 3 0x2668a928e64b78f45b00) (.node 24140749 (.leaf 2 0x70e32404fc0) (.leaf 2 0x5d927f37288840))))) (.node 24922069 (.node 24713347 (.node 24285973 (.leaf 3 0x118a28c9ac1f36780) (.node 24288007 (.leaf 2 0x5ab470fb6740) (.leaf 2 0x9fe06140))) (.node 24887809 (.leaf 3 0x68823c512261c59c0) (.node 24901687 (.leaf 2 0x54be8e9b0465bc0) (.leaf 2 0x1abb4806980)))) (.node 25139993 (.node 25072651 (.leaf 3 0x3ba77edd0918334653d43100) (.node 25083391 (.leaf 2 0x20cdd021a124f80) (.leaf 2 0x24c040079aa87c0))) (.node 26185597 (.leaf 3 0x92b891026d1617148a3ae6ec0) (.node 26384371 (.leaf 2 0x16cc9a85a80) (.leaf 2 0xab429ab9cf3800f83018249e5fc0)))))) (.node 30411593 (.node 27359371 (.node 27137521 (.node 27045031 (.leaf 3 0x38cfe9285a946340) (.node 27095069 (.leaf 2 0xec6ac9fce45900) (.leaf 2 0x57ab0e15c8d80))) (.node 27259609 (.leaf 3 0x2d9affe1c39f2d2489c0) (.node 27351361 (.leaf 2 0xc789911b257c0) (.leaf 2 0x16cdcfc5b40)))) (.node 28594903 (.node 28332049 (.leaf 3 0xb85e90b2772865938568dc0) (.node 28386271 (.leaf 2 0x123561816156ce57c0) (.leaf 2 0x6053b399f49b124a6640))) (.node 30093697 (.leaf 3 0x83347cfd0c14ff686180) (.node 30134689 (.leaf 2 0x2391c7940) (.leaf 2 0x1028764f368dc0))))) (.node 32505727 (.node 31209763 (.node 30841243 (.leaf 3 0x7800bb54b7ce1949c4580) (.node 30852211 (.leaf 2 0x2420c734680) (.leaf 2 0x6a299889b40))) (.node 32251903 (.leaf 3 0x4d92dfe886fadabcf8e34a1c0) (.node 32493697 (.leaf 2 0x685ec8a40) (.leaf 2 0x126bf80d1b257c0)))) (.node 32620897 (.node 32580971 (.leaf 3 0x53f852dd2fe4187bc0) (.node 32612563 (.leaf 2 0x21cf8e3b257c0) (.leaf 2 0x15f204180))) (.node 33292033 (.leaf 3 0xbfa20c25015f8c35480) (.node 33410017 (.leaf 2 0x16cf26ef22dba67c0) (.leaf 2 0x2be80e35600))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab2 : GoodC 33548287 := ⟨(.node 73491217 (.node 50200573 (.node 41437453 (.node 37429697 (.node 35489791 (.node 33685247 (.node 33673201 (.leaf 3 0x41a4cb7a884226a9ff6f8348fc0) (.leaf 3 0x5aa57d340706e96f83a5540)) (.node 34372897 (.leaf 3 0x6cbb16320c0ad1c9fe805ac0) (.node 35489749 (.leaf 2 0x60db34a980) (.leaf 2 0x6a8f0a116cf80)))) (.node 37062967 (.node 36612607 (.leaf 3 0x2ca5c79ab126b814354c0) (.node 36778057 (.leaf 2 0x2d551178f1263c0) (.leaf 2 0xd41a26b1b2500))) (.node 37076773 (.leaf 3 0x8349cf7e3067d945300) (.node 37137467 (.leaf 2 0x33f8072c0) (.leaf 2 0x27e39a4279a53c0))))) (.node 39386491 (.node 38409073 (.node 38268133 (.leaf 3 0x16161a34daf0a3aa57c0) (.node 38273023 (.leaf 2 0x55030435797f2d2345bc0) (.leaf 2 0x77f164414b7663c0))) (.node 38424499 (.leaf 3 0x57de4512af09c380cb664fc0) (.node 39369457 (.leaf 2 0xd1dd44200) (.leaf 2 0x384d879c0)))) (.node 40656991 (.node 40349131 (.leaf 3 0xcd2df66c294b54f79d2086740) (.node 40407541 (.leaf 2 0x4335840385fc0) (.leaf 2 0x2346495e38164d80))) (.node 40711903 (.leaf 3 0x81e4cefd103395d0a20f5b277c0) (.node 40761331 (.leaf 2 0x24d4c0c7a80) (.leaf 2 0x3451079f28d10c11f40)))))) (.node 46396001 (.node 43622281 (.node 41780863 (.node 41759593 (.leaf 3 0x274bf936300d6af0c0aa4c0fc0) (.node 41776351 (.leaf 2 0x5ab81cb6680) (.leaf 2 0x33f480c0640))) (.node 43289347 (.leaf 3 0x1b4a5898d9602270a080) (.node 43325119 (.leaf 2 0x234629ac6880) (.leaf 2 0x3889c734640)))) (.node 45075073 (.node 43663189 (.leaf 3 0x53e2043d9dec6b00) (.node 44728351 (.leaf 2 0x16cca86b5640) (.leaf 2 0x628c304fc0))) (.node 45088639 (.leaf 3 0x14f50c2bffa86d2a67c0) (.node 46037303 (.leaf 2 0x15d5d64cf45077c0) (.leaf 2 0x3359241c4f3700))))) (.node 49765663 (.node 48572257 (.node 48498911 (.leaf 3 0xb54a7d18f22a489e3457c0) (.node 48550081 (.leaf 2 0x2af675731ecc46940) (.leaf 2 0x93771c8668e80))) (.node 49426621 (.leaf 3 0x9c9d4a1aadc78c35780) (.node 49747297 (.leaf 2 0x923c2800) (.leaf 2 0x3a4993f4791d36780)))) (.node 49816951 (.node 49803301 (.leaf 3 0x2154c110f051431a257c0) (.node 49810273 (.leaf 2 0x355385ce4d80) (.leaf 2 0x1a33c2900))) (.node 50137111 (.leaf 3 0xee98f74ad250a11bd890405bc0) (.node 50142241 (.leaf 2 0x37ef416100cd1e80) (.leaf 2 0x8508f1fa19a6700))))))) (.node 62336887 (.node 54650293 (.node 52377817 (.node 51018313 (.node 50264897 (.leaf 3 0x771b8e533a44057c0) (.node 50296369 (.leaf 2 0x2adc373680) (.leaf 2 0x24c3e68784400))) (.node 51414529 (.leaf 3 0x938a186819a327fb88cf568e40) (.node 51419959 (.leaf 2 0x1324fde89354f0cd1e5fc0) (.leaf 2 0x5fc5907100)))) (.node 54233191 (.node 52776967 (.leaf 3 0x1beddc9f43577c2800) (.node 52996483 (.leaf 2 0xd195ccc8300) (.leaf 2 0x90668fc0df9ca880))) (.node 54296437 (.leaf 3 0x6a9fcf8e097664fd8cd212440) (.node 54525523 (.leaf 2 0x6dd3ff008a4bd64d40) (.leaf 2 0x2b47d465c8b4740))))) (.node 57189367 (.node 55325761 (.node 54718963 (.leaf 3 0x1a263f8b43f0d2786a0382ca6653c0) (.node 55311881 (.leaf 2 0xd279e40cb56c0) (.leaf 2 0xfeac6900))) (.node 56747791 (.leaf 3 0xb66444541a4ed1a78955b257c0) (.node 57110527 (.leaf 2 0x130846800) (.leaf 2 0xb568c26119b25fc0)))) (.node 60219403 (.node 57319673 (.leaf 3 0x15f2d23416d5cb7120a6aec0) (.node 60173857 (.leaf 2 0xf552aec774400) (.leaf 2 0x38811d2440))) (.node 60786323 (.leaf 3 0x6887081ad20d0568f00) (.node 61704409 (.leaf 2 0x116ceebe8a2976700) (.leaf 2 0x1085e528866c0)))))) (.node 66576067 (.node 64983427 (.node 64502791 (.node 62398829 (.leaf 3 0x12402052726b0f06a80) (.node 64487743 (.leaf 2 0x1a1207a00) (.leaf 2 0x813c6940))) (.node 64751839 (.leaf 3 0x28cea4941a4c9f9f0adb263c0) (.node 64946143 (.leaf 2 0xb264fd70549340) (.leaf 2 0x6d927e04910db257c0)))) (.node 65217193 (.node 65011447 (.leaf 3 0x2d5ce15a327901f36680) (.node 65153729 (.leaf 2 0x9ad3110535677c0) (.leaf 2 0x3c07c7940))) (.node 65245249 (.leaf 3 0x3557852be807940) (.node 65268223 (.leaf 2 0x19aa75f1e124d00) (.leaf 2 0x1179f3302ab6640))))) (.node 67412647 (.node 67338211 (.node 67108351 (.leaf 3 0x2346802f226c3a7fc17c71aa67c0) (.node 67272683 (.leaf 2 0x124b79c90128334693c0) (.leaf 2 0x16c94f0091cf6740))) (.node 67362223 (.leaf 3 0x5b253f86198673f81836580) (.node 67374421 (.leaf 2 0x30244fc0) (.leaf 2 0x1b649fcda47b00)))) (.node 72631681 (.node 70914979 (.leaf 3 0x6ce5a11a6a94fa84222dea6af40) (.node 71859643 (.leaf 2 0x20d272acf1f366c0) (.leaf 2 0x231330a34600))) (.node 72683533 (.leaf 3 0x16d787c2b4789d61f2540) (.node 73225213 (.leaf 2 0x48efdee498c0) (.leaf 2 0x349e2c024014b7667c0)))))))) (.node 99676279 (.node 81650959 (.node 76808803 (.node 74135293 (.node 73566781 (.node 73546843 (.leaf 3 0x2f78a25440b07140) (.node 73556113 (.leaf 2 0xd927e97068c0) (.leaf 2 0x325c5880))) (.node 74069887 (.leaf 3 0x4357dbf94264e48600f2653c0) (.node 74125879 (.leaf 2 0xd929ef0110255c0) (.leaf 2 0x354afc060568f80)))) (.node 75938761 (.node 74424887 (.leaf 3 0xc3c6088924420b66c0) (.node 74439091 (.leaf 2 0xa92677523b3400) (.leaf 2 0x2ec97f70db9305480))) (.node 76536631 (.leaf 3 0x1da32fef17f27d118e5d2436740) (.node 76728329 (.leaf 2 0x20cd1f0fb8e1b25fc0) (.leaf 2 0x27ecc46940))))) (.node 80811781 (.node 76888351 (.node 76824031 (.leaf 3 0x68b103833fa86b80) (.node 76840327 (.leaf 2 0x1c6d8e9304657c0) (.leaf 2 0x1a8466b386ac0))) (.node 78782623 (.leaf 3 0x92b0af909b377fd7caa00) (.node 78800297 (.leaf 2 0x10b30fb5680) (.leaf 2 0xb59981545500)))) (.node 81314047 (.node 80952547 (.leaf 3 0x24a02d47b2721936680) (.node 80996851 (.leaf 2 0x49059e48080) (.leaf 2 0x34520924c0))) (.node 81354733 (.leaf 3 0x1b3dffc6837c1b1e0b2667c0) (.node 81475771 (.leaf 2 0x1594688daa5bc0) (.leaf 2 0x778c20c9080)))))) (.node 92795191 (.node 87271381 (.node 82894711 (.node 82844539 (.leaf 3 0x21420493e4b2064cda4c6880) (.node 82891411 (.leaf 2 0x182858c0) (.leaf 2 0x488835600))) (.node 85345103 (.leaf 3 0x2da83c096a40140cd1f0c06e2836600) (.node 86578651 (.leaf 2 0x346388080) (.leaf 2 0x126d3f111356c0)))) (.node 90166183 (.node 87340633 (.leaf 3 0x8568f0075915b30a1a164e00) (.node 89456671 (.leaf 2 0x1d64ec09350b2c0) (.leaf 2 0x29e9fd9145b25fc0))) (.node 92748263 (.leaf 3 0x5ab1a1a3ca8bfd821a25bc0) (.node 92785333 (.leaf 2 0x3fa1206f5653c0) (.leaf 2 0x1490468c0))))) (.node 97144447 (.node 96385507 (.node 96227519 (.leaf 3 0xd185f78250a11add41a0668e80) (.node 96251767 (.leaf 2 0x1bb547f4640) (.leaf 2 0x9b6348a40))) (.node 97034407 (.leaf 3 0x19de0c98fe8ead8a05d292680) (.node 97107853 (.leaf 2 0xd7e47300) (.leaf 2 0x4900291c2b4af80)))) (.node 99494467 (.node 98829769 (.leaf 3 0x2fe65e385b406b00) (.node 99356287 (.leaf 2 0xd176da0f01e4f40) (.leaf 2 0x10a98f802453c0))) (.node 99551743 (.leaf 3 0xa8d21c53d4d5f017c7300) (.node 99606601 (.leaf 2 0x34679e63c73c0) (.leaf 2 0x30b207940))))))) (.node 109526209 (.node 105578881 (.node 100641481 (.node 100278271 (.node 100126211 (.leaf 3 0x10ee01e159b080c0) (.node 100266031 (.leaf 2 0x21415ece73e27c701b365fc0) (.leaf 2 0x16ad816304fc0))) (.node 100535333 (.leaf 3 0xb64cfbee0e5b028410c3664fc0) (.node 100559971 (.leaf 2 0x35720143c0ceaf00) (.leaf 2 0x53387c188a80)))) (.node 102823537 (.node 102044119 (.leaf 3 0x9fa9b1a065b329ea6894a8c0) (.node 102055021 (.leaf 2 0x4abf1a0a124e4fc0) (.leaf 2 0x6eca294354c0))) (.node 104755687 (.leaf 3 0x2e5bbd2ad1c131c8240) (.node 105460807 (.leaf 2 0x14a6f1f26640) (.leaf 2 0x862a489c0))))) (.node 108690283 (.node 108161023 (.node 105603991 (.leaf 3 0x2dbaa3d6cc4c05b00) (.node 105643603 (.leaf 2 0xcc9b212680) (.leaf 2 0x5aac584940))) (.node 108380149 (.leaf 3 0x16fc8f13ffe0b5b25fc0) (.node 108592873 (.leaf 2 0x27cec9240) (.leaf 2 0x4350748fc6100)))) (.node 109311401 (.node 109051903 (.leaf 3 0x2fffe410b54b78a1389800) (.node 109265623 (.leaf 2 0x661015a06fdb15092db267c0) (.leaf 2 0x5e6287a80))) (.node 109328671 (.leaf 3 0x2ad995f52a349758c75480) (.node 109437523 (.leaf 2 0x5ab28e0088468cc0) (.leaf 2 0x2c1647080)))))) (.node 124312063 (.node 114367663 (.node 113486311 (.node 110609819 (.leaf 3 0x3bbdeac69389ec904580) (.node 113327173 (.leaf 2 0xc7ee491c0) (.leaf 2 0x217c2c4fc0))) (.node 113694967 (.leaf 3 0xa9cc2051f71d2500) (.node 114220543 (.leaf 2 0x18adfa12499c0) (.leaf 2 0xd931f004b4700)))) (.node 120553471 (.node 114625403 (.leaf 3 0x2d9b200355b1069c0) (.node 120365869 (.leaf 2 0xc1f0c8b080) (.leaf 2 0xb5788a00))) (.node 121653439 (.leaf 3 0x4c20208ee178a180) (.node 123341311 (.leaf 2 0x10d27337614ab4480) (.leaf 2 0x40fe88b4540))))) (.node 129852187 (.node 124931131 (.node 124663843 (.leaf 3 0x5130d16f0e004457c0) (.node 124798171 (.leaf 2 0x2ccd026d92b5600) (.leaf 2 0x2499e7640164cc0))) (.node 128958847 (.leaf 3 0xc0b27c7c82456cdefe1116b5500) (.node 129006853 (.leaf 2 0x1b67047c71aa5bc0) (.leaf 2 0x1f28749a80)))) (.node 130368031 (.node 129950473 (.leaf 3 0x59b3de840f5335dec6b00) (.node 130307267 (.leaf 2 0x65b33572de31f08b46c0) (.leaf 2 0x982688180))) (.node 130507427 (.leaf 3 0x123b0782a2e3d48900) (.node 130530823 (.leaf 2 0x15d5cb4b47f4400) (.leaf 2 0x56ec352253c0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab3 : GoodC 133152769 := ⟨(.node 218640853 (.node 167105401 (.node 149646017 (.node 144957731 (.node 134725567 (.node 133690741 (.node 133510141 (.leaf 3 0x27e6c1e26a64e7fa08e853565bc0) (.leaf 3 0x995fc4044cc94f8841c0)) (.node 134537341 (.leaf 3 0x173a73e6a91296a0dd4a8dce4dc0) (.node 134717377 (.leaf 2 0x419aff2c445bc0) (.leaf 2 0x110f1636600)))) (.node 141858889 (.node 134747551 (.leaf 3 0xfb499cff043d9efa01c265c0) (.node 134825983 (.leaf 2 0x1a646c8b00) (.leaf 2 0x51cbe8b280))) (.node 141944191 (.leaf 3 0x427391b5574707280) (.node 143735983 (.leaf 2 0x7d311ca6600) (.leaf 2 0x18745040))))) (.node 146982361 (.node 146407423 (.node 145344127 (.leaf 3 0x85934a8b08419e2a779375640) (.node 145393651 (.leaf 2 0x131a87ac0) (.leaf 2 0x495ee760a080))) (.node 146520607 (.leaf 3 0x80e220a99f4fac8340) (.node 146974507 (.leaf 2 0x142ef1e2440) (.leaf 2 0x12679e0d35640)))) (.node 148270519 (.node 147093559 (.leaf 3 0x13511222beb2794df1d2480) (.node 148158391 (.leaf 2 0x37e077d4a9c0) (.leaf 2 0x1240eb66c0))) (.node 148477097 (.leaf 3 0x12100c8ad9a12508100) (.node 148549867 (.leaf 2 0x6378888485cddc0) (.leaf 2 0x70444c2a36640)))))) (.node 157789993 (.node 153633391 (.node 152425561 (.node 151887871 (.leaf 3 0x60705903d134b200) (.node 152261189 (.leaf 2 0x31f810690f2667c0) (.leaf 2 0x63263fd587080))) (.node 153047683 (.leaf 3 0xe9270d5710923fa86daa67c0) (.node 153073189 (.leaf 2 0x141415a3f7ff87300) (.leaf 2 0x28405e3798f817c9325740)))) (.node 157438147 (.node 153680767 (.leaf 3 0x2df5761f24cfff132500) (.node 153784357 (.leaf 2 0x1a4e194921366c0) (.leaf 2 0x86ada00a20b080))) (.node 157557313 (.leaf 3 0x8124f5df83a2c2736421f2480) (.node 157600963 (.leaf 2 0x353443c140cd1f00) (.leaf 2 0x16aa262192b5640))))) (.node 162681451 (.node 161660593 (.node 161396527 (.leaf 3 0x1548caffc3b2cdea8b100) (.node 161454583 (.leaf 2 0x68c22d2405bc0) (.leaf 2 0xd5a70b824b6640))) (.node 161993701 (.leaf 3 0x1d7152427e8624540) (.node 162628093 (.leaf 2 0x12412fb20365c0) (.leaf 2 0x5aa53e4d121b6780)))) (.node 163932277 (.node 162852601 (.leaf 3 0x3ab5f403a4cfff1b2640) (.node 163025473 (.leaf 2 0x2d986afa445fc0) (.leaf 2 0xe2d49900))) (.node 165783073 (.leaf 3 0x363f8f1277ad9ca880) (.node 167044951 (.leaf 2 0xa4fb04a900) (.leaf 2 0x85295e785854c0))))))) (.node 199416797 (.node 192479071 (.node 184130671 (.node 174652663 (.node 173329213 (.leaf 3 0x1362614584b4d1f2480) (.node 173331967 (.leaf 2 0x32846240) (.leaf 2 0x1aaa4f354aa80))) (.node 174700543 (.leaf 3 0x290a03ce104ac0) (.node 178913281 (.leaf 2 0x50b30f0568f80) (.leaf 2 0x3bebf4e8ab40)))) (.node 185581183 (.node 184156661 (.leaf 3 0x81ea3b0d264fcd047200) (.node 185497453 (.leaf 2 0xe8e6aca8c0) (.leaf 2 0x9f2fc8240))) (.node 185944543 (.leaf 3 0x14a9dcd4121da7079c0) (.node 192285239 (.leaf 2 0x447c470c0) (.leaf 2 0x18710c974680))))) (.node 194765183 (.node 193945793 (.node 192687067 (.leaf 3 0x91826156aebaa87b00) (.node 192771013 (.leaf 2 0x123b62324c0) (.leaf 2 0x3b74389a80))) (.node 194204287 (.leaf 3 0x93c2c4a486cc60cb239a4fc0) (.node 194288377 (.leaf 2 0x15678c25680) (.leaf 2 0x12c4490355c0)))) (.node 199005823 (.node 197720077 (.leaf 3 0x8588880d85424b040) (.node 198712831 (.leaf 2 0x1cfd9264a1c0) (.leaf 2 0xced594f0e4093925fc0))) (.node 199213453 (.leaf 3 0x10a8693eb9d640d537f648380) (.node 199376509 (.leaf 2 0x678c7240) (.leaf 2 0x25e8925640)))))) (.node 209300191 (.node 201059587 (.node 200523871 (.node 199489567 (.leaf 3 0x1aeecf9053c047f4640) (.node 200277443 (.leaf 2 0xe74f44a100) (.leaf 2 0xab67db2ca4ba26fc0))) (.node 200581207 (.leaf 3 0x1a273f380d2dd31efd01e0685653c0) (.node 200801921 (.leaf 2 0x15f59ae444fc0) (.leaf 2 0x7571a4809080)))) (.node 205630693 (.node 204061441 (.leaf 3 0x489bf4212cd266461c0) (.node 204088237 (.leaf 2 0x96a41c36680) (.leaf 2 0x52b48ee836653c0))) (.node 205692391 (.leaf 3 0x37cd470aa9995f25348180) (.node 205709311 (.leaf 2 0x16f8306080) (.leaf 2 0x3d501a0b0ad1f40))))) (.node 211234699 (.node 209584531 (.node 209509171 (.leaf 3 0x1c860d0349d362b12b5500) (.node 209511391 (.leaf 2 0x1a2a238c05600) (.leaf 2 0x8e8408200))) (.node 211207981 (.leaf 3 0x49b3be828f535f022b2480) (.node 211233139 (.leaf 2 0x1c1a47a40) (.leaf 2 0x49482300)))) (.node 216954049 (.node 216299737 (.leaf 3 0x2346e7016694048240) (.node 216760361 (.leaf 2 0x1701688a80) (.leaf 2 0x1b582913b24fc0))) (.node 217971073 (.leaf 3 0xb26a609488ce3849000) (.node 218617681 (.leaf 2 0x1a3604d249a253c0) (.leaf 2 0x19a66846940)))))))) (.node 307263241 (.node 261040903 (.node 248623489 (.node 228725983 (.node 226656751 (.node 218895139 (.leaf 3 0x27ae047232504924780) (.node 221514193 (.leaf 2 0x146eea8b140) (.leaf 2 0x14f386fb97b54c0))) (.node 226972621 (.leaf 3 0x51438c9ad972070568d40) (.node 227389651 (.leaf 2 0x29aac8300) (.leaf 2 0x17b5e428124e00)))) (.node 243118501 (.node 229320521 (.leaf 3 0x24cb6458b79f4992b5780) (.node 240927811 (.leaf 2 0x81bf38b8c0) (.leaf 2 0x49223d5250a6ae40))) (.node 246720601 (.leaf 3 0x55ec99ccb08831936680) (.node 246829453 (.leaf 2 0x288fc70c0) (.leaf 2 0xce458c0))))) (.node 257917441 (.node 249596341 (.node 248735743 (.leaf 3 0x4cd5d103a6362c0c8668e5fc0) (.node 249188179 (.leaf 2 0x13113b6780) (.leaf 2 0x4e2ea4a6c9c9ec0))) (.node 249677473 (.leaf 3 0xb7c8f9b32fbb10086acc0) (.node 249678469 (.leaf 2 0xd45180) (.leaf 2 0x16fecf3f1705440)))) (.node 260045791 (.node 258643753 (.leaf 3 0xe8aa9396521437663ff803c2428d9f80) (.node 259752001 (.leaf 2 0x437c734780) (.leaf 2 0x45a9595fbbdf25b6780))) (.node 260703361 (.leaf 3 0x4e9e4d25057c202e161421a82be77c0) (.node 260896393 (.leaf 2 0x249838c692b5580) (.leaf 2 0x92702d08880)))))) (.node 290787289 (.node 269496823 (.node 267392317 (.node 266972351 (.leaf 3 0x93ad2733e801c42e6ac21e87b4440) (.node 267280009 (.leaf 2 0x27eec410057566bc0) (.leaf 2 0xa318115b253c0))) (.node 269450879 (.leaf 3 0x495c09fe540404e48164cc0) (.node 269484013 (.leaf 2 0x4fcfc7880) (.leaf 2 0x15a5673e3c07280)))) (.node 290527231 (.node 283676203 (.leaf 3 0xd2a0b85d312548b80) (.node 289789211 (.leaf 2 0x1247569091c0) (.leaf 2 0x3d8d88840))) (.node 290629939 (.leaf 3 0xb507c31ab29e99c489c0) (.node 290699263 (.leaf 2 0x10afc6b4500) (.leaf 2 0x49912448180))))) (.node 297358541 (.node 294282721 (.node 293076433 (.leaf 3 0x141d0904f30152b2440) (.node 293964721 (.leaf 2 0x2b1ae8a080) (.leaf 2 0x16aa26f87880))) (.node 296746159 (.leaf 3 0x49893b3246ac879079635500) (.node 296954003 (.leaf 2 0x65559bc49240) (.leaf 2 0x53dc2433480)))) (.node 304895377 (.node 303720121 (.leaf 3 0x4388292b6a9c23449840) (.node 303792127 (.leaf 2 0xbb428282b47d07d9444067c0) (.leaf 2 0xb9b758b94a2c0))) (.node 306151423 (.leaf 3 0x5aa7f0e4fa048080) (.node 306895553 (.leaf 2 0x53f6983c6bc0) (.leaf 2 0x13bdf9085e8e40))))))) (.node 349368961 (.node 325379281 (.node 314931853 (.node 307392853 (.node 307268023 (.leaf 3 0x2954fe14113ba86080) (.node 307323941 (.leaf 2 0x6abdb9079c0) (.leaf 2 0x2494f24b480c0))) (.node 307452961 (.leaf 3 0x1b3461c6b44ce48db54c0) (.node 312502931 (.leaf 2 0x3f074834440) (.leaf 2 0x49a38cb080)))) (.node 323257027 (.node 322714747 (.leaf 3 0x2e65c1268bf7e07940) (.node 322909057 (.leaf 2 0xa7c4240) (.leaf 2 0x13649fa58ac9880))) (.node 323809291 (.leaf 3 0xd520abe13b5558a47100) (.node 325343041 (.leaf 2 0x295b5bf42524c0) (.leaf 2 0x36ce1b287a80))))) (.node 334213699 (.node 326600797 (.node 325893121 (.leaf 3 0x767364e3c5bcd9720b65c0) (.node 326090647 (.leaf 2 0x1835849080) (.leaf 2 0x35336272700))) (.node 331566073 (.leaf 3 0xffe911291ed08b8c0) (.node 334180681 (.leaf 2 0x1e3cc734540) (.leaf 2 0x3ad41e124dc0)))) (.node 346663903 (.node 346314649 (.leaf 3 0xcabf920d96f28b980) (.node 346571443 (.leaf 2 0x134d608040) (.leaf 2 0x6ac3b8c7880))) (.node 346707937 (.leaf 3 0xc9ac69ab25b310a5600) (.node 349236889 (.leaf 2 0x248873cb180) (.leaf 2 0x485f2232680)))))) (.node 388476409 (.node 384618001 (.node 368317339 (.node 357826687 (.leaf 3 0x1a253d0a2da2805d48b00) (.node 368242801 (.leaf 2 0x18f16513013a4fc0) (.leaf 2 0x6e93f2ae08000))) (.node 371180983 (.leaf 3 0xd019f0bdf2a157d70a000) (.node 371215949 (.leaf 2 0xb2651441e0668e00) (.leaf 2 0x1113978ac4c0c0)))) (.node 387647297 (.node 385538599 (.leaf 3 0x286b54911c4d2292500) (.node 385577207 (.leaf 2 0x27d06140) (.leaf 2 0xfdb010ac4440))) (.node 388359583 (.leaf 3 0xd57915a138896f1e80137b257c0) (.node 388406593 (.leaf 2 0x1b3481a10a5740) (.leaf 2 0xd1689fc8300))))) (.node 398426407 (.node 397425661 (.node 388645603 (.leaf 3 0x357baac3d230eee48880) (.node 397353917 (.leaf 2 0x248ce5938bac0) (.leaf 2 0x214a24729e2c848aaf4657c0))) (.node 398103529 (.leaf 3 0x5f6c4583c809483263c0) (.node 398204941 (.leaf 2 0x35438fb55c0) (.leaf 2 0x186932bfba1603a4fc0)))) (.node 398979127 (.node 398534977 (.leaf 3 0xd18b210802b475904a00) (.node 398833403 (.leaf 2 0xaad7c9300) (.leaf 2 0x3b5088840))) (.node 401023261 (.leaf 3 0x8509d1cd7d7058a7ba3ea2b2680) (.node 401162407 (.leaf 2 0x71f9a4457c0) (.leaf 2 0x10b0a6afacd910124fc0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab4 : GoodC 401285281 := ⟨(.node 650511871 (.node 517304591 (.node 437528647 (.node 422572873 (.node 411360211 (.node 408146503 (.node 402569767 (.leaf 3 0x7d9e4c348a26810db5640) (.leaf 3 0xd1938036d41daa0544ba80)) (.node 408198613 (.leaf 3 0x84d60f30ee0edb253c0) (.node 411316231 (.leaf 2 0x24b0c947a46c0) (.leaf 2 0x24bd3687b00)))) (.node 419169049 (.node 418648651 (.leaf 3 0x277c7cee10249e7fe216212540) (.node 419038843 (.leaf 2 0x10ad1c1e9949900) (.leaf 2 0x2b25bcc8900))) (.node 422418061 (.leaf 3 0x293304929af9ccb040) (.node 422469631 (.leaf 2 0x1b30f1c10a5740) (.leaf 2 0x6a7720366c0))))) (.node 433753169 (.node 432589447 (.node 423404789 (.leaf 3 0x106cdfe02d5c2980) (.node 432539521 (.leaf 2 0x4d9d11a24a0c0) (.leaf 2 0x2018520b6700))) (.node 432745261 (.leaf 3 0x510b4236ab6585a40) (.node 433519987 (.leaf 2 0x4938fc08000) (.leaf 2 0x18b85880)))) (.node 436206367 (.node 435890593 (.leaf 3 0xe46c09b2afeac69c0) (.node 436204171 (.leaf 2 0x2f3ca49340) (.leaf 2 0xed194f82200))) (.node 437062817 (.leaf 3 0x9ffb82230693c633c8a2c0) (.node 437259733 (.leaf 2 0x19a6cc404853c0) (.leaf 2 0x244ef01892c0)))))) (.node 486296123 (.node 457722913 (.node 453313429 (.node 437751691 (.leaf 3 0x34067a77104669d22366c0) (.node 439092883 (.leaf 2 0xb3931e3608e00) (.leaf 2 0xbb1445cc180))) (.node 454195561 (.leaf 3 0x3c9e90812211f7f0a180) (.node 457517791 (.leaf 2 0x61d078a040) (.leaf 2 0x3ac4b11b5600)))) (.node 481589833 (.node 458543441 (.leaf 3 0x344d7f1b28ac6988280) (.node 459181381 (.leaf 2 0x2f9048900) (.leaf 2 0x4a58998c840))) (.node 481755223 (.leaf 3 0x4579244221ac8b4440) (.node 482210209 (.leaf 2 0xd1035e48080) (.leaf 2 0x19abca0c0))))) (.node 497464003 (.node 493431859 (.node 486586061 (.leaf 3 0x24a5a3a40f901a483400) (.node 493365409 (.leaf 2 0x21e86040) (.leaf 2 0x4b0c124c00))) (.node 493637791 (.leaf 3 0x2c1387c919c988280) (.node 497414857 (.leaf 2 0x18ac0781a4d40) (.leaf 2 0x34ad1f2500)))) (.node 498745207 (.node 497549299 (.leaf 3 0x1f4aa40226a6f1eb65c0) (.node 498378401 (.leaf 2 0x1a4f59296a0d80) (.leaf 2 0x32e1c9900))) (.node 499317949 (.leaf 3 0x5b360c0714082b1b24c0) (.node 515893753 (.leaf 2 0x1366fb0aa13036540) (.leaf 2 0x2680d4c90c0))))))) (.node 587921809 (.node 536866807 (.node 521426753 (.node 520022017 (.node 519568417 (.leaf 3 0x2d56066bf2cd117c2c8080) (.node 519958657 (.leaf 2 0xb56bd7f092c0) (.leaf 2 0x668fbbf192780))) (.node 521221619 (.leaf 3 0x45923bedd481b458d35700) (.node 521390497 (.leaf 2 0x5b3241248940) (.leaf 2 0x137251e36580)))) (.node 532672417 (.node 521990113 (.leaf 3 0x1c608d1d2a9c98c0) (.node 522148441 (.leaf 2 0x53c20009140) (.leaf 2 0x140c6afc7e92b1835500))) (.node 534659459 (.leaf 3 0x28b66128b3691e544fc0) (.node 534784633 (.leaf 2 0x19a8a08b40) (.leaf 2 0x25c4240))))) (.node 579825767 (.node 538973653 (.node 538770943 (.leaf 3 0x2803b206aae27522a1ba63c0) (.node 538892281 (.leaf 2 0xd12e3e48300) (.leaf 2 0x335c8087240))) (.node 562990357 (.leaf 3 0x28381246a8810022b6600) (.node 567192691 (.leaf 2 0x68a8b9522365c0) (.leaf 2 0x15aa0b22e124d80)))) (.node 581468737 (.node 581224807 (.leaf 3 0xd0e84123d06900) (.node 581376469 (.leaf 2 0x57c9e309280) (.leaf 2 0x24419fb9185680))) (.node 585628663 (.leaf 3 0xb64c78ffd22366fcb2d0b0c0) (.node 585975949 (.leaf 2 0xd568cb44467c0) (.leaf 2 0x8b6793fcc8a1a4f00)))))) (.node 612366631 (.node 593492863 (.node 592934809 (.node 588513151 (.leaf 3 0x10ee0e3d8a2099c0) (.node 588593311 (.leaf 2 0x1891291b55c0) (.leaf 2 0x1548df91994b042891e80))) (.node 593078401 (.leaf 3 0x1aba40e2be33ac882b44da3f80) (.node 593229463 (.leaf 2 0x1c76008a40) (.leaf 2 0x43b0c92b5580)))) (.node 607576063 (.node 598878017 (.leaf 3 0xa94a92611d5ab31c89a80) (.node 607551103 (.leaf 2 0x41cb84310af665bc0) (.leaf 2 0x67e009b5700))) (.node 609757867 (.leaf 3 0x57b8481d985aad455a25bc0) (.node 609924479 (.leaf 2 0x23cfe2426640) (.leaf 2 0x53c64d10b74400))))) (.node 630251053 (.node 614722687 (.node 614533783 (.leaf 3 0x3560e5711938b7bb0ab00) (.node 614592247 (.leaf 2 0x32c06000) (.leaf 2 0x249ba96232780))) (.node 614755261 (.leaf 3 0xd180225df0e0a4af80) (.node 614984023 (.leaf 2 0x3449a607180) (.leaf 2 0x2752c824480)))) (.node 646486261 (.node 645428593 (.leaf 3 0x219d88299b43be88900) (.node 645753217 (.leaf 2 0x8349d19d392db253c0) (.leaf 2 0x264cb8a200))) (.node 646864753 (.leaf 3 0x49079309daa57d52a9135540) (.node 647144809 (.leaf 2 0x3c61090c0) (.leaf 2 0x1675589880)))))))) (.node 822686581 (.node 742412413 (.node 693235723 (.node 663132511 (.node 653052677 (.node 650821613 (.leaf 3 0x3e732485fd08909265bc0) (.node 651782143 (.leaf 2 0x2887ba2876680) (.leaf 2 0x5c2e5c9ac0))) (.node 655729111 (.leaf 3 0x625372473746040) (.node 662959939 (.leaf 2 0x5aad568a42f6b0ae40) (.leaf 2 0x739172480)))) (.node 668393791 (.node 668108587 (.leaf 3 0x198b3921919038b8c0) (.node 668355859 (.leaf 2 0xfdb61e365c0) (.leaf 2 0x9b3803e900568dc0))) (.node 668477311 (.leaf 3 0x452004215a39b300fb5600) (.node 692591071 (.leaf 2 0x2f6bd5310ab666fc0) (.leaf 2 0x8124e9c5648980))))) (.node 698873023 (.node 698567329 (.node 693415843 (.leaf 3 0x1552ca442a546880) (.node 698169343 (.leaf 2 0x68d0d39fcb980) (.leaf 2 0x4ad14a6498c0))) (.node 698699431 (.leaf 3 0x16cba141bb66fbed1125500) (.node 698747893 (.leaf 2 0x142111f0a6aec0) (.leaf 2 0xb9620b65c0)))) (.node 736371659 (.node 718438333 (.leaf 3 0x49401efe066484185a40) (.node 721329463 (.leaf 2 0x5b5657d6d588b34500) (.leaf 2 0x851b339eba7c8a00))) (.node 741990497 (.leaf 3 0x92ea8ceb2e22d008000) (.node 742326847 (.leaf 2 0x10668c9fa32ac9a60bd1dc0) (.leaf 2 0x181de1035580)))))) (.node 796952311 (.node 776435617 (.node 769236001 (.node 743359207 (.leaf 3 0x92689861492ecf468c0) (.node 743857783 (.leaf 2 0x64546800) (.leaf 2 0x3067398c980))) (.node 772585441 (.leaf 3 0x32aaa129275334cab00) (.node 775881727 (.leaf 2 0x1a253e19644b080) (.leaf 2 0x2b93812356c0)))) (.node 794851327 (.node 777018103 (.leaf 3 0x21560d43412a7b272480) (.node 777156607 (.leaf 2 0x17da708880) (.leaf 2 0x1db8189280))) (.node 796413697 (.leaf 3 0x8c8209b83666951b253c0) (.node 796663591 (.leaf 2 0x4cf8f2526640) (.leaf 2 0x319ed1235540))))) (.node 802521571 (.node 801105761 (.node 797739959 (.leaf 3 0x5224b22606a48140) (.node 797955959 (.leaf 2 0x124a91789080) (.leaf 2 0x61ec6080))) (.node 802224127 (.leaf 3 0xbf8f43222dfde86143b25fc0) (.node 802321771 (.leaf 2 0x28d9cf0184077c0) (.leaf 2 0x25f118365c0)))) (.node 804274451 (.node 802683397 (.leaf 3 0x354a7a84822d18dad88346c0) (.node 804094147 (.leaf 2 0x3ab469678aa00) (.leaf 2 0x2803c44146cf40))) (.node 816352951 (.leaf 3 0x693d550b74c02596228665c0) (.node 816441271 (.leaf 2 0x4730c8a00) (.leaf 2 0x932f85e12f2440))))))) (.node 910122067 (.node 865599487 (.node 844784551 (.node 822870007 (.node 822732667 (.leaf 3 0x365d490d5de187880) (.node 822766429 (.leaf 2 0x1e04c7980) (.leaf 2 0x16e96fa9408140))) (.node 844090741 (.leaf 3 0x1416b22d12d3a09cc2c0) (.node 844489693 (.leaf 2 0x6a9a6614984440) (.leaf 2 0x5122992b5640)))) (.node 865129753 (.node 844938847 (.leaf 3 0x6ad4c7222252e88080) (.node 846379363 (.leaf 2 0x556dc8a00) (.leaf 2 0xe2af8ab4580))) (.node 865488871 (.leaf 3 0x5056f3e5848d02c48a40) (.node 865592857 (.leaf 2 0xb64a799c1a124e40) (.leaf 2 0x3670dd0d355c0))))) (.node 875499859 (.node 872408563 (.node 868397371 (.leaf 3 0x3357d58762a9a2fc8a940) (.node 871779523 (.leaf 2 0x11abc09880) (.leaf 2 0xd133f597c8b00))) (.node 874492163 (.leaf 3 0x42b476c610ca9aa57ce30db5700) (.node 875341669 (.leaf 2 0x688bf8a080) (.leaf 2 0x2490baa22504ce00)))) (.node 885199241 (.node 878171969 (.leaf 3 0x2d81b98e025168d648e1a4f00) (.node 884878361 (.leaf 2 0xe8b4c3e40b840) (.leaf 2 0x5685c8980))) (.node 906617407 (.leaf 3 0x10d9b83adcee66d546c498a040) (.node 907952413 (.leaf 2 0x20d2309525540) (.leaf 2 0x3e4ac9b00)))))) (.node 994959961 (.node 963758809 (.node 934175359 (.node 915001783 (.leaf 3 0x6059393f1d102545bef2748b000) (.node 915113911 (.leaf 2 0x5ab33cc08b44c0) (.leaf 2 0x844cc1635600))) (.node 962329873 (.leaf 3 0xc4dfdf86457b008840) (.node 963486649 (.leaf 2 0x16ae5103499c0) (.leaf 2 0x3380921a4e80)))) (.node 987275647 (.node 972513037 (.leaf 3 0x3aafcc3cb2e50d28ca1c0) (.node 973010251 (.leaf 2 0x26e81135540) (.leaf 2 0xd57aa90d8c100))) (.node 994821523 (.leaf 3 0x2b02e14b02c4eecb240) (.node 994867273 (.leaf 2 0x5aabffc6a4480) (.leaf 2 0xd9da886180))))) (.node 1032053023 (.node 998712403 (.node 997049987 (.leaf 3 0xca53f2b2683b189080) (.node 998385119 (.leaf 2 0x16abd70d49980) (.leaf 2 0x344b2dd89040))) (.node 1031669641 (.leaf 3 0x26034dd5fb58c980) (.node 1031931007 (.leaf 2 0x8334657eb312150249f80) (.leaf 2 0x92bb8808a40)))) (.node 1039135843 (.node 1034795263 (.leaf 3 0x85c4cdfe64309c2940) (.node 1038999817 (.leaf 2 0x12574a840) (.leaf 2 0x257307280))) (.node 1039786243 (.leaf 3 0x2bff8726e3e84c57c0) (.node 1039794337 (.leaf 2 0xae3c6300) (.leaf 2 0xfc0c08980))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab5 : GoodC 1039980547 := ⟨(.node 1609192763 (.node 1290860321 (.node 1176749107 (.node 1077534691 (.node 1044194023 (.node 1042816417 (.node 1041613343 (.leaf 3 0x26cd3202129b24fffbc712a5fc0) (.leaf 3 0x111224795210a74680)) (.node 1043602657 (.leaf 3 0x3b5c625044901035480) (.node 1044165259 (.leaf 2 0x18073c9940) (.leaf 2 0x10a6c6b4480)))) (.node 1069525801 (.node 1065559807 (.leaf 3 0x85622282099aa08080) (.node 1069120543 (.leaf 2 0x2071380b040) (.leaf 2 0x3a0bc09900))) (.node 1070179717 (.leaf 3 0x491c2151337c3800) (.node 1073733343 (.leaf 2 0x924fe874f8b1c0) (.leaf 2 0xbfa804316db26bc0))))) (.node 1134319411 (.node 1078410373 (.node 1077542911 (.leaf 3 0x721695bc386300) (.node 1078123993 (.leaf 2 0x12ef70270ab6657c0) (.leaf 2 0x36cf09e509940))) (.node 1109918353 (.leaf 3 0x1b64b7a9d59268c3f45800) (.node 1126033819 (.leaf 2 0x8d7780cc000) (.leaf 2 0x9e83442e2440)))) (.node 1162731007 (.node 1149885883 (.leaf 3 0x660693baaa7921b2e036489c0) (.node 1162107871 (.leaf 2 0x870b044c040) (.leaf 2 0xa66449b00))) (.node 1171256041 (.leaf 3 0x13ccb905d6cc48e51235600) (.node 1171880359 (.leaf 2 0x36540e3091c0) (.leaf 2 0xb553a1e70b100)))))) (.node 1224579073 (.node 1188007771 (.node 1186028449 (.node 1177112467 (.leaf 3 0x147dc090489489140) (.node 1185140863 (.leaf 2 0x9269d04bb2f2480) (.leaf 2 0x134e21145b253c0))) (.node 1186454473 (.leaf 3 0x2207177cb23b6740) (.node 1186978693 (.leaf 2 0x3448470db5500) (.leaf 2 0x52b58f46900)))) (.node 1218210797 (.node 1197067097 (.leaf 3 0x4cd03c2cca226124c40) (.node 1214929627 (.leaf 2 0x4c8532213ecf80) (.leaf 2 0x19d7890b000))) (.node 1218283441 (.leaf 3 0x36c124115b86980) (.node 1220609653 (.leaf 2 0x4f823ca800) (.leaf 2 0x2371b04b34400))))) (.node 1229520823 (.node 1227868139 (.node 1224734431 (.leaf 3 0x27e1b16484fc3803d2263c0) (.node 1227647761 (.leaf 2 0x196ee3cb380) (.leaf 2 0xd5801dc8040))) (.node 1229277631 (.leaf 3 0x1cfdab15bb39eac6980) (.node 1229445631 (.leaf 2 0x4fd0c8840) (.leaf 2 0x34553d0212600)))) (.node 1259727487 (.node 1249885867 (.leaf 3 0x2e04609b44f1b449000) (.node 1250521121 (.leaf 2 0x7cf848840) (.leaf 2 0x95a18ed00c080))) (.node 1260438643 (.leaf 3 0x5f99091bbde1135540) (.node 1262118883 (.leaf 2 0x29b287a00) (.leaf 2 0x5b316cf900c9c0))))))) (.node 1442829181 (.node 1326187243 (.node 1294289587 (.node 1291631731 (.node 1291196671 (.leaf 3 0x356cc1a64da32d883b24fc0) (.node 1291441663 (.leaf 2 0x237904934680) (.leaf 2 0x4f4108180))) (.node 1293038011 (.leaf 3 0x1548d4dd0d2410164d00) (.node 1293702241 (.leaf 2 0x4e1e6252500) (.leaf 2 0x182080)))) (.node 1302938881 (.node 1301640743 (.leaf 3 0xc38468e87cd6d185cb2a864a880) (.node 1301804621 (.leaf 2 0x26ce461c7a00) (.leaf 2 0x2d59f43eca300))) (.node 1325848369 (.leaf 3 0x34791894900cb42154e4d80) (.node 1326173449 (.leaf 2 0x22ea88980) (.leaf 2 0x61a47100))))) (.node 1396166143 (.node 1365396161 (.node 1336111891 (.leaf 3 0x413468060de9288900) (.node 1336739233 (.leaf 2 0x2d529f29888900) (.leaf 2 0x124ee8bc9180))) (.node 1386655741 (.leaf 3 0x1b2c7fda70c9aa5a48c8840) (.node 1386826411 (.leaf 2 0x31901206a9c9d40) (.leaf 2 0xa546a00)))) (.node 1431388171 (.node 1397581153 (.leaf 3 0xed5048a0b48015b5740) (.node 1397746261 (.leaf 2 0x5352c7b4540) (.leaf 2 0x700076a9a924fc0))) (.node 1436876593 (.leaf 3 0xd5450c6aa254812b5500) (.node 1442576341 (.leaf 2 0x6895f50edc170568d80) (.leaf 2 0x5ba57d43048568e6fc0)))))) (.node 1553917537 (.node 1539640177 (.node 1484872051 (.node 1483974721 (.leaf 3 0x624b2243cd241c644fc0) (.node 1484714293 (.leaf 2 0xa7006940) (.leaf 2 0x5b35b9708a00))) (.node 1486706173 (.leaf 3 0x768d9140f33a2a36580) (.node 1539421991 (.leaf 2 0xbe718a040) (.leaf 2 0x2d15292755c0)))) (.node 1542166207 (.node 1540028407 (.leaf 3 0xd6354131fc3980) (.node 1541958541 (.leaf 2 0x3558dbd71535680) (.leaf 2 0x6883424b6680))) (.node 1552148321 (.leaf 3 0x1065db28a1edd14c100) (.node 1553430409 (.leaf 2 0x244983f0283ba4fc0) (.leaf 2 0x48c4a6f92294a11e00))))) (.node 1595910373 (.node 1592047489 (.node 1554312223 (.leaf 3 0x1633048818d5d963fc9800) (.node 1554436063 (.leaf 2 0x1b7f08940) (.leaf 2 0x3875db44d040))) (.node 1593705559 (.leaf 3 0x3bc3899a25bc90c0) (.node 1593908821 (.leaf 2 0x14ceffa87800) (.leaf 2 0x298f289840)))) (.node 1604452351 (.node 1604142187 (.leaf 3 0x3344950d0a105900) (.node 1604440111 (.leaf 2 0x2d5cd3462436680) (.leaf 2 0x5ba5fdb20d0640))) (.node 1605165697 (.leaf 3 0x15152a48adee24837740) (.node 1605365263 (.leaf 2 0x53575408681a4e00) (.leaf 2 0x7658d0aa4b180)))))))) (.node 2064113473 (.node 1771889071 (.node 1730985997 (.node 1674400537 (.node 1645340401 (.node 1632707809 (.leaf 3 0x1cc15040c93eb8c90c0) (.node 1645270747 (.leaf 2 0x11350db252740) (.leaf 2 0xfc0e202400))) (.node 1645674487 (.leaf 3 0x1aa74728890ffc91b56c0) (.node 1645739989 (.leaf 2 0x139e32036680) (.leaf 2 0x2d90f11320b6ae00)))) (.node 1689288673 (.node 1676091007 (.leaf 3 0x968d648acc430a900) (.node 1676581201 (.leaf 2 0x500f2780) (.leaf 2 0x6704360c140))) (.node 1730453521 (.leaf 3 0x145cf398689dce194833464fc0) (.node 1730671387 (.leaf 2 0x9feff723b6700) (.leaf 2 0x1959649a00))))) (.node 1747735567 (.node 1736916767 (.node 1735012633 (.leaf 3 0x680258b0e17b89000) (.node 1735321523 (.leaf 2 0x4ff807b45c0) (.leaf 2 0x9ab5a943b66ec0))) (.node 1743776899 (.leaf 3 0x1712064814d5bcaf5c4b800) (.node 1744817023 (.leaf 2 0x2265be288635673c0) (.leaf 2 0x1ce307300)))) (.node 1750999717 (.node 1749126823 (.leaf 3 0x5abd10a09ffb7cc9a40) (.node 1750611829 (.leaf 2 0xcccec8aa40) (.leaf 2 0xe8bf890c0))) (.node 1768452383 (.leaf 3 0x15174445e4c36d1b36640) (.node 1769756531 (.leaf 2 0x3079328a900) (.leaf 2 0x1470dca200)))))) (.node 1974339967 (.node 1834563977 (.node 1827522953 (.node 1815664507 (.leaf 3 0x3559a8d9151d70e49a35500) (.node 1819117207 (.leaf 2 0xc2f59ca8c0) (.leaf 2 0x6cdf9e3f4b9c0))) (.node 1830789703 (.leaf 3 0x98b1f256648f8770d0b040) (.node 1831087543 (.leaf 2 0x17f77488c0) (.leaf 2 0x4db9079c0)))) (.node 1944231593 (.node 1926973297 (.leaf 3 0x1272cace54d100e08ecd000) (.node 1927517623 (.leaf 2 0x95b4a743565fc0) (.leaf 2 0x516fa95b5540))) (.node 1946156677 (.leaf 3 0x1ab253c44ac9a541d4a100) (.node 1973809843 (.leaf 2 0x93ad9f4c980) (.leaf 2 0x16abeff889840))))) (.node 1994977867 (.node 1989684001 (.node 1981532293 (.leaf 3 0x10b6ebcbb45e2ce89340) (.node 1988750227 (.leaf 2 0x58d1acbac0) (.leaf 2 0x86adf40e89140))) (.node 1989832819 (.leaf 3 0x90af92a558b051c0) (.node 1993505431 (.leaf 2 0x16e95f63d593b55c0) (.leaf 2 0x10e6b930580)))) (.node 2063599903 (.node 1997240713 (.leaf 3 0x366b51084c33027ca900) (.node 2063339281 (.leaf 2 0xf5c0e51ab5580) (.leaf 2 0x24df03c1235740))) (.node 2063858077 (.leaf 3 0x34545ff0904d45100) (.node 2064105853 (.leaf 2 0xf1d89235680) (.leaf 2 0x19a8c6900))))))) (.node 2319310517 (.node 2136168257 (.node 2079846529 (.node 2077753897 (.node 2069150177 (.leaf 3 0x10cc8a85d02bc6a00) (.node 2069339803 (.leaf 2 0x45d2c874400) (.leaf 2 0x83c4c8b4540))) (.node 2079326563 (.leaf 3 0x5fd11125b3ddec6ac0) (.node 2079584707 (.leaf 2 0x7de008a00) (.leaf 2 0xb67b9b7891c0)))) (.node 2087730433 (.node 2080366303 (.leaf 3 0x16ac70781248b81f009a40) (.node 2085707683 (.leaf 2 0x222c218bdaa57c0) (.leaf 2 0x2eab97caa4500))) (.node 2088492767 (.leaf 3 0x807e48c9623840a34440) (.node 2130702241 (.leaf 2 0xb79ffe601a45640) (.leaf 2 0x59acda0bb80))))) (.node 2155585633 (.node 2147477503 (.node 2139133771 (.leaf 3 0x2fef049a47617cb2c0) (.node 2147074051 (.leaf 2 0x51d64ed32ac14354c0) (.leaf 2 0x5aa63ffff91925fc0))) (.node 2154814531 (.leaf 3 0x6450fdd4c5c9fe000dd327fc0) (.node 2155072531 (.leaf 2 0x1b2bc2c1a4e80) (.leaf 2 0x24a047bc98c0)))) (.node 2252064337 (.node 2155960789 (.leaf 3 0x36773f39149f247b00) (.node 2156247943 (.leaf 2 0x68a17ed92b56c0) (.leaf 2 0x6d9cd32b0a0c0))) (.node 2269409581 (.leaf 3 0xf6462491e65c39835480) (.node 2271107059 (.leaf 2 0x2d9a174eca100) (.leaf 2 0x1997b540d040)))))) (.node 2430318409 (.node 2372029663 (.node 2344597489 (.node 2325461503 (.leaf 3 0xfdc11112ed5c4b940) (.node 2343206869 (.leaf 2 0x11a38ffb7d4c180) (.leaf 2 0x5b36a1b0cb666bc0))) (.node 2354052607 (.leaf 3 0x5d1bc454379ed82e2440) (.node 2370236383 (.leaf 2 0x5ed6824c240) (.leaf 2 0x3120409880)))) (.node 2394045761 (.node 2372890111 (.leaf 3 0xd11b89322cf809b45c0) (.node 2375415239 (.leaf 2 0x1da707980) (.leaf 2 0x1239f4a240))) (.node 2430031081 (.leaf 3 0x5356c371fca947a004c53c0) (.node 2430205927 (.leaf 2 0xb798aa920480) (.leaf 2 0x492df02b80))))) (.node 2458144111 (.node 2449024951 (.node 2439698687 (.leaf 3 0x33481196032a904b8c0) (.node 2448903073 (.leaf 2 0x161338a080) (.leaf 2 0x29f38c48b40))) (.node 2455361023 (.leaf 3 0xd693e1a3c13408f21205c0) (.node 2455752631 (.leaf 2 0xbed448b4600) (.leaf 2 0xdc284500)))) (.node 2459158519 (.node 2458891261 (.leaf 3 0x8d1f1cd1d654a4a24540) (.node 2458921999 (.leaf 2 0x28045b00) (.leaf 2 0x9c0248840))) (.node 2500724609 (.leaf 3 0x8113e48d539ac4252480) (.node 2501157797 (.leaf 2 0x6699b0049900) (.leaf 2 0x46c31f19f5500))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab6 : GoodC 2519708647 := ⟨(.node 3889095391 (.node 3108626401 (.node 2794105729 (.node 2605877761 (.node 2586788317 (.node 2583263461 (.node 2582344447 (.leaf 3 0x493dcfa62c6f55f4a140) (.leaf 3 0x827bc94033abb7c8481c0)) (.node 2585520979 (.leaf 3 0x6cb7996f2a6a1c62c0) (.node 2586076021 (.leaf 2 0x1ab0f9335440) (.leaf 2 0x493a31324366c0)))) (.node 2603024341 (.node 2591899531 (.leaf 3 0x75b364a3441e39f9535500) (.node 2601731903 (.leaf 2 0x396190a040) (.leaf 2 0x1a3c6c50279a53c0))) (.node 2603351551 (.leaf 3 0xad4c48828d9daca59235580) (.node 2603606759 (.leaf 2 0x3a2fb3aa480d6af80) (.leaf 2 0x42b1edc34af4640))))) (.node 2673931261 (.node 2672080129 (.node 2612828621 (.leaf 3 0x1cdb204c98eb49405500) (.node 2652525151 (.leaf 2 0xc933078d0c0) (.leaf 2 0xd14ad06200))) (.node 2673445447 (.leaf 3 0xba9104c234781ba649564d80) (.node 2673686899 (.leaf 2 0x1b5b7090c0) (.leaf 2 0x128d189100)))) (.node 2773311481 (.node 2730807967 (.leaf 3 0x401ae4635242b7d9105500) (.node 2732367881 (.leaf 2 0x9ca6f1535640) (.leaf 2 0x843bbd66b3500))) (.node 2773647361 (.leaf 3 0x145a9726583b5580) (.node 2773662601 (.leaf 2 0x1b2fffc6a44c0) (.leaf 2 0x2447dd8c900)))))) (.node 3076555897 (.node 2885659093 (.node 2795492521 (.node 2794979203 (.leaf 3 0x9307851368d18b009345c0) (.node 2795492221 (.leaf 2 0x2303a121548d80) (.leaf 2 0x4a86350564fc0))) (.node 2863132543 (.leaf 3 0x13f55b270668ec002b4c6c0c6ae80) (.node 2885151361 (.leaf 2 0x1c94e088cdaa63c0) (.leaf 2 0x2952deafc6b80)))) (.node 2967960343 (.node 2946085421 (.leaf 3 0xd169c860726cc0cd240) (.node 2946400571 (.leaf 2 0x19ac38864b3480) (.leaf 2 0x1510aa11975580))) (.node 2969447863 (.leaf 3 0x2e930449a83ea8a940) (.node 2973437779 (.leaf 2 0x1577d94b240) (.leaf 2 0xe40459535440))))) (.node 3103912541 (.node 3080056801 (.node 3079256351 (.leaf 3 0x5aa836964591dec6a00) (.node 3079665473 (.leaf 2 0x354a08870ac6d40) (.leaf 2 0x6728813f56c0))) (.node 3103502273 (.leaf 3 0x68aa355a2a236c652c1257393dc0) (.node 3103526911 (.leaf 2 0x6cdcb3107940) (.leaf 2 0x5a171252b4ae40)))) (.node 3107443363 (.node 3104297023 (.leaf 3 0x5b310e135dc498c0) (.node 3107267077 (.leaf 2 0xe280dd324fc0) (.leaf 2 0x9980e152580))) (.node 3108092929 (.leaf 3 0xa55a62469faa24b6680) (.node 3108580183 (.leaf 2 0x5aa9911488c0) (.leaf 2 0x609b08280))))))) (.node 3350815117 (.node 3208500751 (.node 3185072497 (.node 3163362283 (.node 3115649807 (.leaf 3 0x1aab984648164db8535580) (.node 3162742321 (.leaf 2 0x6cf4c9475500) (.leaf 2 0x39fa1498c0))) (.node 3179401207 (.leaf 3 0x3369ad4e4cd55ddc00cc34400) (.node 3184226677 (.leaf 2 0xc3c8142f36680) (.leaf 2 0xe19389100)))) (.node 3187665673 (.node 3187074817 (.leaf 3 0x6ab181ed2a6fa0413354c0) (.node 3187414903 (.leaf 2 0x1a60989840) (.leaf 2 0x4930c2c08140))) (.node 3190029823 (.leaf 3 0x1218071987dc9140) (.node 3204439087 (.leaf 2 0x55933ef768a0c0) (.leaf 2 0x10a7665fd99181ba4fc0))))) (.node 3217334453 (.node 3209296267 (.node 3208756741 (.leaf 3 0xed271ba7e48df48cb5540) (.node 3209160727 (.leaf 2 0x92fc4b08980) (.leaf 2 0x5932defd06a40))) (.node 3210343183 (.leaf 3 0x12327a381468dbc52c9900) (.node 3216965441 (.leaf 2 0x5123d833c13b54c0) (.leaf 2 0x14ca949280)))) (.node 3290480329 (.node 3265169623 (.leaf 3 0x15a35687d9434c1ccd4a0c0) (.node 3265588903 (.leaf 2 0x3781d49140) (.leaf 2 0x5aaaf17e60c9c0))) (.node 3290949499 (.leaf 3 0x874bd244acd08000) (.node 3291323881 (.leaf 2 0x2d187c4c22d81e40) (.leaf 2 0x47a9c91c0)))))) (.node 3489633463 (.node 3460923547 (.node 3379340521 (.node 3353351053 (.leaf 3 0x2717a224dae34a2c0) (.node 3375169921 (.leaf 2 0x6a93e85880) (.leaf 2 0x15405100))) (.node 3380595283 (.leaf 3 0x587ab270aabe61498c0) (.node 3385090591 (.leaf 2 0x12b1c71c0) (.leaf 2 0x36cd8e465bcd980)))) (.node 3470090483 (.node 3468158779 (.leaf 3 0xd17203c245060f9325500) (.node 3470025161 (.leaf 2 0x4bbcd4a800) (.leaf 2 0x6f0e48140))) (.node 3473622847 (.leaf 3 0xff1f814b54cb8590b140) (.node 3475048483 (.leaf 2 0xf0b6ca0c0) (.leaf 2 0xe70cac0c140))))) (.node 3632063221 (.node 3502013527 (.node 3495477247 (.leaf 3 0x214d5b9c007b2905200) (.node 3497970943 (.leaf 2 0x27d56b292540) (.leaf 2 0x1bb4bfcb100))) (.node 3540838793 (.leaf 3 0x37323154c85170323124c0) (.node 3626320651 (.leaf 2 0x16aca2a9bd0d800) (.leaf 2 0x1d9e531a2436580)))) (.node 3660119479 (.node 3654613673 (.leaf 3 0x6e95f3fe2a064a9883ca840) (.node 3659755873 (.leaf 2 0xcc15593688ad40) (.leaf 2 0xeedfc9240))) (.node 3851110993 (.leaf 3 0x198a124512ed20c34780) (.node 3861123583 (.leaf 2 0x5922a497b54c0) (.leaf 2 0x1138a524c940)))))))) (.node 4684457473 (.node 4176654913 (.node 4128178687 (.node 3979862617 (.node 3947925721 (.node 3890081941 (.leaf 3 0x6e5b4143aec5b4540) (.node 3946709761 (.leaf 2 0x344101ae0b240) (.leaf 2 0x89f8bb5540))) (.node 3977257657 (.leaf 3 0x744f58281506c3c9cb9448d40) (.node 3978002359 (.leaf 2 0xb28dc90584dc0) (.leaf 2 0x897b28a8c0)))) (.node 3993297043 (.node 3987247049 (.leaf 3 0x2c9ad6ea74bb4627669125540) (.node 3992448913 (.leaf 2 0xa1f0d45853c0) (.leaf 2 0x125ba128b65c0))) (.node 4126683103 (.leaf 3 0x468ebdcb1c46da0464d1b90a800) (.node 4127202943 (.leaf 2 0x1ee04499c0) (.leaf 2 0x3785809a00))))) (.node 4159971331 (.node 4156522561 (.node 4138299017 (.leaf 3 0x6a919916e600cd3e02405bc0) (.node 4155499867 (.leaf 2 0xa74500fc0) (.leaf 2 0x498feeb9335500))) (.node 4159189249 (.leaf 3 0xad1d7fa749a00c710b34600) (.node 4159689091 (.leaf 2 0x6e9dfc9b40) (.leaf 2 0x739d0e35740)))) (.node 4171390913 (.node 4160741383 (.leaf 3 0x2740389828d9d700012096ad80) (.node 4170651743 (.leaf 2 0x1455bcd30b6640) (.leaf 2 0x2d9a2d384a000))) (.node 4174403953 (.leaf 3 0x24aaafde1675599883f35c0) (.node 4174863997 (.leaf 2 0x211207900) (.leaf 2 0x679c64a140)))))) (.node 4310683603 (.node 4277850601 (.node 4271544163 (.node 4260632449 (.leaf 3 0x6be804ca5b008940) (.node 4261379209 (.leaf 2 0x15e89e484fc0) (.leaf 2 0xdf8376410d264fc0))) (.node 4272336323 (.leaf 3 0xc80c3825ab87afe4a100) (.node 4272336853 (.leaf 2 0x97c49c0) (.leaf 2 0x42c9a7deed16b54c0)))) (.node 4305969131 (.node 4294148101 (.leaf 3 0x7a86e8a895d309040) (.node 4305195007 (.leaf 2 0x57c5ffc4c6c0af80) (.leaf 2 0xecb62a0929b253c0))) (.node 4309629061 (.leaf 3 0x23c68c9244a7aa70b1c0) (.node 4310171647 (.leaf 2 0xa04ebca1c0) (.leaf 2 0x157f8a4c53c0))))) (.node 4314430069 (.node 4311528961 (.node 4310955007 (.leaf 3 0x6ac778a4f90c12b5580) (.node 4311439333 (.leaf 2 0x6d9c9ba22526c0) (.leaf 2 0x4b7648980))) (.node 4311744511 (.leaf 3 0x171360492afc69c0) (.node 4311965653 (.leaf 2 0x78fc0250a0aec0) (.leaf 2 0xb65ae15b5680)))) (.node 4602957323 (.node 4539891883 (.leaf 3 0x4356fdd2218c91aa13c13836680) (.node 4542693283 (.leaf 2 0x1221ac8b4580) (.leaf 2 0x158f7861aa5540))) (.node 4649801089 (.leaf 3 0x122676875182880ba81a75580) (.node 4651010047 (.leaf 2 0x18244a8a900) (.leaf 2 0x3605753f1725c0))))))) (.node 4920364543 (.node 4859800051 (.node 4743481819 (.node 4707591169 (.node 4685841709 (.leaf 3 0x125848fe28809404a140) (.node 4689231829 (.leaf 2 0x1513b16ae4a04480) (.leaf 2 0x187893a332480))) (.node 4708524001 (.leaf 3 0x18765132fabfc9840) (.node 4741068439 (.leaf 2 0x12ca2c9000) (.leaf 2 0x356098c60b34640)))) (.node 4753571519 (.node 4747364353 (.leaf 3 0xb565d50a15216900984480) (.node 4750866751 (.leaf 2 0x21a708a180) (.leaf 2 0x1aaaea1326a6740))) (.node 4790148401 (.leaf 3 0x19a9e959e0c8cc110cb280) (.node 4794154817 (.leaf 2 0xb7c820a100) (.leaf 2 0xfe96bd6680fc0))))) (.node 4898909623 (.node 4877599411 (.node 4860608503 (.leaf 3 0x15f5e98932f6ea1235580) (.node 4860673921 (.leaf 2 0x3b7a48300) (.leaf 2 0x98ffc830106cdc0))) (.node 4898049901 (.leaf 3 0x6894f153a42653deb9ca8c0) (.node 4898413441 (.leaf 2 0xa3a99272580) (.leaf 2 0x355b8d5c4c37780)))) (.node 4916705161 (.node 4911483349 (.leaf 3 0xab74241855b907a40) (.node 4911505189 (.leaf 2 0x70200f254c0) (.leaf 2 0x2c99115ce4b8c0))) (.node 4917784567 (.leaf 3 0x43e68261b0a39305580) (.node 4918317037 (.leaf 2 0x125653889300) (.leaf 2 0x5b1e64a880)))))) (.node 5203146173 (.node 5164351781 (.node 5043228749 (.node 5002084453 (.leaf 3 0xc6c709419aa8088d900) (.node 5038909951 (.leaf 2 0x124c63cb78d100) (.leaf 2 0x57689c9b4580))) (.node 5048674579 (.leaf 3 0x47f9672e41e862c0) (.node 5163427081 (.leaf 2 0x62a68ca12a6d1dc0) (.leaf 2 0x194307180)))) (.node 5172581173 (.node 5166533593 (.leaf 3 0x7e99a93929314c8a8c0) (.node 5171887027 (.leaf 2 0xb65990b24440) (.leaf 2 0x3863d09800))) (.node 5174916907 (.leaf 3 0x5aac2502458b35468c0) (.node 5183799253 (.leaf 2 0x68ad54bf2a365c0) (.leaf 2 0x72c850a800))))) (.node 5344160257 (.node 5206592767 (.node 5206038751 (.leaf 3 0x1673f515031ab2bf9e8e94bb257c0) (.node 5206562959 (.leaf 2 0x667892354c0) (.leaf 2 0x3d995d60fb5500))) (.node 5224427393 (.leaf 3 0x26891a0bc958c36440c6ae80) (.node 5306023297 (.leaf 2 0x217c1434d800) (.leaf 2 0x220aedb342640)))) (.node 5541028489 (.node 5461392847 (.leaf 3 0x280f889a51fd2cb180) (.node 5462394293 (.leaf 2 0xa9f821435580) (.leaf 2 0x68c1565c54da00))) (.node 5583984859 (.leaf 3 0x354cece04b0617ce8b21a4dc0) (.node 5588203267 (.leaf 2 0x4d99da9932d2480) (.leaf 2 0x44e6f8a000))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab7 : GoodC 5589768523 := ⟨(.node 8254423231 (.node 6704671003 (.node 6368847523 (.node 6160113601 (.node 5891058409 (.node 5726257153 (.node 5725227007 (.leaf 3 0xbfecfd33611457a1ca000) (.leaf 3 0x4944d63509c162636740)) (.node 5769609343 (.leaf 3 0x2d9b19ddaa65a22f71aacc980) (.node 5889233453 (.leaf 2 0x727f04504fc0) (.leaf 2 0x2608785735c0)))) (.node 5946812929 (.node 5935925431 (.leaf 3 0x227639464744dc8ab4540) (.node 5938895509 (.leaf 2 0x1118a00b000) (.leaf 2 0x10b27040f24c0))) (.node 6159233407 (.leaf 3 0xe196d285925a150e0c0) (.node 6160097761 (.leaf 2 0x12b1b6a1f80a0c0) (.leaf 2 0xb506dc284088693f40))))) (.node 6217216141 (.node 6208606463 (.node 6206265367 (.leaf 3 0x1e22f2a6249af5ffcb900) (.node 6207050767 (.leaf 2 0x570507b00) (.leaf 2 0x6bc5d92a26c0))) (.node 6215682049 (.leaf 3 0x3865e122bb37a4b800) (.node 6217091449 (.leaf 2 0x249d32249800) (.leaf 2 0x17024910480)))) (.node 6326735347 (.node 6229027037 (.leaf 3 0x1306f1e47491c3608f00) (.node 6326516311 (.leaf 2 0xadf9308d900) (.leaf 2 0x313be92b5500))) (.node 6358026211 (.leaf 3 0x41b3effe1c1014d41efaf53c0c8c0) (.node 6358778303 (.leaf 2 0x6784b4480) (.leaf 2 0x8535761abf09845640)))))) (.node 6421428901 (.node 6417001411 (.node 6383277937 (.node 6375681253 (.leaf 3 0x4cd13132931d28bb4500) (.node 6380048287 (.leaf 2 0x106f88300) (.leaf 2 0x6c1036580))) (.node 6408105007 (.leaf 3 0x86f5657c0ce89990e38b54b980) (.node 6416617891 (.leaf 2 0xac76657da70d289ba5fc0) (.leaf 2 0x4355549980)))) (.node 6418315333 (.node 6417544087 (.leaf 3 0x249aac44014d5b729f49980) (.node 6417797167 (.leaf 2 0x4cd5bd34892e86ad80) (.leaf 2 0x35fa07280))) (.node 6418589473 (.leaf 3 0x5aa53ff8970b747ac0) (.node 6420658807 (.leaf 2 0xb04fecaa00) (.leaf 2 0x1260e3152936640))))) (.node 6580546213 (.node 6435838207 (.node 6433617833 (.leaf 3 0xda5aa85c6049fe2f24c0) (.node 6434236673 (.leaf 2 0xc08984c266c80) (.leaf 2 0x10ad1ac07c7980))) (.node 6530336983 (.leaf 3 0xc51fa071b49ef2c8b940) (.node 6531178453 (.leaf 2 0x26d0549b4700) (.leaf 2 0x24a8c3589980)))) (.node 6582147127 (.node 6581101819 (.leaf 3 0x1a25bfd327366636c734500) (.node 6581443927 (.leaf 2 0xb7853f89880) (.leaf 2 0x35b2349b80))) (.node 6697605121 (.leaf 3 0x4dd2bf10b103347389840) (.node 6704293471 (.leaf 2 0x954950049705580) (.leaf 2 0x189d0232580))))))) (.node 7262939881 (.node 6979268491 (.node 6936316441 (.node 6770674483 (.node 6757103263 (.leaf 3 0x57b4bd73449c86040) (.node 6759514099 (.leaf 2 0x11a323254ca200) (.leaf 2 0x2d98a901ca345c0))) (.node 6920634367 (.leaf 3 0xb56810cc523819d3754c080) (.node 6921843793 (.leaf 2 0xb19fd280a6ad80) (.leaf 2 0x1c7ac499c0)))) (.node 6945974377 (.node 6940050661 (.leaf 3 0x552a3522dea9cca81a4d40) (.node 6941286091 (.leaf 2 0x705fcca200) (.leaf 2 0x88c158b8c0))) (.node 6949814269 (.leaf 3 0x20adf996092a452bd24c40) (.node 6975114247 (.leaf 2 0x29f02d348c84500) (.leaf 2 0xd5b98cfc2c1ba4fc0))))) (.node 7004027053 (.node 6995232001 (.node 6991732093 (.leaf 3 0x5aa6fd6386ce32209c60164e40) (.node 6993007937 (.leaf 2 0x34d8c095a5500) (.leaf 2 0x495f0c76640))) (.node 7001091971 (.leaf 3 0x12a778258f705fcaa00) (.node 7003165723 (.leaf 2 0x4fe8a0aa00) (.leaf 2 0x12d447614b5500)))) (.node 7079920577 (.node 7078996681 (.leaf 3 0x932d626ba4424500) (.node 7079026697 (.leaf 2 0x6e7d1f2700) (.leaf 2 0x7052d92f5500))) (.node 7252232803 (.leaf 3 0x4c330457a27531b4a840) (.node 7253036929 (.leaf 2 0xd137afa8a0c0) (.leaf 2 0xd14274f64c140)))))) (.node 7895701939 (.node 7338653761 (.node 7319502403 (.node 7267277239 (.leaf 3 0x587284a493770c0a080) (.node 7310133641 (.leaf 2 0x23ff292350a0dc0) (.leaf 2 0x2ab707100))) (.node 7320285823 (.leaf 3 0x523f1cd182d17ca280) (.node 7324497559 (.leaf 2 0x48a5a7079c0) (.leaf 2 0x3fab9e38c080)))) (.node 7711179649 (.node 7707771739 (.leaf 3 0x32e964013f26272600) (.node 7709629219 (.leaf 2 0xb9ed49840) (.leaf 2 0x53571b4f1005500))) (.node 7780153951 (.leaf 3 0x23570e573934f58f9d3426600) (.node 7893417859 (.leaf 2 0x4911146997056951a3ec0) (.leaf 2 0x4933ca71335480))))) (.node 7974043529 (.node 7954515313 (.node 7898164339 (.leaf 3 0x88b7091670220124cc0) (.node 7916784649 (.leaf 2 0x123070068c0) (.leaf 2 0x107ef2d8d040))) (.node 7958761177 (.leaf 3 0x9b4781417d11c98c0) (.node 7960335043 (.leaf 2 0x3368d63b049140) (.leaf 2 0x15d9e89a80)))) (.node 7989699211 (.node 7986548071 (.leaf 3 0xc4b79b9755be949940) (.node 7988614057 (.leaf 2 0x8b50100500) (.leaf 2 0xd11c9188a040))) (.node 8252358781 (.leaf 3 0xde5854a93a45076380668e00) (.node 8253796183 (.leaf 2 0x19cef294b5540) (.leaf 2 0x2ab46a14aa14b5600)))))))) (.node 9577168031 (.node 8620310527 (.node 8353466881 (.node 8318329609 (.node 8276872883 (.node 8256453769 (.leaf 3 0x2d564ce224a91274a0c0) (.node 8276600053 (.leaf 2 0x238f7f0cac0) (.leaf 2 0x775ec9040))) (.node 8312046097 (.leaf 3 0xd1be7b24a2412adacd0c0) (.node 8317330051 (.leaf 2 0x16cba13ee0ba80) (.leaf 2 0x894b2ca200)))) (.node 8338162109 (.node 8319974911 (.leaf 3 0x2d587ad86561414164fe5ef48280) (.node 8321304577 (.leaf 2 0x4e8a01335540) (.leaf 2 0x22d9c9f0e7bc9300))) (.node 8348817289 (.leaf 3 0x10de8f28d1125e54cc080) (.node 8352469183 (.leaf 2 0x9548116b5500) (.leaf 2 0x492ddd08a34440))))) (.node 8555695081 (.node 8543115041 (.node 8522758417 (.leaf 3 0x68a804078d98dd4f9335540) (.node 8522760703 (.leaf 2 0x16f0e06240) (.leaf 2 0xb46bd8aa40))) (.node 8544673411 (.leaf 3 0x23ad4a2a8820373500) (.node 8552994577 (.leaf 2 0xfce43cb880) (.leaf 2 0x1a2bd4580a980)))) (.node 8609338943 (.node 8559894361 (.leaf 3 0xae35c988d450c0) (.node 8588861443 (.leaf 2 0x1d644154ca00) (.leaf 2 0x2dfffc386bc0))) (.node 8611930049 (.leaf 3 0x1d54f56344f7e58aa80) (.node 8619282817 (.leaf 2 0x3606344b940) (.leaf 2 0xdcf94292580)))))) (.node 9302020093 (.node 9002931643 (.node 8622948289 (.node 8621862787 (.leaf 3 0x3585720c0acaad927ff546a00) (.node 8621910013 (.leaf 2 0x17a3a6ef882c0) (.leaf 2 0x1615a3cdb4089ac0))) (.node 8623896949 (.leaf 3 0x9a7792566c6c99c0) (.node 8627295223 (.leaf 2 0x1c2d4a151b25bc0) (.leaf 2 0x12b2cc36d3ce880)))) (.node 9274968977 (.node 9198025531 (.leaf 3 0x6a97b59189a68a18853cba80) (.node 9199139419 (.leaf 2 0x41bbeca840) (.leaf 2 0x1368c858f0fa6c164c40))) (.node 9296855041 (.leaf 3 0x2344728c9053f88b000) (.node 9299602051 (.leaf 2 0x14aa0073c2b2440) (.leaf 2 0x8743e0a940))))) (.node 9479931007 (.node 9407554081 (.node 9371124733 (.leaf 3 0x1f3f20468221a4f20046940) (.node 9372824893 (.leaf 2 0x1b2d1c95ca900) (.leaf 2 0x7d79a82c0b6af40))) (.node 9414670849 (.leaf 3 0x15f40d3444e50bb00) (.node 9416992441 (.leaf 2 0x4d0ff0a940) (.leaf 2 0x223b55bfa6a164d00)))) (.node 9490694113 (.node 9487097089 (.leaf 3 0x85b13280ad1ac4f224b940) (.node 9488112511 (.leaf 2 0x1a3918c61435540) (.leaf 2 0x348c071c0))) (.node 9501345391 (.leaf 3 0x810d862e688040a34500) (.node 9525802387 (.leaf 2 0xd2d0e8b040) (.leaf 2 0x336e0a775cd040))))))) (.node 10411553281 (.node 10005393121 (.node 9796099801 (.node 9743902213 (.node 9720307711 (.leaf 3 0x3833d270ad0760860733500) (.node 9721142857 (.leaf 2 0x6acf2f289a80) (.leaf 2 0x156a249100))) (.node 9756418417 (.leaf 3 0xb1f68254d544a1230c34500) (.node 9758721529 (.leaf 2 0xf20609080) (.leaf 2 0x1b66c66ac10d040)))) (.node 9834283813 (.node 9820175039 (.leaf 3 0x3571a4f891c1097290668ec0) (.node 9821225893 (.leaf 2 0x6340c8a80) (.leaf 2 0x537b38a940))) (.node 9835908343 (.leaf 3 0x1b93126397ae4a100) (.node 9836166911 (.leaf 2 0x44cfc8b44c0) (.leaf 2 0x926af948880))))) (.node 10328073071 (.node 10084167811 (.node 10077311521 (.leaf 3 0x16aa81fbe81a0546b6210d344c0) (.node 10080400697 (.leaf 2 0x7743acab00) (.leaf 2 0xb9737c5b3480))) (.node 10086462451 (.leaf 3 0x12485aa04b0fbf0d052891dc0) (.node 10326883969 (.leaf 2 0xd98ca81f40e140) (.leaf 2 0x16aed8635680)))) (.node 10356618763 (.node 10332051091 (.leaf 3 0x4922995454adc910a980) (.node 10333093783 (.leaf 2 0x2443c0b0292500) (.leaf 2 0x624bf2180568d00))) (.node 10406927611 (.leaf 3 0x1254bb6c7cd49743a168c100) (.node 10408189951 (.leaf 2 0x1c685d8a8c0) (.leaf 2 0x19e846b00)))))) (.node 10929471523 (.node 10434900631 (.node 10413405823 (.node 10412864107 (.leaf 3 0xd26f661724c60da280a6adc0) (.node 10413378463 (.leaf 2 0x68b16fa89880) (.leaf 2 0x63651ca6600))) (.node 10422631321 (.leaf 3 0x4fd00491099b2d92dca340) (.node 10425224203 (.leaf 2 0xe82a279ad8dca280) (.leaf 2 0xa467d0b34580)))) (.node 10690879873 (.node 10604225353 (.leaf 3 0x8d7e915cd2f5236cc100) (.node 10612046593 (.leaf 2 0x14e1f80b080) (.leaf 2 0x2906096cd9c0))) (.node 10695636949 (.leaf 3 0x86b2c503291d259a20fc0) (.node 10923239003 (.leaf 2 0x1aa2367ecb9c355c0) (.leaf 2 0x6a8e7287c4480))))) (.node 11448369661 (.node 11168712703 (.node 11088438013 (.leaf 3 0x558f1055646113b9cb54c0) (.node 11093245927 (.leaf 2 0x168a6b4b0c0) (.leaf 2 0x1ab83fb94d3724c0))) (.node 11180649223 (.leaf 3 0xf5b044c9523d3facc1c0) (.node 11180933899 (.leaf 2 0xb57a1f091b54c0) (.leaf 2 0x5ffe5b5282480)))) (.node 11451148801 (.node 11450450047 (.leaf 3 0x4f484544a280940540) (.node 11450458111 (.leaf 2 0x5f005a00) (.leaf 2 0x2b46c77f694b55c0))) (.node 11539202179 (.leaf 3 0x34647159a4d0e0cfc68d140) (.node 11779029401 (.leaf 2 0x9b36afc48aac0) (.leaf 2 0xd51480ac17754c0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab8 : GoodC 11784923851 := ⟨(.node 16636772863 (.node 13847887849 (.node 12749644399 (.node 12427443271 (.node 12320154557 (.node 11877791161 (.node 11871850789 (.leaf 3 0x2dd27e88b84b37d142de38a080) (.leaf 3 0x30493496065fcc96054c0)) (.node 11893527931 (.leaf 3 0xb4f0f2598630701835580) (.node 12317086729 (.leaf 2 0x1a294d5232f2480) (.leaf 2 0x33659ea60b34480)))) (.node 12414100771 (.node 12320195581 (.leaf 3 0x3f0a23fcc8080) (.node 12331720573 (.leaf 2 0x506edc58164cc0) (.leaf 2 0xef190cb940))) (.node 12417186377 (.leaf 3 0x5b2ef4270aa9f45200) (.node 12422984737 (.leaf 2 0x249b0cb9cbac0) (.leaf 2 0x18241fcb840))))) (.node 12716028797 (.node 12436653721 (.node 12429797251 (.leaf 3 0xaa31e143ca6f82b25c0) (.node 12432228901 (.leaf 2 0x9df86900) (.leaf 2 0x11e8174b140))) (.node 12653233591 (.leaf 3 0x105618cc1e03bb9e392500) (.node 12715292581 (.leaf 2 0x1b6563e4d34400) (.leaf 2 0x1d12bff9e1f25c0)))) (.node 12735340417 (.node 12717621247 (.leaf 3 0xbfbae4410ea2fca9c0) (.node 12717653887 (.leaf 2 0xaf8500e9253c0) (.leaf 2 0x1253d155e312700))) (.node 12741067609 (.leaf 3 0x48f8194001bff4b8c0) (.node 12746604919 (.leaf 2 0x93af5890a8468cc0) (.leaf 2 0x21061a2540)))))) (.node 13059978241 (.node 12835389817 (.node 12817695041 (.node 12753723361 (.leaf 3 0x3749fcef3d16116cc78c0) (.node 12758563429 (.leaf 2 0x344173b49180) (.leaf 2 0x15d67e864164c80))) (.node 12834300547 (.leaf 3 0x1121199456ce208605bc0) (.node 12835082053 (.leaf 2 0x677bb8a140) (.leaf 2 0x4ef0b0568dc0)))) (.node 12848993921 (.node 12838666591 (.leaf 3 0x15e09bcb25de2891c0) (.node 12842598721 (.leaf 2 0x5c9a6c4b2c0) (.leaf 2 0x4fa0424b6640))) (.node 12868514411 (.leaf 3 0x36653ef209aee3c0c080) (.node 13059940351 (.leaf 2 0x66bdbc28e080) (.leaf 2 0xd8450fb54c0))))) (.node 13510899841 (.node 13162736869 (.node 13161155191 (.leaf 3 0xed198f5a800a1448e65ddf95b5540) (.node 13162084357 (.leaf 2 0x22146880) (.leaf 2 0x572d88880))) (.node 13165370857 (.leaf 3 0x24c00528db12f056164d80) (.node 13408517887 (.leaf 2 0x9b3709940) (.leaf 2 0x24ec002514d840)))) (.node 13540973459 (.node 13514309383 (.leaf 3 0xc85c48124dc7cb080) (.node 13522397377 (.leaf 2 0x24974bf9cbb40) (.leaf 2 0xcd2071c9464164c40))) (.node 13839579001 (.leaf 3 0xa324e2b8e8f39614b74500) (.node 13844846809 (.leaf 2 0xa46134b080) (.leaf 2 0x24957b449a00))))))) (.node 14641823743 (.node 14048460077 (.node 13958536981 (.node 13881168919 (.node 13876742291 (.leaf 3 0x39e29286593ff30ab00) (.node 13880475541 (.leaf 2 0x7340345b3540) (.leaf 2 0xd555066ca34500))) (.node 13948552063 (.leaf 3 0x14822012e2940208c200) (.node 13956919807 (.leaf 2 0x47cb91cba80) (.leaf 2 0x1a2f13ea8a9c0)))) (.node 14007950983 (.node 13986015683 (.leaf 3 0x1402dd2a07ec88158c980) (.node 14004748031 (.leaf 2 0x33a273600) (.leaf 2 0x295c21008080))) (.node 14008044517 (.leaf 3 0x16aa6a21a22ddb100568e00) (.node 14019283213 (.leaf 2 0x2281c70c0) (.leaf 2 0x92622ecc8b4440))))) (.node 14526238537 (.node 14163124369 (.node 14157833743 (.leaf 3 0x5a001c8d04ca9d4b140) (.node 14158042889 (.leaf 2 0x10df04934480) (.leaf 2 0x47a07080))) (.node 14506008961 (.leaf 3 0x2c98da2b050b452d618124fc0) (.node 14525408761 (.leaf 2 0xd6af5f40212480) (.leaf 2 0x1fe16b49a40)))) (.node 14620253339 (.node 14534554477 (.leaf 3 0xc9b26f2e352eec2c2440) (.node 14617601731 (.leaf 2 0x147498e9372540) (.leaf 2 0x569d19435440))) (.node 14639051521 (.leaf 3 0xbd6ea4a5aa61bf734c880) (.node 14640380281 (.leaf 2 0x3bb2d9435480) (.leaf 2 0x113710f24365c0)))))) (.node 15918787363 (.node 15561158303 (.node 15430817779 (.node 14948630527 (.leaf 3 0x91489190a00224f74d100) (.node 15414453139 (.leaf 2 0x1a2691097c8e880) (.leaf 2 0x6af54ca900))) (.node 15553840501 (.leaf 3 0x19a66787140012990b800) (.node 15560355247 (.leaf 2 0x6ab2d7618b8c0) (.leaf 2 0x820c60c0)))) (.node 15830364727 (.node 15787484221 (.leaf 3 0x167404280acd91b4e040) (.node 15796338583 (.leaf 2 0x344492348b344c0) (.leaf 2 0x42fd48a80))) (.node 15911911423 (.leaf 3 0x99e1c5019d2eca800) (.node 15917214697 (.leaf 2 0x2c000225ba4fc0) (.leaf 2 0x4c2f44a880))))) (.node 16508838589 (.node 15977091043 (.node 15956959351 (.leaf 3 0xd577fff4a344974e090c0) (.node 15973096141 (.leaf 2 0x347c634480) (.leaf 2 0x68a2a01232580))) (.node 16491227749 (.leaf 3 0x690bccc0866a4cb040) (.node 16494239743 (.leaf 2 0x5cf229425480) (.leaf 2 0x9fc000a8c0)))) (.node 16624183297 (.node 16577414521 (.leaf 3 0xc03e2ee6c81f294a880) (.node 16622070811 (.leaf 2 0x49259b40a080) (.leaf 2 0x1bea7c8a9c0))) (.node 16634350393 (.leaf 3 0x171c4425c15a38e98405437780) (.node 16636749061 (.leaf 2 0x5935a09880) (.leaf 2 0x13cfc3a146cec0)))))))) (.node 19491322531 (.node 18409631837 (.node 17112938977 (.node 17042530303 (.node 16642930621 (.node 16640641057 (.leaf 3 0x5e1008dab361c44aa40) (.node 16640901127 (.leaf 2 0x4effc8200) (.leaf 2 0x1f83b895354c0))) (.node 16697697763 (.leaf 3 0x98ba0fc2c525df17351ba6bc0) (.node 16699462069 (.leaf 2 0x92613c6ac0) (.leaf 2 0xb221312580)))) (.node 17089303423 (.node 17086224161 (.leaf 3 0x1455eb5347f0140a200) (.node 17086242307 (.leaf 2 0x5aab13c6a80) (.leaf 2 0x15cbfa4b000))) (.node 17111384041 (.leaf 3 0x56677d2e39dc2b0c040) (.node 17112234889 (.leaf 2 0xd9b790130a040) (.leaf 2 0x32fab24b65c0))))) (.node 17242226569 (.node 17221740953 (.node 17122899841 (.leaf 3 0x1247ad1802fd194c0c0) (.node 17217626813 (.leaf 2 0x16c93f9a4444352400) (.leaf 2 0x3557c8e38b444c0))) (.node 17238508297 (.leaf 3 0x1247804e1307425082ae6d80) (.node 17238565633 (.leaf 2 0x6d9e7f408080) (.leaf 2 0xdaf7695b5540)))) (.node 17254584961 (.node 17244000223 (.leaf 3 0xcb0d9182a19ba21325500) (.node 17246846207 (.leaf 2 0x195ec8a840) (.leaf 2 0x6cd3f7c396454c0))) (.node 18159782059 (.leaf 3 0x1a23da4691abffe68f180) (.node 18168554989 (.leaf 2 0x69358ed6ca34400) (.leaf 2 0x3b1ea0d4e040)))))) (.node 18961896073 (.node 18742243969 (.node 18601769191 (.node 18593742721 (.leaf 3 0x13a3295d412c4147c0c8e080) (.node 18599203201 (.leaf 2 0x89a1952f2500) (.leaf 2 0x816658b100))) (.node 18607007731 (.leaf 3 0x84ac628365458e2cb040) (.node 18740113411 (.leaf 2 0x4f988ea8da80) (.leaf 2 0x33fe1810249e00)))) (.node 18829337731 (.node 18756779869 (.leaf 3 0x1775641a2001714aa80) (.node 18826968451 (.leaf 2 0x161e7409ab54c0) (.leaf 2 0x7d5319405480))) (.node 18834985951 (.leaf 3 0x1a7e6852489136bcb9c0) (.node 18880993969 (.leaf 2 0x14f27a30d140) (.leaf 2 0x193a5570d840))))) (.node 19150811921 (.node 18983342743 (.node 18973913887 (.leaf 3 0x1102bd2300ad1e2a1f09880) (.node 18976237303 (.leaf 2 0x51a1e02d2740) (.leaf 2 0x16cc2ed149b00))) (.node 19008115153 (.leaf 3 0x1aa89f9161817dec9cb8c0) (.node 19030753177 (.leaf 2 0x1bf46e0bac0) (.leaf 2 0x12d9894c880)))) (.node 19439255827 (.node 19155505363 (.leaf 3 0xb5587a328b02e6d875860b100) (.node 19164096353 (.leaf 2 0xbef88cb8c0) (.leaf 2 0x5935045079c773680))) (.node 19440295003 (.leaf 3 0x12597ef4292650dc7100) (.node 19487944493 (.leaf 2 0x1c794bca900) (.leaf 2 0x18bc078b040))))))) (.node 20816396023 (.node 20084932561 (.node 19668630391 (.node 19523373283 (.node 19509426619 (.leaf 3 0x52c304b344bb9090c0) (.node 19510471807 (.leaf 2 0x4f54b0a040) (.leaf 2 0xc80ca8b140))) (.node 19595507713 (.leaf 3 0xb55f15fe296ae0181540d940) (.node 19643894623 (.leaf 2 0x11a5efecd280) (.leaf 2 0x80e7c4b280)))) (.node 19672509841 (.node 19671125983 (.leaf 3 0xa220ac2cb660e09354c0) (.node 19672118131 (.leaf 2 0xc0406900) (.leaf 2 0x488b301098c0))) (.node 20005773253 (.leaf 3 0x95530cb3a1306ea8c0c0) (.node 20010778309 (.leaf 2 0x18cb1d4b080) (.leaf 2 0x19a341c6ca8c0))))) (.node 20659145033 (.node 20170374403 (.node 20165566271 (.leaf 3 0x21dc878bc920db0591b0480) (.node 20167316203 (.leaf 2 0x24a935449840) (.leaf 2 0x744dce394b1c0))) (.node 20197290139 (.leaf 3 0xa7f7680c8cdc8f8b040) (.node 20653768063 (.leaf 2 0x366a97d0e8c0) (.leaf 2 0x5983384bb00)))) (.node 20687798347 (.node 20662387303 (.leaf 3 0x49033e365443f530af44c0) (.node 20682280327 (.leaf 2 0xf4557ca840) (.leaf 2 0x1212609140))) (.node 20812568311 (.leaf 3 0xfc3de500d27acd9840c8c0) (.node 20813855033 (.leaf 2 0x6889a1822b2440) (.leaf 2 0xd215d999b19685e8dc0)))))) (.node 22335931417 (.node 20847047041 (.node 20824257793 (.node 20823003007 (.leaf 3 0x1248f845ce104daa4fc0) (.node 20824244383 (.leaf 2 0xb8c362436680) (.leaf 2 0x18d947240))) (.node 20826816511 (.leaf 3 0x58dd1ce68518c4480a900) (.node 20847022093 (.leaf 2 0x2d8377ffe84aa80) (.leaf 2 0x689a0147900)))) (.node 21379473121 (.node 21221042971 (.leaf 3 0x42c570ae745504a626a164d00) (.node 21377872801 (.leaf 2 0x62ae3438e100) (.leaf 2 0x68d426a02a124d80))) (.node 22166938723 (.leaf 3 0x68b5d3faa53a07478a970508d1e00) (.node 22183543009 (.leaf 2 0x32f0534c040) (.leaf 2 0x491a23502d24c0))))) (.node 22902265303 (.node 22359833623 (.node 22358222251 (.leaf 3 0xac4daf42a2d0c40cc000) (.node 22358392831 (.leaf 2 0x3551345490c0) (.leaf 2 0x1e17d49a40))) (.node 22896722941 (.leaf 3 0x3b0754502281f828a880) (.node 22898112511 (.leaf 2 0x9fff0e35540) (.leaf 2 0x365550f50b180)))) (.node 23565231607 (.node 23082543103 (.leaf 3 0x169ffea59c35610d468b000) (.node 23556933811 (.leaf 2 0x2534cfcb200) (.leaf 2 0x9225ecc0a880))) (.node 23741132923 (.leaf 3 0x8710b4b06d6884b1c0) (.node 23743604033 (.leaf 2 0x109ed08b080) (.leaf 2 0x1f0b6f8b880))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab9 : GoodC 23755587511 := ⟨(.node 33273350167 (.node 27694111327 (.node 25666520707 (.node 24873307441 (.node 24640391161 (.node 24631115711 (.node 23787545497 (.leaf 3 0xd522ab43a67a2652f14a840) (.leaf 3 0x38b5a0c73c1b7c4e8c080)) (.node 24640003057 (.leaf 3 0xa6310950bc0478c0) (.node 24640357627 (.leaf 2 0x1155949880) (.leaf 2 0x141732036700)))) (.node 24858570463 (.node 24828213247 (.leaf 3 0x68b675becb8d9d9421935500) (.node 24854886541 (.leaf 2 0x16ab7c05940) (.leaf 2 0x855f41f11b54c0))) (.node 24865675363 (.leaf 3 0x15d378a87c5774b0c0) (.node 24868659577 (.leaf 2 0x57eafcb000) (.leaf 2 0x10ccd09940))))) (.node 25469640577 (.node 25432178879 (.node 25304590543 (.leaf 3 0x55c51ce68d3d074a940) (.node 25430585161 (.leaf 2 0x4d030ca800) (.leaf 2 0xcf2080a900))) (.node 25435307773 (.leaf 3 0x16fc403453dd45fcb1c0) (.node 25467563683 (.leaf 2 0x1aa5a92deccd2a4fc0) (.leaf 2 0xa097494b54c0)))) (.node 25505838763 (.node 25485238081 (.leaf 3 0x356201554b5aa9e83f9425480) (.node 25502776231 (.leaf 2 0x240d8618b5640) (.leaf 2 0x8d5912b2500))) (.node 25507446691 (.leaf 3 0x3ff8544b3f9ac9b4440) (.node 25534565759 (.leaf 2 0x540927584fd64c34580) (.leaf 2 0x26cf3aa4680d840)))))) (.node 26124697429 (.node 25685867173 (.node 25677455623 (.node 25667743897 (.leaf 3 0x4987e80f2792b8981a4e80) (.node 25670115613 (.leaf 2 0x19dde89940) (.leaf 2 0x3451c13b4b140))) (.node 25682774017 (.leaf 3 0x42c9d3f5e406ca8e1238bb40) (.node 25685392351 (.leaf 2 0xce7140b180) (.leaf 2 0x494835124b6700)))) (.node 25764213271 (.node 25731318113 (.leaf 3 0x15818843498aa48040) (.node 25735723337 (.leaf 2 0x304fdc0b800) (.leaf 2 0x50b0aac0))) (.node 26119950979 (.leaf 3 0x54038254aa3d94d0e880) (.node 26121348151 (.leaf 2 0x1a9fda2ab65c0) (.leaf 2 0x13c6294a8c0))))) (.node 27018371857 (.node 26330217427 (.node 26320712323 (.leaf 3 0x1b3f589da819d810078c0) (.node 26325808429 (.leaf 2 0x1b186f8b080) (.leaf 2 0xe386b95d568dc0))) (.node 26814044479 (.leaf 3 0x13ffe92807fcef426266c0) (.node 26817457663 (.leaf 2 0x10bdad15b5500) (.leaf 2 0x37765010e1c0)))) (.node 27133772417 (.node 27028507843 (.leaf 3 0xfab2056153893782d366c0) (.node 27038004877 (.leaf 2 0x1a836d3b88140) (.leaf 2 0x124555e0c4d100))) (.node 27685683673 (.leaf 3 0x3440a5f145c2067e56a7b246c80) (.node 27689169331 (.leaf 2 0x740700a040) (.leaf 2 0x1f31b09880))))))) (.node 29294864383 (.node 28018099873 (.node 27917207539 (.node 27788966329 (.node 27760202773 (.leaf 3 0x1bd6e3b1a68b3b13a2b2540) (.node 27762319051 (.leaf 2 0x300958a24400) (.leaf 2 0x689a4b983332640))) (.node 27897096193 (.leaf 3 0x2c403d16cd100da8cc080) (.node 27913666573 (.leaf 2 0x16cf4d06816a5500) (.leaf 2 0x4b35fc92a5580)))) (.node 27980944513 (.node 27963769087 (.leaf 3 0x533d405105cfd87a00) (.node 27972010453 (.leaf 2 0x1d527c848140) (.leaf 2 0x747ac2c7100))) (.node 28010861899 (.leaf 3 0x51c019e6002f46c4c8c0) (.node 28012589293 (.leaf 2 0xd4b438a880) (.leaf 2 0x39e108840))))) (.node 29058045451 (.node 28368086671 (.node 28142882839 (.leaf 3 0x28b858d9e76048000) (.node 28326375521 (.leaf 2 0x25dbe214e040) (.leaf 2 0x5a5b8cd0c0))) (.node 29010583361 (.leaf 3 0x9a80b8a90c2b603cf040) (.node 29012073253 (.leaf 2 0xd3a7e1575680) (.leaf 2 0x84e7ef8d040)))) (.node 29240236177 (.node 29232107453 (.leaf 3 0x754d440f1cd019a3c51a19cc100) (.node 29236979099 (.leaf 2 0x2c9890d6ccb82e6d00) (.leaf 2 0x49746c88080))) (.node 29276925823 (.leaf 3 0xbf800820d6dc90c0) (.node 29280955831 (.leaf 2 0x5b5f40a180) (.leaf 2 0x4033ca82b94c100)))))) (.node 31824019327 (.node 31105127701 (.node 30833086561 (.node 29387592991 (.leaf 3 0x1d33a501a05152504b2c0) (.node 29897252863 (.leaf 2 0x5c523584e900) (.leaf 2 0x345ef0dde50f24500))) (.node 30876049627 (.leaf 3 0xd0f2b330c0dd49f819354c0) (.node 30898371013 (.leaf 2 0x2f11bca8c0) (.leaf 2 0x195689d2404e040)))) (.node 31589439361 (.node 31143280001 (.leaf 3 0x22428f991e903c4b800) (.node 31575385033 (.leaf 2 0x1a3537ca2fce840) (.leaf 2 0x374c5fcbb4480))) (.node 31592818687 (.leaf 3 0x347b5af890db75ecb080) (.node 31820604289 (.leaf 2 0xe72645cd140) (.leaf 2 0x35cd024b240))))) (.node 33025949569 (.node 31960214791 (.node 31838587681 (.leaf 3 0x34566222cb28d6c3a312500) (.node 31841522371 (.leaf 2 0xb56b69bc9140) (.leaf 2 0x1e8cec4352440))) (.node 33017366401 (.leaf 3 0x1266df182e1937529cce1e0440) (.node 33021495583 (.leaf 2 0x33404f0b040) (.leaf 2 0x283d504b900)))) (.node 33252179497 (.node 33108296623 (.leaf 3 0x13f321f0a04cd81975380d800) (.node 33246352417 (.leaf 2 0x8074a8a8e34400) (.leaf 2 0x136663b821535440))) (.node 33271498243 (.leaf 3 0xaf63908c17bc5100) (.node 33273151843 (.leaf 2 0x5ab48842ca900) (.leaf 2 0x45bc6980)))))))) (.node 39342074323 (.node 37502246119 (.node 34477155841 (.node 33395404033 (.node 33285860863 (.node 33281218627 (.leaf 3 0x52a9e01c0a9f9eed0b240) (.node 33285611521 (.leaf 2 0xcff7df2c36600) (.leaf 2 0x37401135480))) (.node 33362914261 (.leaf 3 0x32262b5e25361ba199bf20035a25fc0) (.node 33370140613 (.leaf 2 0x9536d8bb4400) (.leaf 2 0x13f65da32b6640)))) (.node 34219972561 (.node 33417207781 (.leaf 3 0xdcfd880c1eb6cd0b0c0) (.node 34172460163 (.leaf 2 0x2b40c1ab9e354c0) (.leaf 2 0x6ac3b96a4b8c0))) (.node 34245788971 (.leaf 3 0x6aa2a0f1c3215480c2d2400) (.node 34355273761 (.leaf 2 0x3d0975ecd840) (.leaf 2 0x4afffa54da00))))) (.node 36298316287 (.node 34493561857 (.node 34484420251 (.leaf 3 0x12164ed260e94b555f3c10b100) (.node 34489320601 (.leaf 2 0x610350b080) (.leaf 2 0xe0d5d2b2500))) (.node 34495637461 (.leaf 3 0x93346cd54a95c1ea2924c0) (.node 36031693933 (.leaf 2 0x8472540cac0) (.leaf 2 0x6f59b358e040)))) (.node 37203530191 (.node 37108965211 (.leaf 3 0x76f9385408c5714ca00) (.node 37187485441 (.leaf 2 0x20bb9b4c34480) (.leaf 2 0x44d3b04c240))) (.node 37480226821 (.leaf 3 0xe07f77b8edaa53f5dc20b000) (.node 37486519489 (.leaf 2 0x200807973508ec0) (.leaf 2 0x41007d4b9c0)))))) (.node 38874111481 (.node 38010020533 (.node 37669493467 (.node 37625450011 (.leaf 3 0xc5d991390174cb900) (.node 37658680723 (.leaf 2 0x1651bdcc800) (.leaf 2 0x16a990d87900))) (.node 37947827773 (.leaf 3 0x5b303b51e3ee1b3b8e080) (.node 37948425727 (.leaf 2 0x16aa91387940) (.leaf 2 0x212d20264146ce80)))) (.node 38300059361 (.node 38027843011 (.leaf 3 0x10997fc5c6cc188800) (.node 38063391343 (.leaf 2 0x4c7dd9435440) (.leaf 2 0xb54e202254d34400))) (.node 38306146913 (.leaf 3 0x2479709528eb0c0ba40) (.node 38311010537 (.leaf 2 0xb554c903cb044366e53c0) (.leaf 2 0x3d1a4c840))))) (.node 39035182847 (.node 38883294847 (.node 38878524163 (.leaf 3 0x1a39d3658be7d14aa00) (.node 38879973073 (.leaf 2 0x1b2a9f430af468d00) (.leaf 2 0x1ab466160a9c0))) (.node 38982594841 (.leaf 3 0x43b502616dfca560c6af80) (.node 39029950789 (.leaf 2 0xa558918f20d140) (.leaf 2 0x216ff78b800)))) (.node 39285682391 (.node 39186380833 (.leaf 3 0x48a9d31073a2d84810a840) (.node 39191276911 (.leaf 2 0x2b472a4e014b5540) (.leaf 2 0x2ae3e4a4d940))) (.node 39291866749 (.leaf 3 0x334509400b241c8d4b180) (.node 39335654623 (.leaf 2 0x344414a608d140) (.leaf 2 0x6a4244b080))))))) (.node 44325773047 (.node 41413313863 (.node 40331736001 (.node 40016675681 (.node 39352114987 (.leaf 3 0x6a8ac182cb882945cb180) (.node 40016521213 (.leaf 2 0xea90b14f000) (.leaf 2 0x4b61890c0))) (.node 40311247903 (.leaf 3 0x10d41d035ac30391116c47c0c040) (.node 40311270697 (.leaf 2 0x9c9470c0) (.leaf 2 0x1dc480584fc0)))) (.node 41332060211 (.node 41313249767 (.leaf 3 0x24c3c52342aeb864c240) (.node 41320630213 (.leaf 2 0x50416e1745480) (.leaf 2 0xe76f78b9c0))) (.node 41375628571 (.leaf 3 0x14d0e890cbeb09040) (.node 41378298931 (.leaf 2 0x34421cf9105480) (.leaf 2 0x1a266b440cc840))))) (.node 41713679233 (.node 41657506447 (.node 41646391873 (.leaf 3 0x1abda48d72e193fd154e140) (.node 41652741631 (.leaf 2 0x818f80b080) (.leaf 2 0xa26759435500))) (.node 41657745389 (.leaf 3 0x5821a27a89180) (.node 41694094081 (.leaf 2 0x6d92dfed1084c880) (.leaf 2 0x16a9d283a2a6b0adc0)))) (.node 42753296119 (.node 41795419901 (.leaf 3 0xe57f690d062f11c99b5700) (.node 42427129267 (.leaf 2 0x93fdec633540) (.leaf 2 0x47bda21835440))) (.node 42782425087 (.leaf 3 0x5aa66f9f59835522107280) (.node 43360038223 (.leaf 2 0xfdc12c0a6ad40) (.leaf 2 0xa646c6efca24e840)))))) (.node 47560008949 (.node 44717623963 (.node 44378439691 (.node 44367431809 (.leaf 3 0x21f177c61a2f55200cc8c0) (.node 44377857409 (.leaf 2 0x3282bf2d2400) (.leaf 2 0x6a98efd49840))) (.node 44711081983 (.leaf 3 0x3de03e171b326b014fceb4440) (.node 44716444459 (.leaf 2 0x8c311b5500) (.leaf 2 0x29bda89840)))) (.node 45801807871 (.node 44723253961 (.leaf 3 0x41e440a09df7995b5540) (.node 45793429501 (.leaf 2 0x2f7582536740) (.leaf 2 0x982c9d551004b240))) (.node 47128467271 (.leaf 3 0x5ab9e94bdaa6b490058ea40) (.node 47487366583 (.leaf 2 0x1ecc2b00bfc3a365c0) (.leaf 2 0x85c314c840))))) (.node 49656039233 (.node 49279942627 (.node 49231206719 (.leaf 3 0x1b2b12f82bc3e4b9807cc34440) (.node 49262231231 (.leaf 2 0x1aa5afadf4c9c0) (.leaf 2 0x3be4100b880))) (.node 49326882169 (.leaf 3 0x8f38af8d3449ca009040) (.node 49355267083 (.leaf 2 0xa4f00190400) (.leaf 2 0x344532524b1c0)))) (.node 49737049027 (.node 49710026623 (.leaf 3 0xcd289f02429f079081875500) (.node 49728407797 (.leaf 2 0x2128798c200) (.leaf 2 0xffdc272480))) (.node 49737643441 (.leaf 3 0x1ca4080541509080) (.node 49737729127 (.leaf 2 0xd6460c0) (.leaf 2 0x92a3dbd2724c0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab10 : GoodC 49741239169 := ⟨(.node 72065128819 (.node 58024036351 (.node 53636968603 (.node 51342071311 (.node 50998638463 (.node 50864333501 (.node 50613942079 (.leaf 3 0xbb33891b2a33d40ba00) (.leaf 3 0x56976d2c3d784eb8e000)) (.node 50953458037 (.leaf 3 0x86ad4dea9ee6c0cc2fe268bb40) (.node 50969452543 (.leaf 2 0x12a3cd4c040) (.leaf 2 0x2ba2b00c840)))) (.node 51050481719 (.node 51005552431 (.leaf 3 0x719610a0830871c0) (.node 51011614039 (.leaf 2 0x7c2840) (.leaf 2 0xb6e0ea4c840))) (.node 51335389867 (.leaf 3 0x733185041af099ce9c0) (.node 51341853049 (.leaf 2 0x1cadb729d24d40) (.leaf 2 0x9b3d08d08b00))))) (.node 51471446483 (.node 51365106337 (.node 51354957163 (.leaf 3 0x2bbfc008ad815e853e09a40) (.node 51364320001 (.leaf 2 0xe3f934b940) (.leaf 2 0x9fafc91c0))) (.node 51371181313 (.leaf 3 0x138c51172c7bfc9840) (.node 51371835391 (.leaf 2 0x794589200) (.leaf 2 0xc68a8203725c0)))) (.node 52242048127 (.node 51474090487 (.leaf 3 0x3eac6a0a6c40b44400) (.node 52237096063 (.leaf 2 0x382401cc900) (.leaf 2 0x5fdf48180))) (.node 52657643179 (.leaf 3 0x132ca65950b692b0ea80) (.node 53621394499 (.leaf 2 0x93a99cb080) (.leaf 2 0xd12963578c040)))))) (.node 55521842581 (.node 55378285849 (.node 54059380387 (.node 54056826073 (.leaf 3 0x5376fecd3a09cd394c080) (.node 54057133759 (.leaf 2 0x20a5090c0) (.leaf 2 0x1a0349f8bb54c0))) (.node 54076086271 (.leaf 3 0x6ff5f2409f8f64660544c80) (.node 54158499181 (.leaf 2 0x4f187ac0) (.leaf 2 0x48f0744e8f800)))) (.node 55506969163 (.node 55388222653 (.leaf 3 0x272b3e2a726ae655564cc0) (.node 55506958201 (.leaf 2 0xd1835966cc100) (.leaf 2 0x2fc39c0))) (.node 55507001629 (.leaf 3 0x7553d587203287100) (.node 55520405503 (.leaf 2 0x152792f2400) (.leaf 2 0x15aca800))))) (.node 55998543241 (.node 55827705853 (.node 55790801281 (.leaf 3 0x2d5dfba8270e055026cb040) (.node 55800579721 (.leaf 2 0x49974f2db66c0) (.leaf 2 0x6ac893ac9ac0))) (.node 55944020863 (.leaf 3 0x1d1149c48f9b444a004b980) (.node 55959076993 (.leaf 2 0x84c0481c0) (.leaf 2 0x158021ee4c140)))) (.node 56631271513 (.node 56025177793 (.leaf 3 0x2942850007a470cb4400) (.node 56202943033 (.leaf 2 0x2574264b8c0) (.leaf 2 0x2481df5c18d880))) (.node 58010543111 (.leaf 3 0x1c1a80322d29d0a040) (.node 58021166531 (.leaf 2 0x7c19631775740) (.leaf 2 0x24f1c5cb080))))))) (.node 66199730759 (.node 63636368227 (.node 61663145503 (.node 58556009881 (.node 58108880329 (.leaf 3 0xf5cf3cd83ee849100) (.node 58481114623 (.leaf 2 0x14ba2b2f0eb4500) (.leaf 2 0xc79b04d980))) (.node 58588511623 (.leaf 3 0x27c2ed286a996d4dcbb40) (.node 58595998213 (.leaf 2 0x23ff220b840) (.leaf 2 0x17d1ddd78d840)))) (.node 62277048877 (.node 62241457711 (.leaf 3 0x4d947044e97c1cf340) (.node 62244631549 (.leaf 2 0x1f69dcb01a4d80) (.leaf 2 0x1fa80a8990440))) (.node 63177400663 (.leaf 3 0x2a60864b2a759e268f040) (.node 63185354713 (.leaf 2 0x2f2bc80b880) (.leaf 2 0x1ab2e97ce34580))))) (.node 63679496191 (.node 63669040969 (.node 63647613151 (.leaf 3 0x361b268bc909e9482d2480) (.node 63648038653 (.leaf 2 0x688cf1449880) (.leaf 2 0x199eb3e32b65c0))) (.node 63671722711 (.leaf 3 0x1d12532ad1226ff0a34540) (.node 63676229011 (.leaf 2 0x6e22d8b0c0) (.leaf 2 0xb54dffff4b0c0)))) (.node 63896236673 (.node 63792458659 (.leaf 3 0x25098648dc94a9c252cb6680) (.node 63839277907 (.leaf 2 0x38c1f9183508cc0) (.leaf 2 0x408ca603b1cd040))) (.node 66034749439 (.leaf 3 0x429ab9eba5c869f68d82a7b08d980) (.node 66043458463 (.leaf 2 0x48875f049800) (.leaf 2 0xfb43817b5540)))))) (.node 66831768287 (.node 66563596321 (.node 66545588299 (.node 66504375841 (.leaf 3 0x2863a49e3a0cc2aa8c74400) (.node 66537655423 (.leaf 2 0x1aadf5acf0c8c0) (.leaf 2 0xd15dbf14a240))) (.node 66555084961 (.leaf 3 0x9febbf2e3240b0a1c0) (.node 66562754689 (.leaf 2 0x49000fef1735600) (.leaf 2 0x445e81405580)))) (.node 66729471551 (.node 66571722487 (.leaf 3 0x5aae940026db4df89735540) (.node 66704245799 (.leaf 2 0x1210752636680) (.leaf 2 0x8fbe38c080))) (.node 66794136313 (.leaf 3 0xbc36fcb8a6d38e5c0fc0) (.node 66797846917 (.leaf 2 0x66e214b140) (.leaf 2 0x587edb4c800))))) (.node 68950102531 (.node 68440018567 (.node 68344897217 (.leaf 3 0x341e03229f08484098c0) (.node 68423909761 (.leaf 2 0x675327cc000) (.leaf 2 0x2d54940c40c24480))) (.node 68710170691 (.leaf 3 0xdb41aa08e0c7e39b0d140) (.node 68718952447 (.leaf 2 0x36741ffdf31366c0) (.leaf 2 0x1a03a664705bc0)))) (.node 68983175137 (.node 68970999313 (.leaf 3 0x29b0ea56d593deb30c080) (.node 68978114041 (.leaf 2 0x59b74e0b840) (.leaf 2 0x501670a080))) (.node 68991175549 (.leaf 3 0x10eab00b1aa89d540a8c0) (.node 72022318273 (.leaf 2 0x1068b09a80) (.leaf 2 0x8e6cc0cd100)))))))) (.node 89455751029 (.node 78372612163 (.node 75904950271 (.node 74982049069 (.node 74414784469 (.node 72590630911 (.leaf 3 0x4e63cac275a273c2f12e24c0) (.node 74365466839 (.leaf 2 0x6a9b031000d940) (.leaf 2 0x124840bb24d100))) (.node 74951343391 (.leaf 3 0x124d5aa015128635480) (.node 74960028067 (.leaf 2 0xa23898b5640) (.leaf 2 0x9a1abcc340)))) (.node 75331198207 (.node 75013500649 (.leaf 3 0x155e31c9912e9a89980) (.node 75302720743 (.leaf 2 0x5934c4e1040e000) (.leaf 2 0x317e9c4c140))) (.node 75895655551 (.leaf 3 0x9da0c178e902b9403125c0) (.node 75903271111 (.leaf 2 0x5ab21ee14aac0) (.leaf 2 0x948a2baa6af80))))) (.node 76656385411 (.node 76099443737 (.node 75932723203 (.leaf 3 0x1a675b33445c969e179835500) (.node 76057508159 (.leaf 2 0x2ed50360d800) (.leaf 2 0x4f8c5a4d140))) (.node 76595442851 (.leaf 3 0x6bdc5fe682499180bc90d800) (.node 76630791221 (.leaf 2 0xc0b90c0c840) (.leaf 2 0x2e759ccc100)))) (.node 77951518849 (.node 77765978611 (.leaf 3 0x1e027017182a4b70cfac0) (.node 77769513691 (.leaf 2 0x512b18a21a4e80) (.leaf 2 0x5ffefca100))) (.node 78053215369 (.leaf 3 0x4ec65cb8a822ecb140) (.node 78069797251 (.leaf 2 0x1f98cf0c080) (.leaf 2 0x35587499511d0568dc0)))))) (.node 82827024211 (.node 80662201597 (.node 78688623187 (.node 78574141531 (.leaf 3 0x2ab2c820e98f2d1f7cc200) (.node 78684050719 (.leaf 2 0x66f203dccbb408c40) (.leaf 2 0x17e5c46544f00))) (.node 80023931051 (.leaf 3 0x4dd25a7c7c54a448cc900) (.node 80608323337 (.leaf 2 0x53f9768c800) (.leaf 2 0x8b1ded4c0c0)))) (.node 80691063491 (.node 80669336323 (.leaf 3 0x92a686026d2232f0484a180) (.node 80673342487 (.leaf 2 0xb54f977b4b34480) (.leaf 2 0x3aac073c718354c0))) (.node 80775663391 (.leaf 3 0xd3f2011223400a040) (.node 82615048511 (.leaf 2 0x1db4454c4f880) (.leaf 2 0x45ea4948e100))))) (.node 84885387379 (.node 83315653891 (.node 83292894721 (.leaf 3 0x2940604657445c158e900) (.node 83305365091 (.leaf 2 0x493229394c0c0) (.leaf 2 0x330808180))) (.node 83386546783 (.leaf 3 0x2b40763a9912c6db4dae346a0ec0) (.node 83684375911 (.leaf 2 0x5d14bf0c000) (.leaf 2 0x5933dad5c30e040)))) (.node 88756879339 (.node 88734045601 (.leaf 3 0x7db01c8f909698b1cf080) (.node 88739652607 (.leaf 2 0x2b469b5148b4480) (.leaf 2 0x1a240d8d84c840))) (.node 89421485827 (.leaf 3 0x480b9bc3cd885ebb9f0f000) (.node 89435674441 (.leaf 2 0x156c9a9312400) (.leaf 2 0x124d2008930b66c0))))))) (.node 102119956669 (.node 99286657703 (.node 92341796863 (.node 92313397303 (.node 91603031551 (.leaf 3 0x82c01d265432c0) (.node 91619546497 (.leaf 2 0x33bc404b800) (.leaf 2 0x73d514a180))) (.node 92324838049 (.leaf 3 0xcd1c7fff22e493094c380) (.node 92341532629 (.leaf 2 0x688980b14bb4680) (.leaf 2 0xa54af810009daa4fc0)))) (.node 95148830713 (.node 94274893621 (.leaf 3 0x1573fa18354f0a22a267c5fc0) (.node 95007388033 (.leaf 2 0x6a8a55289840) (.leaf 2 0xab63cfcc040))) (.node 98462460961 (.leaf 3 0xcd0312e1a0e0a881c1cd040) (.node 98655777313 (.leaf 2 0xb37bb3cd100) (.leaf 2 0x18ab5a9f9eb5780))))) (.node 99500030347 (.node 99432562753 (.node 99324205247 (.leaf 3 0x1b8f02509088b30c880) (.node 99430516897 (.leaf 2 0x11fab028d8c0) (.leaf 2 0x1de408a900))) (.node 99474415489 (.leaf 3 0x7d3ab940916d70b880) (.node 99475458253 (.leaf 2 0x1a23c1981435500) (.leaf 2 0x21e6a4a140)))) (.node 101740431647 (.node 101722291513 (.leaf 3 0x8c5d73123e2c15944ce000) (.node 101728666811 (.leaf 2 0x48a3329b0b8c0) (.leaf 2 0x15bc650c140))) (.node 101882464129 (.leaf 3 0x43891e98275b23d0d900) (.node 101972826799 (.leaf 2 0x1256ba5040d34540) (.leaf 2 0xaca4874d000)))))) (.node 104493177847 (.node 102691306507 (.node 102671269369 (.node 102541560137 (.leaf 3 0xa74dd300773405d6109925500) (.node 102668213761 (.leaf 2 0x36cda204db00) (.leaf 2 0x31c9d51605440))) (.node 102680748031 (.leaf 3 0x41ee09985f08109a00) (.node 102683608171 (.leaf 2 0x370048200) (.leaf 2 0x36550eb09240)))) (.node 102742885381 (.node 102709305187 (.leaf 3 0x5b3714e849a237ddd8a9c0) (.node 102730016707 (.leaf 2 0x5b2e558700c800) (.leaf 2 0x860b078c080))) (.node 102743670781 (.leaf 3 0xb6657eaf28d16fcf881c0) (.node 104479705243 (.leaf 2 0x322a6860511cb5540) (.leaf 2 0x11baac8b840))))) (.node 107268079609 (.node 105302832139 (.node 104498058673 (.leaf 3 0x847e389af148900) (.node 104498854903 (.leaf 2 0x2d5384c38a280) (.leaf 2 0xbbc52c0))) (.node 105308063353 (.leaf 3 0x5270a8973402ac9880) (.node 105323167231 (.leaf 2 0x1586dbcb880) (.leaf 2 0x4668df208f880)))) (.node 108118760773 (.node 108005435809 (.leaf 3 0x5ee77e4cc9112f74a080) (.node 108114036361 (.leaf 2 0x1aa389bcd800) (.leaf 2 0x5f27e09000))) (.node 108178532353 (.leaf 3 0x4927e3254c5aa665a6c4c880) (.node 110709872929 (.leaf 2 0x22dc1ef450100) (.leaf 2 0xe645bbcc880))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab11 : GoodC 110743210009 := ⟨(.node 166631307781 (.node 133663537087 (.node 126348574963 (.node 113293376831 (.node 111668936671 (.node 111042840257 (.node 110762305267 (.leaf 3 0x6abbc4e42a297c430c080) (.leaf 3 0x7e6d6bcc8a8618c4382580)) (.node 111155256307 (.leaf 3 0x20f8924792da8a000) (.node 111655411699 (.leaf 2 0x2df528bf1ce980) (.leaf 2 0x91a893318c01a4f00)))) (.node 112063607863 (.node 111888128629 (.leaf 3 0x16115fc3006307ad4e34600) (.node 111923800063 (.leaf 2 0x9f78d7cc840) (.leaf 2 0x68f59cb000da80))) (.node 112071190027 (.leaf 3 0x166e8910d177898c0) (.node 113250548519 (.leaf 2 0xef93f0b100) (.leaf 2 0xa48d54c100))))) (.node 117153723403 (.node 116961337921 (.node 116048071561 (.leaf 3 0x22317758e8030931d1875580) (.node 116928429811 (.leaf 2 0x927fb7a4e000) (.leaf 2 0x2223675232e36540))) (.node 117107693953 (.leaf 3 0x392e213086ca09840) (.node 117133656961 (.leaf 2 0x3eb3484c1c0) (.leaf 2 0xd1323ff2524c0)))) (.node 123316839097 (.node 117424742581 (.leaf 3 0x2c84b380704c9457cc800) (.node 123233015167 (.leaf 2 0x6473a93710800) (.leaf 2 0x107f6b2a88c8c0))) (.node 124419289237 (.leaf 3 0x1bdca7e1a075ef9e0d840) (.node 124476175987 (.leaf 2 0x5aa7c93eacc8c0) (.leaf 2 0x1ec7789a00)))))) (.node 132992729641 (.node 127662275507 (.node 127295310739 (.node 126377521819 (.leaf 3 0x20a00051a24a37e18c940) (.node 127266917119 (.leaf 2 0x15627b3c3b2400) (.leaf 2 0x1b68a8030504c40))) (.node 127355079457 (.leaf 3 0x2d3034cc4913e51c034124ec0) (.node 127365968017 (.leaf 2 0x1b2f321635580) (.leaf 2 0x491a157924e080)))) (.node 132053730271 (.node 131952976759 (.leaf 3 0x92dd0f2de3623b54c4c100) (.node 132053714047 (.leaf 2 0x2488e5537cd800) (.leaf 2 0x6ec01d2540))) (.node 132103798753 (.leaf 3 0x68808129260d58c62618c100) (.node 132552991999 (.leaf 2 0x13a42ab8e940) (.leaf 2 0x3e80c94d040))))) (.node 133119066211 (.node 133093126273 (.node 133075120459 (.leaf 3 0x8c6f10a34d17ffffbcc100) (.node 133092508033 (.leaf 2 0x64dae6cc180) (.leaf 2 0x873e409900))) (.node 133109002339 (.leaf 3 0x4bba9942821c49b4480) (.node 133110050911 (.leaf 2 0x14e293272480) (.leaf 2 0x304a078c200)))) (.node 133451657173 (.node 133126447171 (.leaf 3 0x27276050b0ac502e0668e40) (.node 133143207937 (.leaf 2 0x868000a1c0) (.leaf 2 0x2d99ceff24365c0))) (.node 133636737601 (.leaf 3 0x5c60a086c1f1d558c840) (.node 133654917247 (.leaf 2 0x12488f3fcb0c0) (.leaf 2 0x37eb94a840))))))) (.node 152027521319 (.node 138033900673 (.node 137437511683 (.node 136896811169 (.node 136364134561 (.leaf 3 0x8fbf00a01a4d8ffd3460412680) (.node 136714585087 (.leaf 2 0x826f2eee3a366c0) (.leaf 2 0x688fd41b04d8c0))) (.node 137420996737 (.leaf 3 0xb2716308e74e83505188d080) (.node 137421905953 (.leaf 2 0x4e3ff409ac0) (.leaf 2 0x1a24fc3fbc91c0)))) (.node 137924900863 (.node 137791003979 (.leaf 3 0xeab1c13b203b364afafff89b4740) (.node 137917007857 (.leaf 2 0xa055a26f6780) (.leaf 2 0x17b4c82f2500))) (.node 137950556143 (.leaf 3 0x15ec7f71921c8889900) (.node 137994174421 (.leaf 2 0x24d40c7f832b6680) (.leaf 2 0x12dc16cb8c0))))) (.node 149965198303 (.node 148434574097 (.node 145181007967 (.leaf 3 0x7e40c444788d6be0cc90a40) (.node 145276476769 (.leaf 2 0x573e05cc0c0) (.leaf 2 0x26e772280f980))) (.node 148832374687 (.leaf 3 0x1bcf9a0684571a7b0e840) (.node 149920907287 (.leaf 2 0x2acaf172640) (.leaf 2 0x124e11a709935500)))) (.node 151791311071 (.node 150512889601 (.leaf 3 0xbaae4ed4e854be590d34640) (.node 151670253853 (.leaf 2 0x28b13140390a6ae40) (.leaf 2 0x1b3b4d65d4c880))) (.node 151811632129 (.leaf 3 0x1828cfca92a8154144c900) (.node 151850480323 (.leaf 2 0xb56846e215b55c0) (.leaf 2 0x284357b515921ce180)))))) (.node 157368101437 (.node 155523736831 (.node 153224587651 (.node 152198428663 (.leaf 3 0x4388342361128d84b4c180) (.node 153204930887 (.leaf 2 0xee9cb5ce140) (.leaf 2 0x1ab8bf4c140))) (.node 153309691903 (.leaf 3 0x43c8081bc366fabb7c9200) (.node 155520263131 (.leaf 2 0x11a3805a9e40900c0) (.leaf 2 0x470948a800)))) (.node 156106430611 (.node 155533180927 (.leaf 3 0x3552b53e65d643600a900) (.node 155541263593 (.leaf 2 0x6c00000ba40) (.leaf 2 0x2bf0bc8ce880))) (.node 156764809219 (.leaf 3 0x26cf464c8160550c3d3fdcf000) (.node 156766306231 (.leaf 2 0x1fff68a280) (.leaf 2 0x5d92f831d0640))))) (.node 165329186867 (.node 161557586527 (.node 161327067133 (.leaf 3 0x42cdec8d1f020bf7278800c6ae80) (.node 161382127937 (.leaf 2 0x85d338cc080) (.leaf 2 0xa46070a800))) (.node 165230143873 (.leaf 3 0x834994ff1e0933546d6e84514124c0) (.node 165328240831 (.leaf 2 0x95367b0db4680) (.leaf 2 0x2fb28a100)))) (.node 166575620611 (.node 165654047533 (.leaf 3 0xbe326c1a0ec70898d940) (.node 166530852671 (.leaf 2 0x16864e3a0f1c0) (.leaf 2 0x5aa53daf4092c0))) (.node 166613129857 (.leaf 3 0x11da04a5c57b7b24ca00) (.node 166630035533 (.leaf 2 0x1819551535540) (.leaf 2 0x469574533500)))))))) (.node 208997711743 (.node 198561193973 (.node 178709266303 (.node 170982752113 (.node 167190258779 (.node 166762764673 (.leaf 3 0x8094fcac92eef73f1b0302c9e80) (.node 166855910611 (.leaf 2 0x3440df3514d040) (.leaf 2 0x66d5ae40e800))) (.node 169667838337 (.leaf 3 0x8683ea107ba2b9a1124cf4440) (.node 169762266733 (.leaf 2 0x127c24450c840) (.leaf 2 0xc146468d000)))) (.node 174785764369 (.node 171043836883 (.leaf 3 0xe1b884867e4c581cd34440) (.node 171107244193 (.leaf 2 0x288588040) (.leaf 2 0x1b27d424d0344c0))) (.node 177495751561 (.leaf 3 0x4898553013ff406890040) (.node 177513775147 (.leaf 2 0x1e63498c040) (.leaf 2 0x4a88e7b18b0f940))))) (.node 183217423777 (.node 178895102329 (.node 178867142269 (.leaf 3 0x23faeb3220327758e140) (.node 178889334913 (.leaf 2 0x76a5908c040) (.leaf 2 0x3556b2068b080))) (.node 183205932031 (.leaf 3 0x2dda8eae88021ab9f47b88c000) (.node 183207262207 (.leaf 2 0x12a263808a880) (.leaf 2 0x42b210008a80)))) (.node 184648581001 (.node 183240753151 (.leaf 3 0x98534950a6f2b1332500) (.node 184616223361 (.leaf 2 0x6edb5fd2796c0dc0) (.leaf 2 0x1a29d4fcacc980))) (.node 189949615937 (.leaf 3 0x747eeecb40171c144c21a4e80) (.node 190044663223 (.leaf 2 0x286d09e4d800) (.leaf 2 0x3a314bc8b6d10a00)))))) (.node 205058089151 (.node 203445202447 (.node 198950546371 (.node 198639407327 (.leaf 3 0x6c9200d04870290d000) (.node 198836040457 (.leaf 2 0x24a4661684d900) (.leaf 2 0x6a95a23d34d9c0))) (.node 198952091617 (.leaf 3 0x10afa52a1aa90f85500) (.node 198986540803 (.leaf 2 0x1d05740c0c0) (.leaf 2 0x1aa41373a6b90940)))) (.node 203969854369 (.node 203481841663 (.leaf 3 0x4436def323479408c140) (.node 203856889339 (.leaf 2 0x30c7b020745bc0) (.leaf 2 0x47e328cc8c0))) (.node 204048718849 (.leaf 3 0x3a4daa0c0902080b000) (.node 204059573527 (.leaf 2 0x930415648164c40) (.leaf 2 0xd9f505d0e200))))) (.node 205385056207 (.node 205360561057 (.node 205342440811 (.leaf 3 0x65ab1a273a34fa4f44c9c0) (.node 205343261731 (.leaf 2 0x3518f0a0c0) (.leaf 2 0x5863e05e164cc0))) (.node 205368203137 (.leaf 3 0xcfd50900b93ffbc9180) (.node 205368985057 (.leaf 2 0x6aa7fcf2325c0) (.leaf 2 0x3fa05c9900)))) (.node 205809125981 (.node 205461013249 (.leaf 3 0x2cb22fecd0c019478d140) (.node 205485705091 (.leaf 2 0xc722380c880) (.leaf 2 0x14fe0f8a800))) (.node 205884180577 (.leaf 3 0x22b70028050dc8a040) (.node 208969462783 (.leaf 2 0xa863138d880) (.leaf 2 0x60a9d08c840))))))) (.node 234267313921 (.node 222081622337 (.node 216228541657 (.node 210640483891 (.node 210603978199 (.leaf 3 0x926ee812223e44e9770c100) (.node 210616450999 (.leaf 2 0x7061e4c200) (.leaf 2 0xd13d3bde8c000))) (.node 216114382861 (.leaf 3 0x7f79fde09a04da34a65044c040) (.node 216174460927 (.leaf 2 0x1801018c980) (.leaf 2 0x3656152004d100)))) (.node 221459666173 (.node 216277940749 (.leaf 3 0x1bbab141a929028c0) (.node 217070070919 (.leaf 2 0x68aca41f932124c00) (.leaf 2 0x82c9e57942365c0))) (.node 221524666651 (.leaf 3 0x1351fd8a863e262cd0c0) (.node 221591761921 (.leaf 2 0x10d37af8d080) (.leaf 2 0x920c29db44e8c0))))) (.node 224309604493 (.node 223735598083 (.node 223310823391 (.leaf 3 0x95107bc1de77340af16d8d74400) (.node 223336591711 (.leaf 2 0x1c1900) (.leaf 2 0x4f8b5184e900))) (.node 224014667263 (.leaf 3 0xd53ab4e609bb564d384f4d34480) (.node 224085081049 (.leaf 2 0x744f41d904d100) (.leaf 2 0xad48890d040)))) (.node 232418410321 (.node 225570533509 (.leaf 3 0x656443c9d9215785c80e840) (.node 226968983161 (.leaf 2 0x19e56bc78f000) (.leaf 2 0x85fd3f2ed0880))) (.node 233897903423 (.leaf 3 0xc280791915f36b24d800) (.node 233924053351 (.leaf 2 0x16fe08e8c84e8d80) (.leaf 2 0x262849080)))))) (.node 264125655043 (.node 252741418903 (.node 248861441911 (.node 246509178253 (.leaf 3 0x131f88d9922592d00d900) (.node 246632202529 (.leaf 2 0x167dd754d900) (.leaf 2 0x41c090c14124c0))) (.node 252589529473 (.leaf 3 0x349f176324d3f3b14e000) (.node 252601464823 (.leaf 2 0x359990c240) (.leaf 2 0x2d54098fedce1c0)))) (.node 254700111943 (.node 254559786259 (.leaf 3 0x1521176f1e9353f94818a5600) (.node 254590378681 (.leaf 2 0x68ae7410a320a1015a3e80) (.leaf 2 0x2299f1d0d800))) (.node 255169741121 (.leaf 3 0x499ec7a7176895f2b3238c0c0) (.node 264105697789 (.leaf 2 0x11a73050d000) (.leaf 2 0x5aa94ce00a840))))) (.node 266170003843 (.node 265249941973 (.node 264205510927 (.leaf 3 0x476eccb9d05422cd000) (.node 264206557183 (.leaf 2 0x5ecf24a080) (.leaf 2 0xbb06e144f140))) (.node 265985982463 (.leaf 3 0x344d8e7290d011ef9e68f34440) (.node 266138560771 (.leaf 2 0xfbe1004cb4780) (.leaf 2 0x2d53c9113cc0c0)))) (.node 266238116041 (.node 266185888099 (.leaf 3 0x1ff0712c450336cc0c0) (.node 266218701313 (.leaf 2 0x9b35ffdf8ab4480) (.leaf 2 0x1b2fe1008840))) (.node 266254164097 (.leaf 3 0x24848c0ca61217e6ca940) (.node 266281682977 (.leaf 2 0x17ff7ca080) (.leaf 2 0x24a006fc4b840))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab12 : GoodC 266286161923 := ⟨(.node 410685740041 (.node 330659001049 (.node 299875986049 (.node 274842181897 (.node 272695050367 (.node 266854817857 (.node 266286886903 (.leaf 3 0x16c94fdbe013355f3ff89140) (.leaf 3 0x38200015831abe00835225bc0)) (.node 267311396959 (.leaf 3 0x1b8f7cf1b9284a302c0e800) (.node 267339045241 (.leaf 2 0xbbcdc79825440) (.leaf 2 0x1a307e7c0f0d08c0)))) (.node 273379882817 (.node 272729642881 (.leaf 3 0x26f1c095689fc3900) (.node 272730423169 (.leaf 2 0x4d9cf87b5740) (.leaf 2 0x5b56e6b2fc7e784fc0))) (.node 273910689631 (.leaf 3 0x4c96fec644f5852fce980) (.node 274827034723 (.leaf 2 0x35a1a4779e35440) (.leaf 2 0x5c48140c380))))) (.node 275949469151 (.node 275548515301 (.node 274842517603 (.leaf 3 0x9e0c365c7ce9135540) (.node 274842779713 (.leaf 2 0x63fff389240) (.leaf 2 0x366d922bcf54f1c0))) (.node 275582541823 (.leaf 3 0x334f80e909903c8389840) (.node 275912842369 (.leaf 2 0xe5f9c008e900) (.leaf 2 0x91f6d819b5500)))) (.node 296857022177 (.node 275988348799 (.leaf 3 0x2cff82860b74b78507796754c0) (.node 290696534059 (.leaf 2 0xb551a292a6411040) (.leaf 2 0x5a204ef3a135440))) (.node 297499885567 (.leaf 3 0x36fb6a544ec3251875500) (.node 299804086783 (.leaf 2 0xc7c3338d900) (.leaf 2 0x12547f5c50d100)))))) (.node 311066329087 (.node 303867832321 (.node 303396060193 (.node 299928065377 (.leaf 3 0x116250549fda4c180568cc0) (.node 301344295801 (.leaf 2 0x5b2f85f98a880) (.leaf 2 0xbe841c8f900))) (.node 303426355201 (.leaf 3 0x3962514c9fbc5080) (.node 303619891459 (.leaf 2 0x970f7ffce000) (.leaf 2 0x497356ebf9b086adc0)))) (.node 306450399041 (.node 304222989043 (.leaf 3 0x1a249770663654fa767ce34580) (.node 304404012053 (.leaf 2 0x74ba09a0e000) (.leaf 2 0xeaa73cd6c68f8c0))) (.node 306587920187 (.leaf 3 0xb30d81508a8a328d880) (.node 311063857537 (.leaf 2 0xe10d5648508c0) (.leaf 2 0x9ce07254164d00))))) (.node 314738015743 (.node 313496582281 (.node 313441645441 (.leaf 3 0x1778711511059d180fa00) (.node 313475201023 (.leaf 2 0x236e37b19b5580) (.leaf 2 0xfa6208c0c0))) (.node 313532612461 (.leaf 3 0x10fe6b0aed9b23f1d36740) (.node 314323827017 (.leaf 2 0x6f3460a3d2580) (.leaf 2 0x41f7dc80e840)))) (.node 322677377023 (.node 320133404713 (.leaf 3 0x1309e0983a01ee84a240) (.node 322490235937 (.leaf 2 0x111141942510040) (.leaf 2 0x135b81b8e040))) (.node 330460030213 (.leaf 3 0x45a83406859afca0850880) (.node 330540089153 (.leaf 2 0xf54e24b6680) (.leaf 2 0xa330480d980))))))) (.node 369297255553 (.node 354606246817 (.node 333221545793 (.node 333061387709 (.node 331580724907 (.leaf 3 0x48f01a6c224b6050eb4400) (.node 333021413281 (.leaf 2 0x349aab97cbe4f840) (.leaf 2 0x48774b4d200))) (.node 333186853537 (.leaf 3 0x35464cd1366cd58d1484a744c0) (.node 333211631563 (.leaf 2 0x1ab8c8ad0a8c0) (.leaf 2 0x12bf3d0c1c0)))) (.node 333876062221 (.node 333262615561 (.leaf 3 0x3393d12c4aa952138b800) (.node 333522028921 (.leaf 2 0x344f6df2bc396a0ae00) (.leaf 2 0x1c24650b0c0))) (.node 342071587201 (.leaf 3 0x9c9cb2b0806925abe890800) (.node 342217620979 (.leaf 2 0x3c006980) (.leaf 2 0x1be00831a35440))))) (.node 357821601793 (.node 357398630431 (.node 354958858873 (.leaf 3 0x94e0bb66ed539fc788ce140) (.node 355027512067 (.leaf 2 0xd51fca4b4c180) (.leaf 2 0x2f9c8c02035540))) (.node 357645192193 (.leaf 3 0x2c01705400c27f4ca00) (.node 357690104833 (.leaf 2 0x11fad04d34440) (.leaf 2 0x6a8817c710d940)))) (.node 366414352393 (.node 366368096701 (.leaf 3 0xd52fc1e5bac840aece8a8c0) (.node 366411732991 (.leaf 2 0xd56aa8893b5580) (.leaf 2 0x317f801685540))) (.node 366480965503 (.leaf 3 0x7955801a0593915ef0a000) (.node 368051899727 (.leaf 2 0x494080fca1c0) (.leaf 2 0x24a3931c27c266f00)))))) (.node 397896328729 (.node 394173562231 (.node 376981930933 (.node 369321042049 (.leaf 3 0xe2befe5430a800a8c0) (.node 369366460927 (.leaf 2 0x857ea8a000) (.leaf 2 0x585581d2d0ac0))) (.node 380089391413 (.leaf 3 0x2ba23f4d03298accd040) (.node 380814302611 (.leaf 2 0x108ffb84d140) (.leaf 2 0x3e1ff4c980)))) (.node 397250687039 (.node 394741378879 (.leaf 3 0x248bd0902a0989a2394d840) (.node 396902003933 (.leaf 2 0x118fa840d800) (.leaf 2 0x69489644e840))) (.node 397349963873 (.leaf 3 0xfc014068d5471e80a74440) (.node 397749696259 (.leaf 2 0x24834561103a765c0) (.leaf 2 0x2228179635580))))) (.node 407526735871 (.node 406911348841 (.node 398902118497 (.leaf 3 0x314f89433f832cbb4580) (.node 404524825483 (.leaf 2 0xa607dc3c432480) (.leaf 2 0x593719fff0e90040))) (.node 406962715603 (.leaf 3 0x924ea00de686ffcf0ab4440) (.node 406963879423 (.leaf 2 0x4ffefca000) (.leaf 2 0x1f964091c0)))) (.node 410091143741 (.node 407761860607 (.leaf 3 0xd11a604571b115a86b9a85640) (.node 407989238389 (.leaf 2 0x2240b834e140) (.leaf 2 0x77c8318d840))) (.node 410168594431 (.leaf 3 0xa2b9e6fd8ceb413487dfe826736c0) (.node 410664581167 (.leaf 2 0xe7de84a200) (.leaf 2 0x68b1f4ce93225c0)))))))) (.node 546857713621 (.node 447552511979 (.node 421253816833 (.node 410971416577 (.node 410736558247 (.node 410720338627 (.leaf 3 0x19ee1c548fd0f14854c0) (.node 410732376217 (.leaf 2 0x1654be2a36640) (.leaf 2 0xbafcd0b180))) (.node 410738229247 (.leaf 3 0xab67a05e048962c71435480) (.node 410772048769 (.leaf 2 0x344fa058619355c0) (.leaf 2 0x6726e3b5f409cb5540)))) (.node 417995423743 (.node 411788510699 (.leaf 3 0x1f186004d8474e5bf8f040) (.node 417941571511 (.leaf 2 0xadce238290f4440) (.leaf 2 0x5c6303cc845c0))) (.node 421208520703 (.leaf 3 0x25ba27b325766f340101c0) (.node 421212533803 (.leaf 2 0x1251a57195b5540) (.leaf 2 0x1bf9ac9840))))) (.node 443186937751 (.node 432457906561 (.node 421291842313 (.leaf 3 0x5bd548c991936acc040) (.node 432345389089 (.leaf 2 0xb9fcc5af10a4500) (.leaf 2 0x5342b00d900))) (.node 433324395403 (.leaf 3 0x14a9ed21cf1a0a96df88d8c0) (.node 433566486173 (.leaf 2 0x49293fbc48e040) (.leaf 2 0xc7abf16c5174480)))) (.node 446616961453 (.node 444056012989 (.leaf 3 0x3f0a6b21b2afd6fd49ee548e40) (.node 446353661953 (.leaf 2 0xd107d33d08e1c0) (.leaf 2 0xa56a135000d000))) (.node 447420303871 (.leaf 3 0x125282ff2cd031fd78b080) (.node 447552166861 (.leaf 2 0xc227e09ab54c0) (.leaf 2 0x8105b4480)))))) (.node 509352327751 (.node 468529083523 (.node 467740486943 (.node 453057810691 (.leaf 3 0x39fbe0a2747eac6940) (.node 464165795501 (.leaf 2 0x894c2277c88164c40) (.leaf 2 0x1ec1128b280))) (.node 467799375871 (.leaf 3 0x7c6ab88cfaae675a3cc8c0) (.node 467849437183 (.leaf 2 0x6abb310001ab5640) (.leaf 2 0x18703db04f140)))) (.node 505456001023 (.node 493940520011 (.leaf 3 0x6a936f572ca51c93556eed8e000) (.node 497926665013 (.leaf 2 0xbde56e2500c0) (.leaf 2 0x35586b1250840))) (.node 509118524071 (.leaf 3 0x8906ec34f9a65fb219b5580) (.node 509129816449 (.leaf 2 0x96186d312440) (.leaf 2 0x1b257e128d00d200))))) (.node 532374438433 (.node 528412073983 (.node 509432082847 (.leaf 3 0xcc7ad458635c9c8c880) (.node 510393691289 (.leaf 2 0x1b69cbcb0c0) (.leaf 2 0x115f022118c0))) (.node 532306060483 (.leaf 3 0x6fffd10340a7e3261500c0) (.node 532370548483 (.leaf 2 0x15af708b040) (.leaf 2 0x15d34f8b0c0)))) (.node 533922241603 (.node 532571275273 (.leaf 3 0x2dfe993688c36fdecd800) (.node 532573779967 (.leaf 2 0x2f7ff898c0) (.leaf 2 0x1fec56111e355c0))) (.node 534371095561 (.leaf 3 0xe897ab1a1ffdc00c000) (.node 546759760513 (.leaf 2 0x115a30c34480) (.leaf 2 0x5b2ea006980))))))) (.node 623727546367 (.node 599751115267 (.node 551063909951 (.node 547829863807 (.node 547513872007 (.leaf 3 0x59c88de7864bfb14b54c0) (.node 547564283191 (.leaf 2 0x68888ef30b880) (.leaf 2 0x71f56d4c800))) (.node 549684503041 (.leaf 3 0x1be8f6b9945912db38f800) (.node 549687132289 (.leaf 2 0x4d9b00eff2db68565fc0) (.leaf 2 0x19a66f6b8fe3f2640)))) (.node 551902244863 (.node 551097794563 (.leaf 3 0x585e7ca0fb38890c0) (.node 551697753571 (.leaf 2 0x7fb6823ce800) (.leaf 2 0x54cf2224138b65c0))) (.node 551929407487 (.leaf 3 0x9f801edf2000a34500) (.node 595328412787 (.leaf 2 0x89e7a544e080) (.leaf 2 0x5fcce683a0354c0))))) (.node 607402014721 (.node 602681519617 (.node 599860969471 (.leaf 3 0xd1504b1c0ffefcd0c0) (.node 600112622209 (.leaf 2 0x5ba00001c0500) (.leaf 2 0x12144cc010200))) (.node 606791814049 (.leaf 3 0x24b63a0e147c96a9892f2440) (.node 607165074889 (.leaf 2 0x249724c961a35440) (.leaf 2 0x912c3cd580e000)))) (.node 622018789267 (.node 609801208537 (.leaf 3 0x1034a209c354ee58ffcd2c0) (.node 613251284801 (.leaf 2 0x122347777f8d100c0) (.leaf 2 0x1244113b77c11100))) (.node 622127715073 (.leaf 3 0x18aaf6426da2aade54a940) (.node 622132717567 (.leaf 2 0x8e8548940) (.leaf 2 0x23e1dbf28fa40)))))) (.node 678834346387 (.node 660959114911 (.node 628635138377 (.node 627056097313 (.leaf 3 0xc89128b54088c2be0c3d2480) (.node 628491193153 (.leaf 2 0x4168d70c280) (.leaf 2 0x77eca8d080))) (.node 640005687347 (.leaf 3 0x33e6e0a89a9be374f040) (.node 660799563971 (.leaf 2 0x6e51b23ce0c0) (.leaf 2 0x365d458cd900)))) (.node 666122886397 (.node 662390848057 (.leaf 3 0x520c184e06828f774f040) (.node 666039031351 (.leaf 2 0x2c71860ce840) (.leaf 2 0x3fe4f93b5600))) (.node 666456332929 (.leaf 3 0x259968200d74934dbfa58ce0c0) (.node 666525237247 (.leaf 2 0x35539b4d64d5468d00) (.leaf 2 0x6d7e6873f2540))))) (.node 732962914303 (.node 732735669181 (.node 699013371743 (.leaf 3 0x774bce78c89a2678dc49e108c0) (.node 715288329739 (.leaf 2 0x519e8a7c51040) (.leaf 2 0x121fc83e8e940))) (.node 732827746813 (.leaf 3 0x33f74079bb5537b848b34400) (.node 732829843201 (.leaf 2 0x154049000) (.leaf 2 0x273004bcd9c0)))) (.node 760081181773 (.node 738598704391 (.leaf 3 0x1890391254007b48c35d00c0) (.node 759717141121 (.leaf 2 0x6caba9f09b4540) (.leaf 2 0x22861841b35580))) (.node 788237519191 (.leaf 3 0x1a17f99b323039dbbd4d840) (.node 788295762113 (.leaf 2 0x24dec9038d080) (.leaf 2 0x23c1007cde4400))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab13 : GoodC 788482129217 := ⟨(.node 1332005403907 (.node 995444521597 (.node 823543201601 (.node 815428326913 (.node 795797008537 (.node 794690650111 (.node 794500616381 (.leaf 3 0x4cbdfc1810c941c4280c100) (.leaf 3 0xbc051e8d9855118b140)) (.node 795462440473 (.leaf 3 0x301f7f39a688ab9b81d1e35580) (.node 795604632481 (.leaf 2 0xb5544d4650d140) (.leaf 2 0x2db0c78d200)))) (.node 813830492161 (.node 813780822013 (.leaf 3 0x30583b927d18f9a1ed0d040) (.node 813827346817 (.leaf 2 0x9455158d100) (.leaf 2 0xfc88b40b000))) (.node 813929856833 (.leaf 3 0x30aac916688acede24d880) (.node 815128379011 (.leaf 2 0x375251e9cf340) (.leaf 2 0x3802cd38d200))))) (.node 821379317761 (.node 820237050047 (.node 816236740237 (.leaf 3 0x5957102756d7d4ff36b66c0) (.node 817348951579 (.leaf 2 0x70fe82e4e980) (.leaf 2 0x51c28b410080))) (.node 821320799743 (.leaf 3 0x16bac4811e1b5ac680d840) (.node 821375397187 (.leaf 2 0x27f34bcb880) (.leaf 2 0x140ac0a080)))) (.node 821848760353 (.node 821543314051 (.leaf 3 0x16aaf714c1622d13c30d880) (.node 821843661061 (.leaf 2 0x3fa86af8d840) (.leaf 2 0x1785c715b5640))) (.node 823242784577 (.leaf 3 0x2605fa3303399d281bb5600) (.node 823503082433 (.leaf 2 0xcd11d61800e180) (.leaf 2 0xc96e940d040)))))) (.node 893350641661 (.node 865088459329 (.node 842525259781 (.node 842309391043 (.leaf 3 0x9ecc590d09b45ed8411040) (.node 842422647769 (.leaf 2 0x16a9ca4517cd840) (.leaf 2 0xbd9650a840))) (.node 858191547163 (.leaf 3 0xb3137623510930affc6d564d80) (.node 864912156673 (.leaf 2 0x706d315c90b4400) (.leaf 2 0xb263bc4fca800)))) (.node 889138680317 (.node 887849665369 (.leaf 3 0x35be89136089a916a93d1800) (.node 888112026709 (.leaf 2 0x3f317750e000) (.leaf 2 0x1990a72ce180))) (.node 892809500041 (.leaf 3 0x783e40f347a2eb5c0d0040) (.node 893346368503 (.leaf 2 0xcf4053c3ab6640) (.leaf 2 0x1a4e67f87100))))) (.node 928379692819 (.node 896580726787 (.node 895104777377 (.leaf 3 0x6874e0de7cb3fbe94854c0) (.node 896303890423 (.leaf 2 0x13adb89040) (.leaf 2 0xa4feff638b6600))) (.node 906355937213 (.leaf 3 0x51ba1f22b44aff5c54c000) (.node 928289377153 (.leaf 2 0x124786f59bcf040) (.leaf 2 0x19e06484d080)))) (.node 936990168601 (.node 935479189373 (.leaf 3 0x23989eab20193e18d00f880) (.node 935687334577 (.leaf 2 0xeaa60a4b84df4440) (.leaf 2 0x908c21a0f880))) (.node 937435351969 (.leaf 3 0x68a4aeebef3a5aa799305540) (.node 986734987081 (.leaf 2 0x56e61d2cbd2140) (.leaf 2 0x8045daaa51040))))))) (.node 1099301897731 (.node 1064075593729 (.node 1018240163137 (.node 1010548437889 (.node 995859705727 (.leaf 3 0x630f244aabf59f8e900) (.node 1010358106003 (.leaf 2 0x4410e8143d2500) (.leaf 2 0x1248dfc3dcd180))) (.node 1018135327609 (.leaf 3 0x3ba94583624b080e1d0140) (.node 1018236562549 (.leaf 2 0x447800d0480) (.leaf 2 0xec3318b180)))) (.node 1055629330159 (.node 1018871929729 (.leaf 3 0x124f08d4aa9d3694feacd840) (.node 1021247752361 (.leaf 2 0x3787f3803fd021413d80) (.leaf 2 0x1c34d3781e75480))) (.node 1056677316889 (.leaf 3 0x13df118c245b61f89f8f080) (.node 1063941642307 (.leaf 2 0xc6f1544392440) (.leaf 2 0xf4551fcd880))))) (.node 1068516422401 (.node 1064952513307 (.node 1064739933193 (.leaf 3 0x157d9270d840907400f240) (.node 1064880898561 (.leaf 2 0x29ef0f4b940) (.leaf 2 0x20debfcb180))) (.node 1065133017121 (.leaf 3 0xfaabff268d54ffe1c365c0) (.node 1065147564031 (.leaf 2 0x50fc002e124dc0) (.leaf 2 0x6a9040000bac0)))) (.node 1093715425951 (.node 1069243268809 (.leaf 3 0x234a0893605f907bce000) (.node 1090787483521 (.leaf 2 0x5a0805c5691840) (.leaf 2 0x145595a010140))) (.node 1094982571651 (.leaf 3 0x10ad9491b6888eb6717cf980) (.node 1095228004729 (.leaf 2 0xcd16dfde0ce040) (.leaf 2 0x2cd19a9c35440)))))) (.node 1213561044919 (.node 1103731048897 (.node 1099503239167 (.node 1099373740291 (.leaf 3 0x12541fea1300de1f1f3436640) (.node 1099376361463 (.leaf 2 0xfffff2736680) (.leaf 2 0x3ec00040db4700))) (.node 1102321494283 (.leaf 3 0x57e88e09c77600a8053c0) (.node 1103538159487 (.leaf 2 0x87c9fbd0f880) (.leaf 2 0x3553287e226c164cc0)))) (.node 1199721586423 (.node 1190658572287 (.leaf 3 0x2ed8d93874882b7995f52800) (.node 1199719126369 (.leaf 2 0x2544261930c91100) (.leaf 2 0x20b123cb180))) (.node 1204015153417 (.leaf 3 0x492d744676764aac20c9880) (.node 1209344400973 (.leaf 2 0xa897e3113f2440) (.leaf 2 0xaf6489b250080))))) (.node 1244262549889 (.node 1225901735363 (.node 1214502695041 (.leaf 3 0xd1009fab68e0dbb99090f180) (.node 1216321238551 (.leaf 2 0x5b312708f40e940) (.leaf 2 0x1469c613d11080))) (.node 1244108026723 (.leaf 3 0x929684e286a4b0732503791900) (.node 1244199383071 (.leaf 2 0x1a777734d900) (.leaf 2 0xd15af76ba34b6680)))) (.node 1257339748309 (.node 1247162229953 (.leaf 3 0x236b5e29aa55d80cbcb000) (.node 1257042569801 (.leaf 2 0x173dad367d0800) (.leaf 2 0x19a526e6818756c0))) (.node 1290126399613 (.leaf 3 0x17a03a5a49bf837808f880) (.node 1321837756801 (.leaf 2 0x16c43e06e91800) (.leaf 2 0x30a36d0fd00c0)))))))) (.node 1856677335103 (.node 1591616717281 (.node 1431144041449 (.node 1337208566461 (.node 1332886465087 (.node 1332244502263 (.leaf 3 0x4934f3a27045acf3d3625c0) (.node 1332248310751 (.leaf 2 0x1c6c484b100) (.leaf 2 0x14669c440f280))) (.node 1333040281781 (.leaf 3 0x6f86c84c85e047100) (.node 1334098723201 (.leaf 2 0x242c9da98b70a4f080) (.leaf 2 0x23031a081e356c0)))) (.node 1418425814527 (.node 1357668674233 (.leaf 3 0x14da3e4f3442d56608f000) (.node 1368351091843 (.leaf 2 0x10f1ae97e51040) (.leaf 2 0x6685d1668ef51900))) (.node 1429415261503 (.leaf 3 0x12a57f89d01d743444f880) (.node 1431031987873 (.leaf 2 0xe88ddb4e040) (.leaf 2 0x24644bbcdb4540))))) (.node 1576574427877 (.node 1477189044223 (.node 1431292215253 (.leaf 3 0x6cca8683347a347b7b1c35680) (.node 1465655318527 (.leaf 2 0x80004c08512080) (.leaf 2 0x4a8c345ee9e432400))) (.node 1519595134903 (.leaf 3 0xb9973781e2e2e7bb9291a4540) (.node 1520270740993 (.leaf 2 0x1a2bb790498e880) (.leaf 2 0x1656070cfb44c0)))) (.node 1587803328511 (.node 1578495906121 (.leaf 3 0x36998c53a0dd2b80c0c0) (.node 1579092826471 (.leaf 2 0x12a670ccd800) (.leaf 2 0x5f63ae2910940))) (.node 1588809535421 (.leaf 3 0x20ab890b8b6ed2770f2c0) (.node 1591008709219 (.leaf 2 0x468c8f4383c47f3580) (.leaf 2 0x17d88ec0e000)))))) (.node 1646479310657 (.node 1642691543041 (.node 1634119167937 (.node 1627842712081 (.leaf 3 0x1a201717f69f2416bb0a2cd940) (.node 1627851890569 (.leaf 2 0xceaec58d2e5c0fc0) (.leaf 2 0x4e7ac3010000))) (.node 1640472535613 (.leaf 3 0x1aefec25ba2ce9a124f90800) (.node 1640475664193 (.leaf 2 0x71e6e12c0aeae80) (.leaf 2 0x87807b84e180)))) (.node 1642953459331 (.node 1642879434241 (.leaf 3 0x7f8a20b1a78c270d000) (.node 1642939199641 (.leaf 2 0x67e83fcc080) (.leaf 2 0x1822d0b180))) (.node 1643349296227 (.leaf 3 0x24a7f00016932f72b8a980) (.node 1643885748133 (.leaf 2 0x486467c0e800) (.leaf 2 0x4961c90b8c180))))) (.node 1730430661843 (.node 1684851734017 (.node 1647164317259 (.leaf 3 0x9a15843ad10234d900773400) (.node 1671981678421 (.leaf 2 0x1383e118c11f4680) (.leaf 2 0x15f24156591200))) (.node 1716310353631 (.leaf 3 0xd15603fff9b057f9400d900) (.node 1729514839711 (.leaf 2 0x3a2506c33e9a035500) (.leaf 2 0x1a2847c72c8e800)))) (.node 1785628723201 (.node 1772130120193 (.leaf 3 0x634c3b02a4616f648b840) (.node 1785403938883 (.leaf 2 0xfd49be4e840) (.leaf 2 0x199564bce040))) (.node 1790961122911 (.leaf 3 0x14677e27a0096adfed7efc8f42a4fc0) (.node 1856573980033 (.leaf 2 0x57788a7808e164dc0) (.leaf 2 0xbe67258d840))))))) (.node 2199001759777 (.node 2127887859703 (.node 2036478290071 (.node 1990722582311 (.node 1873952860183 (.leaf 3 0x191a3368f4125ab1b6a28910c0) (.node 1874030223283 (.leaf 2 0x938be24d800) (.leaf 2 0x1aa6da7a919512940))) (.node 2020812750721 (.leaf 3 0x86cc901b354b766f5b4f000) (.node 2026650656671 (.leaf 2 0x344f88d00e4f1c0) (.leaf 2 0xdd4cc40e080)))) (.node 2042491122613 (.node 2036723621887 (.leaf 3 0x69df9c70e021109a19b55c0) (.node 2037679328023 (.leaf 2 0x3c2d9f413c36600) (.leaf 2 0x13b157d4d2c0))) (.node 2112601759231 (.leaf 3 0x17318fe5c00065597992800) (.node 2113627455487 (.leaf 2 0x5c4eb404f040) (.leaf 2 0x26b0b0f610180))))) (.node 2130278744131 (.node 2129733881983 (.node 2128155213823 (.leaf 3 0x6ff83ca03c98c06390668f40) (.node 2129228041513 (.leaf 2 0x12ac0f844a8c0) (.leaf 2 0x14a3ba970e0c0))) (.node 2129762718751 (.leaf 3 0x105c0bd301fee814c140) (.node 2130253400329 (.leaf 2 0x6077a004e900) (.leaf 2 0x881eeb4c880)))) (.node 2182266481369 (.node 2133223075391 (.leaf 3 0x466ffacbc910bff3cc080) (.node 2137289521123 (.leaf 2 0x1d1a2df536190080) (.leaf 2 0x749d7e20292000))) (.node 2190069857341 (.leaf 3 0x928c09c43f2010e10cc55432400) (.node 2198745383689 (.leaf 2 0x601f10633452480) (.leaf 2 0xd55ffff8a1c0)))))) (.node 2429839474687 (.node 2381318193109 (.node 2207703956683 (.node 2203987616189 (.leaf 3 0x2817fde5d300002636600) (.node 2207208816667 (.leaf 2 0x95033ac850080) (.leaf 2 0x87dc88840))) (.node 2270570226503 (.leaf 3 0xccc2d41811bef74b980) (.node 2379994403197 (.leaf 2 0x2232d0ade6792840) (.leaf 2 0x7ac275d4f040)))) (.node 2410754557441 (.node 2399435964451 (.leaf 3 0x3fc54cde702072ffde7472480) (.node 2408334097441 (.leaf 2 0x10155b39b91100) (.leaf 2 0x8d1aa1494080f840))) (.node 2428904675551 (.leaf 3 0x5ab446f00a9ba48cf4fd1080) (.node 2429528959771 (.leaf 2 0x5f26b60d100) (.leaf 2 0x250239cceb4480))))) (.node 2498217854329 (.node 2488209349453 (.node 2452185318881 (.leaf 3 0x6206f149d0214f5fe091980) (.node 2488075214851 (.leaf 2 0xa5561a3143cf000) (.leaf 2 0x85c3df4c800))) (.node 2488629479551 (.leaf 3 0x6f946f8b82b46c55b826ceb4580) (.node 2494637672827 (.leaf 2 0xcb642895d0800) (.leaf 2 0xfc9246cd900)))) (.node 2518041802753 (.node 2508239190049 (.leaf 3 0x6d3d04b10684cf80d1000) (.node 2516676932281 (.leaf 2 0x6017fc6d2105c0) (.leaf 2 0x225343519e355c0))) (.node 2643679207297 (.leaf 3 0x1756c8909f48109c6bc0e180) (.node 2644946579159 (.leaf 2 0x45e3a10b040) (.leaf 2 0x3aa66cb64d0e8c0))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab14 : GoodC 2648048328703 := ⟨(.node 6529562929207 (.node 4258447959643 (.node 3287374644247 (.node 3152774299513 (.node 2797901828257 (.node 2668204259713 (.node 2664498690943 (.leaf 3 0x9279ca0af4e976ee0340d1100) (.leaf 3 0x402a9b2f3a6a89e55dd04f940)) (.node 2715192111007 (.leaf 3 0x3d4daf2d40275293ce500c0) (.node 2736702143443 (.leaf 2 0xa276b849c354c0) (.leaf 2 0x40593a211ce940f940)))) (.node 2931316227583 (.node 2862584066941 (.leaf 3 0xcb537777400c9c22b6f92080) (.node 2930941104061 (.leaf 2 0xb781a73c1234440) (.leaf 2 0xaca7e084e8c0))) (.node 2954537339713 (.leaf 3 0x245d65d9912bd2ea1151900) (.node 3016406005549 (.leaf 2 0x18d03e928e840) (.leaf 2 0x52cf74f8f040))))) (.node 3255719394943 (.node 3183201966667 (.node 3175207665473 (.leaf 3 0x1aa5b052d9828c24fb80f840) (.node 3183170629831 (.leaf 2 0xea9ad197e6034c0) (.leaf 2 0x81c1a64c880))) (.node 3255114884611 (.leaf 3 0x444d9ce7d0ba1127c0ebc8c880) (.node 3255317343937 (.leaf 2 0x27affc00e140) (.leaf 2 0x16ce4eeeede27ce980)))) (.node 3285485396107 (.node 3263976003583 (.leaf 3 0x13288a8f87c414cef2110900) (.node 3285303626083 (.leaf 2 0x3816f858011880) (.leaf 2 0x2d545770d48e280))) (.node 3285899042329 (.leaf 3 0x11204e206c22462f2ce980) (.node 3286697762923 (.leaf 2 0x2d554f4348c140) (.leaf 2 0x109c1c028f100)))))) (.node 3582209589247 (.node 3473284891861 (.node 3343937080273 (.node 3287788057093 (.leaf 3 0x366ce136026c6765fbd4e900) (.node 3287797463557 (.leaf 2 0x9fbbf8a900) (.leaf 2 0xd569ef3220f92140))) (.node 3432613863331 (.leaf 3 0xba2a2421e243bfe07eb611880) (.node 3466328767129 (.leaf 2 0x496dbd5fd1800) (.leaf 2 0x9411fa94840bc0)))) (.node 3571254040579 (.node 3545495501197 (.leaf 3 0x6a6c3bf1d081b0889874b2440) (.node 3553938476621 (.leaf 2 0x5c35e8a510880) (.leaf 2 0x7dd04f4691000))) (.node 3573412757503 (.leaf 3 0x38df400305ff2fca040) (.node 3580417255381 (.leaf 2 0x2f576c9050ac0) (.leaf 2 0x8cda2a743f2400))))) (.node 3741932818109 (.node 3713143185793 (.node 3621788695871 (.leaf 3 0x74d47c23606aae2fed0180) (.node 3624529707839 (.leaf 2 0x1d5509b34dc50080) (.leaf 2 0x3107c99150800))) (.node 3718504030963 (.leaf 3 0xb54db1e95f1d0916a04b8c0) (.node 3720446590207 (.leaf 2 0x37ea4a48e9c0) (.leaf 2 0x2c999ff7138ed1900)))) (.node 4041595903561 (.node 3981783162391 (.leaf 3 0x148746b0d8d9bdd73121f5540) (.node 3985727603329 (.leaf 2 0xa2af5fe87c164c80) (.leaf 2 0x27c229b804924c0))) (.node 4225116940021 (.leaf 3 0x66920952f18a21e7c0f9a691880) (.node 4227246913663 (.leaf 2 0x380956cd4f8c0) (.leaf 2 0x26ea0e04d34540))))))) (.node 4977225068617 (.node 4397999325283 (.node 4260558143617 (.node 4259013844993 (.node 4258897279513 (.leaf 3 0x9269f66e81c922074038ce8c0) (.node 4259005662979 (.leaf 2 0x16a9a59a3e0d880) (.leaf 2 0x1aa9ffdf8a900))) (.node 4259827400707 (.leaf 3 0x159ee48983549d1c6680f040) (.node 4260063085567 (.leaf 2 0x11a36a089140e080) (.leaf 2 0xf5060c04e800)))) (.node 4276974957769 (.node 4260607557631 (.leaf 3 0xd26ddffef2e1bbadbff40c800) (.node 4274612723683 (.leaf 2 0xa831dea151200) (.leaf 2 0xa13c6840))) (.node 4397207655391 (.leaf 3 0x3802fcef048caff6dce8692980) (.node 4397476016137 (.leaf 2 0x2f5ff984e1c0) (.leaf 2 0x17a2870b8c0))))) (.node 4797469033087 (.node 4648431989449 (.node 4413615767551 (.leaf 3 0x68a1ea408b9b435fff391100) (.node 4612056815491 (.leaf 2 0x29d8af545034540) (.leaf 2 0x7e40ff42118468cc0))) (.node 4762598914771 (.leaf 3 0x494aec0b66413ef3e5df92a40) (.node 4763384897011 (.leaf 2 0x12486cc998d040) (.leaf 2 0x5b2fe6578335472400)))) (.node 4859709085789 (.node 4821509010931 (.leaf 3 0x40523ce08231a91d4b00f8c0) (.node 4857907551667 (.leaf 2 0x9cf91cf3836540) (.leaf 2 0x561e359cf880))) (.node 4902407598017 (.leaf 3 0x4f09d063511ab067d743850880) (.node 4976161551721 (.leaf 2 0x766674787c3400) (.leaf 2 0x6aa7c3800)))))) (.node 5718364544029 (.node 5328952467361 (.node 5016478380097 (.node 5015569551361 (.leaf 3 0x27e47f301f185732de811840) (.node 5015946577801 (.leaf 2 0xb6719a001f9d355c0) (.leaf 2 0xdbd96300ea44c0))) (.node 5122130472127 (.leaf 3 0x2c688a241d40fcd7aebd181a4f00) (.node 5288600949301 (.leaf 2 0x52beb3b4852000) (.leaf 2 0x17be64b590b4480)))) (.node 5332201848991 (.node 5331385898497 (.leaf 3 0x2ffbf7963839bdf9a0568cc0) (.node 5332186639949 (.leaf 2 0xd12f54d004e0c0) (.leaf 2 0x1b434cb840))) (.node 5430379033207 (.leaf 3 0x468c47820cc148c4d6b9035500) (.node 5472423378943 (.leaf 2 0x4e3c65d4e4924c0) (.leaf 2 0x72743275025b5540))))) (.node 6307937091553 (.node 5909147942869 (.node 5862614634493 (.leaf 3 0xd74eabd27c47c6fc3cd0900) (.node 5908034893183 (.leaf 2 0x7c5a761cf040) (.leaf 2 0x155cb4c44f080))) (.node 6034201376333 (.leaf 3 0x7d8fea8c08f480158f000) (.node 6081388398601 (.leaf 2 0x5e4a811e92040) (.leaf 2 0xd1b5afe828c4436600)))) (.node 6366466908253 (.node 6357600304961 (.leaf 3 0x11a9b8a5b42039c4b54b92080) (.node 6366371821963 (.leaf 2 0x11a9bcc30210366e40) (.leaf 2 0x1257e996cb344c0))) (.node 6511409271313 (.leaf 3 0x1a246a2a3367839758f4ce900) (.node 6520415337223 (.leaf 2 0x6855bd8c34480) (.leaf 2 0x2b9602e7a840fc0)))))))) (.node 10320721635137 (.node 8518983749761 (.node 7141646407939 (.node 6738953730559 (.node 6571719488377 (.node 6562659958783 (.leaf 3 0x332a49001e270ff12f911800) (.node 6562697510911 (.leaf 2 0xbbae820c900) (.leaf 2 0x3066ffc80a2a5600))) (.node 6573428636683 (.leaf 3 0x13ab47fd9d12729d10d900) (.node 6588657268993 (.leaf 2 0x31ef800640fc0) (.leaf 2 0x1ff807880)))) (.node 6862469359489 (.node 6739336331263 (.leaf 3 0xc1d76d60e96210c00d040) (.node 6740216493067 (.leaf 2 0x125a8e8aac4f34500) (.leaf 2 0x952807f0f040))) (.node 7085431762687 (.leaf 3 0x3445f4e830e4009a7ab34f920c0) (.node 7086729591169 (.leaf 2 0x2140a9df0f900) (.leaf 2 0x9d8f660191a00))))) (.node 7499331898273 (.node 7193976645241 (.node 7146756898921 (.leaf 3 0x29ce2cd010022e4cdfcf080) (.node 7160834674549 (.leaf 2 0xdf31b66351040) (.leaf 2 0x3340764df65912c0))) (.node 7436613254887 (.leaf 3 0x475eca1c79a27272111012405500) (.node 7495122624511 (.leaf 2 0xb308f5a352000) (.leaf 2 0x12d78704d0c0)))) (.node 8146894338049 (.node 7962884061877 (.leaf 3 0xba5f1ee3a53b44f1f8d5ecf040) (.node 7963566318661 (.leaf 2 0x410502e3426540) (.leaf 2 0x92799dbab6792800))) (.node 8511577922593 (.leaf 3 0x6a836e7f29d1cd02901a0680d80) (.node 8517792401281 (.leaf 2 0x67ecbe8d10800) (.leaf 2 0x4943fd3934e100)))))) (.node 9297808160257 (.node 8727306960769 (.node 8521164783583 (.node 8519067627649 (.leaf 3 0x3549958cc0d06098d030124e80) (.node 8521148022883 (.leaf 2 0xb54c5f85efcf100) (.leaf 2 0x4778000b880))) (.node 8521181560831 (.leaf 3 0x270a7e00000c0c0) (.node 8725706862877 (.leaf 2 0x2773de90151900) (.leaf 2 0x41b387cef5b89f35440)))) (.node 8794951649443 (.node 8794415165467 (.leaf 3 0x9c8674a122326fbf00a91880) (.node 8794937500003 (.leaf 2 0x9bbc641ce880) (.leaf 2 0x377bf7cc080))) (.node 8826946571647 (.leaf 3 0x2fe000090f5aa53f0fee28d140) (.node 8830435393537 (.leaf 2 0xa1b86500e940) (.leaf 2 0x6d51ffa8e840))))) (.node 9954047487127 (.node 9714786223231 (.node 9597701893123 (.leaf 3 0x2e1956ca900a7f4ccf7013040) (.node 9638748254977 (.leaf 2 0x491e00b0f110100) (.leaf 2 0x5aa825dd31f10840))) (.node 9735360947197 (.leaf 3 0x167d9baf4110fd34b7c0f0c0) (.node 9806387740481 (.leaf 2 0x8219ae44d2535480) (.leaf 2 0x1aa62463e00be9b3440)))) (.node 10031890623649 (.node 9954574878847 (.leaf 3 0x13851bf8c818d0ad8d100) (.node 9979557085651 (.leaf 2 0x13040d64851880) (.leaf 2 0x1f33ee156492480))) (.node 10070319466231 (.leaf 3 0xf13e6cb9ff17e7c0f080) (.node 10072150159501 (.leaf 2 0x693b41110fa80) (.leaf 2 0xf344790a293080))))))) (.node 13021229535289 (.node 11725277491231 (.node 10664403697951 (.node 10604191995391 (.node 10328532477761 (.leaf 3 0x26643bf3480237c2c50e800) (.node 10581088044157 (.leaf 2 0x720ae1833d3040) (.leaf 2 0x2e3a08880))) (.node 10657982316031 (.leaf 3 0xefa714c47dd55824caa87d2080) (.node 10662761628163 (.leaf 2 0x2a0ffb10502c0) (.leaf 2 0x3a0ffa7cf800)))) (.node 11360880386017 (.node 10944826144393 (.leaf 3 0xa724da0b2217abcbc3142124cc0) (.node 10952526388129 (.leaf 2 0x1db8c340d9c0) (.leaf 2 0xd7c2ca261a635540))) (.node 11450336131669 (.leaf 3 0xd0e73ea6510263a1853fe92880) (.node 11723814735613 (.leaf 2 0x148a46ac0) (.leaf 2 0x3bf9208c840))))) (.node 12173507248531 (.node 11817568699009 (.node 11777711212699 (.leaf 3 0x4ecd26a682407e001ec4f940) (.node 11817512353783 (.leaf 2 0x4772ca672482480) (.leaf 2 0xb565fa2154d100))) (.node 11819749993087 (.leaf 3 0x6abfbf7fffcf9007d000d0c0) (.node 12061146570413 (.leaf 2 0x88960392d4b826355c0) (.leaf 2 0x2f5419412928c0)))) (.node 12727990280287 (.node 12615880214527 (.leaf 3 0x18e672731224e146050a4512140) (.node 12715198995017 (.leaf 2 0x92478ee1ea092940) (.leaf 2 0x38a5b6573440))) (.node 12732858656767 (.leaf 3 0x85584b3e211cdffe54d880) (.node 13020459587587 (.leaf 2 0x105eca887e53880) (.leaf 2 0x3670003ff8d080)))))) (.node 13480458452983 (.node 13143569851663 (.node 13123767762943 (.node 13040454999937 (.leaf 3 0x1a23d5ddce868a48b89e3f90f8c0) (.node 13048442028031 (.leaf 2 0xc567fb34f840) (.leaf 2 0xa2adb013bd28c0))) (.node 13141233049057 (.leaf 3 0x35572d0c818514693907fe84f940) (.node 13143036302167 (.leaf 2 0x36b0a203d2680) (.leaf 2 0xbb9b0524e880)))) (.node 13151085199393 (.node 13144747403287 (.leaf 3 0x10c94765e48074b2d24f900) (.node 13149240313411 (.leaf 2 0x124b0384c26412500) (.leaf 2 0x58ab3eef9f35480))) (.node 13375827250129 (.leaf 3 0xb8a9846d0a61adf5f703d1840) (.node 13480353038083 (.leaf 2 0x9269223c5cc8c0) (.leaf 2 0x101801e4d840))))) (.node 14525988509059 (.node 14282418312061 (.node 14177108563459 (.leaf 3 0x9239b4358d8298a487a608784fc0) (.node 14214322608001 (.leaf 2 0x1f36e4c3a91840) (.leaf 2 0xac0bb50011000))) (.node 14293541978113 (.leaf 3 0x146d92948fae6504000f0c0) (.node 14319078415009 (.leaf 2 0x1ffe48b4440) (.leaf 2 0x249a74f733b11b4400)))) (.node 15659718278401 (.node 14971000699537 (.leaf 3 0x911a141351a231b2e9983e0c3f4f2480) (.node 14971082112991 (.leaf 2 0x1268e2e68164d40) (.leaf 2 0x42c9acfbfe044118c0))) (.node 16293788676097 (.leaf 3 0x119b3f7d43e9c3c59cc5b852840) (.node 16966781931679 (.leaf 2 0x4748f0008e502480) (.leaf 2 0x1fcf0cb9142124c00))))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab15 : GoodC 17023054166281 := ⟨(.node 70368206127103 (.node 29983463463841 (.node 21315931094173 (.node 17654463061987 (.node 17519658603361 (.node 17042311217353 (.node 17033864949019 (.leaf 3 0x2d9beae340e72800680fc0) (.leaf 3 0xf7b3f1e680d51f62006010000)) (.node 17452599738241 (.leaf 3 0x6d6ff5e6443fff70cb4480) (.node 17454609760129 (.leaf 2 0x5b0500bf3f2440) (.leaf 2 0x9229c1fca952435440)))) (.node 17590038552577 (.node 17588930746369 (.leaf 3 0xc05bfa6f4a51ec9d0c1a920bc0) (.node 17589987184801 (.leaf 2 0x127805ab4f34540) (.leaf 2 0xefcec0a080))) (.node 17634044067359 (.leaf 3 0x3a2a707147cda41eb704210fb40) (.node 17654412552163 (.leaf 2 0x1d128222824500c0) (.leaf 2 0x34500387000))))) (.node 19610306526911 (.node 19195513886209 (.node 17660853944323 (.leaf 3 0x7d30f7ac200afe857dcf840) (.node 19193097454147 (.leaf 2 0xb54e6bfecbcf080) (.leaf 2 0x4125babd10000))) (.node 19432032420991 (.leaf 3 0x67e943d3092daabc123fcc800) (.node 19459500533887 (.leaf 2 0x47df43c042b65c0) (.leaf 2 0x12e9614051200)))) (.node 20061337445503 (.node 19908089912563 (.leaf 3 0x1aa41c92ee5e04f111eb4a51450040) (.node 19959129206543 (.leaf 2 0x12470bf4e0cf34440) (.leaf 2 0x11fc6e1a918c0))) (.node 20063939713921 (.leaf 3 0xa8b3b8303cf83ba6edc8f080) (.node 21149403747313 (.leaf 2 0x17f35848a92344c0) (.leaf 2 0x1f294e9151140)))))) (.node 26282466098113 (.node 25420815277171 (.node 21399255383873 (.node 21328644548033 (.leaf 3 0x2d5c39e7ef3426c608a100) (.node 21345579206113 (.leaf 2 0x2d558524d99b75480) (.leaf 2 0x124193cf07fd1100))) (.node 23450538213247 (.leaf 3 0x1250321238aea2939610dba9813980) (.node 23639453499391 (.leaf 2 0x1ffeb0260164d00) (.leaf 2 0x13ef9d6e1c94180)))) (.node 26045688119287 (.node 25425741646301 (.leaf 3 0x1d0f2d537d126ebc29890000) (.node 25451533695493 (.leaf 2 0xb15bb7326873440) (.leaf 2 0xe816935291080))) (.node 26247610629953 (.leaf 3 0x5885d080089018c8bfe2a425500) (.node 26250633576257 (.leaf 2 0x602805f900c0) (.leaf 2 0x16ce4f17b51880))))) (.node 26753110481719 (.node 26289494806573 (.node 26287035654457 (.leaf 3 0x4dd356dfd0002a3fe84f180) (.node 26287347322927 (.leaf 2 0x57687a17355c0) (.leaf 2 0x1e34030b4f840))) (.node 26354629076143 (.leaf 3 0x301230857a468c36dcfd75a2b5580) (.node 26750247349249 (.leaf 2 0xb821af69f53880) (.leaf 2 0x12dfc97a8f9c0)))) (.node 28643338698367 (.node 27666804659209 (.leaf 3 0x13fdfcdd9f3549e7cc480953040) (.node 28570067435521 (.leaf 2 0x2a2f09258754000) (.leaf 2 0x158efffcd080))) (.node 29748032229163 (.leaf 3 0x2cf7e5b91694c50068a9ca435500) (.node 29939160055807 (.leaf 2 0x58f9313be93040) (.leaf 2 0xccfbd80bd492480))))))) (.node 46900706020087 (.node 35263852302337 (.node 34904966439229 (.node 34071669738793 (.node 32667770297527 (.leaf 3 0x84c35e985fca86262e14fc52b4400) (.node 33817975309303 (.leaf 2 0x34a4b85332440) (.leaf 2 0x66f0fa70c92900))) (.node 34084461872161 (.leaf 3 0x1fff789840ca570651000) (.node 34903033409821 (.leaf 2 0x4efff7bce140) (.leaf 2 0x2f7d08a800)))) (.node 35177929621507 (.node 34992599990081 (.leaf 3 0x37cfc100e07efbc88d000) (.node 35177828976643 (.leaf 2 0x1d640e491853040) (.leaf 2 0x1fff87040))) (.node 35179957592419 (.leaf 3 0x25dffd19c047f18c80f940) (.node 35184036020737 (.leaf 2 0x124f847f0dc412400) (.leaf 2 0x67eeefbfcd100))))) (.node 40976914733701 (.node 38973333529577 (.node 35343099920383 (.leaf 3 0x57ff000044444fd385fed20c0) (.node 38391100473343 (.leaf 2 0x150bd0a59c54a80) (.leaf 2 0x5004783e6214140))) (.node 39814380379009 (.leaf 3 0x103f21bcd0350765b54ed936b13000) (.node 39816493924351 (.leaf 2 0x36cdd7bdc904f840) (.leaf 2 0x28d9cbe6e0c00013a00)))) (.node 42631946043391 (.node 42626741874697 (.leaf 3 0x93cd06ec05384d8b91eb2f294e4c40) (.node 42631823023843 (.leaf 2 0x6443fa3b90880) (.leaf 2 0x2ea80238d940))) (.node 42691159142431 (.leaf 3 0x4401c4a75a2032dfcb114636580) (.node 45749588983633 (.leaf 2 0xd52fd6da55a8541c0) (.leaf 2 0x6bca85f73a4b5580)))))) (.node 53493515669239 (.node 52091411492737 (.node 48744252729607 (.node 47264594659969 (.leaf 3 0x7ffc104646c27e80ce940) (.node 48273611010473 (.leaf 2 0x9ffdfe7f90880) (.leaf 2 0x2e9f536be53f4400))) (.node 50931325477177 (.leaf 3 0x1fd87e08c0909d997a42c754900) (.node 52091361790271 (.leaf 2 0x187005cd165532500) (.leaf 2 0xde023f3580)))) (.node 52572547162207 (.node 52491963632093 (.leaf 3 0x12502f901790253bd7637cd840) (.node 52567866353473 (.leaf 2 0x22634326d1492940) (.leaf 2 0x1c10c23d08c0))) (.node 52574560452607 (.leaf 3 0x391dfa19c02df26b48f800) (.node 52598019655843 (.leaf 2 0x4080000008463c0) (.leaf 2 0x72a3718ac12b4440))))) (.node 59877008572867 (.node 57140244905983 (.node 55354394278273 (.leaf 3 0x61f8c116229c3495b0c7d09c0) (.node 57140080377859 (.leaf 2 0xf3f64040dfd4880) (.leaf 2 0x124c37103cd040))) (.node 57304972243969 (.leaf 3 0x9ec8d61a62507f2f000051a40) (.node 59413558250573 (.leaf 2 0x418af897e52840) (.leaf 2 0xd4fa5ff6093840)))) (.node 69809931886207 (.node 59884547154049 (.leaf 3 0xb85fa290e863f958e8f040) (.node 68169452484607 (.leaf 2 0x319fa1913f0d5840) (.leaf 2 0x37d15ffc804a4164dc0))) (.node 70359751589887 (.leaf 3 0x7df9bfca1c9c7f5e047010940) (.node 70368004933123 (.leaf 2 0x27570031b420a6ad80) (.leaf 2 0x16ab33ff8f9ab5640)))))))) (.node 365976377756833 (.node 141286830506011 (.node 104989740080831 (.node 85382535510913 (.node 76768109014369 (.node 70536314986433 (.leaf 3 0x10709e86ad69948230000ea40) (.node 70643062079521 (.leaf 2 0x3341e775eb011180) (.leaf 2 0x18c3153250040))) (.node 80533661832991 (.leaf 3 0xcf841ce6e85502ea60a96ce50124c00) (.node 85263283648703 (.leaf 2 0xa24dc907470560a6ad80) (.leaf 2 0x4919a9c444743480)))) (.node 96493758213817 (.node 91499177967229 (.leaf 3 0x248692ce77e7d5324ad4c19c8c53000) (.node 91592675357929 (.leaf 2 0x28739ed28d2800) (.leaf 2 0x3449646a1221455180))) (.node 104182722580483 (.leaf 3 0x7093fe7e42a29c415e3a7715880) (.node 104386837737337 (.leaf 2 0x12499235342f13000) (.leaf 2 0x248c64346fd11880))))) (.node 116207908070941 (.node 105195988615807 (.node 105147485079961 (.leaf 3 0x14c17a0644d9a6fecc104e940) (.node 105148763087161 (.leaf 2 0xfe35b7cd0f34440) (.leaf 2 0x6a92f43d0b940))) (.node 110708752648321 (.leaf 3 0xf45570d2d9948de5e1cd151180) (.node 114279617919361 (.leaf 2 0x14ea1d2aea72ace4d00) (.leaf 2 0xc9242d80f000)))) (.node 136338620023873 (.node 130851576345697 (.leaf 3 0x1aa494359bd5172cb55d10954c570d50c0) (.node 136336904232961 (.leaf 2 0x19bafccd0f815800) (.leaf 2 0xe7fd000e800))) (.node 140710607263777 (.leaf 3 0x1821faf71d0e7ffc0b880) (.node 140719031453443 (.leaf 2 0xb5523fb4fccf080) (.leaf 2 0x24a7fa8d1193d3840)))))) (.node 210296029436281 (.node 183171834401953 (.node 159829327774453 (.node 156901977755647 (.leaf 3 0x1d970391484bd13a1f9400b92d6000) (.node 156991228408121 (.leaf 2 0x40abe7457928c0) (.leaf 2 0x1ced045dd15040))) (.node 169571677207459 (.leaf 3 0x22346596c81463377ad6fa554040) (.node 178958920587409 (.leaf 2 0xbcad65ab29404440) (.leaf 2 0x3443a8ea45dee15040)))) (.node 208340012022851 (.node 203443184729921 (.leaf 3 0x8166e0826559066ef7bebc511140) (.node 208327084736611 (.leaf 2 0x1a9e8a11c130c0) (.leaf 2 0xbe9cf879e35440))) (.node 208748289909493 (.leaf 3 0x4896f7c83bfc7648baf9e0f8118c0) (.node 209980384395581 (.leaf 2 0x1241c126bc2853040) (.leaf 2 0x927dd0e1c93880))))) (.node 272675622887977 (.node 229496648195677 (.node 210296631099769 (.leaf 3 0xd12a55894342dbf1cd0e000) (.node 228559177154593 (.leaf 2 0x2d98de621a56c516000) (.leaf 2 0x3ff2c0b100))) (.node 254812856131391 (.leaf 3 0x1db2f9d841e95849092c4ffe15040) (.node 270544318433281 (.leaf 2 0x512f10aaa995800) (.leaf 2 0x15d1fc05b0014840)))) (.node 310677566390143 (.node 281472287641609 (.leaf 3 0x992cf2c78fa90536bd1daf355840) (.node 281474439839743 (.leaf 2 0x808bdff0f040) (.leaf 2 0x50b486f00f056940))) (.node 321055247677441 (.leaf 3 0x688899027cb151589b00c87cfc55100) (.node 330396232029121 (.leaf 2 0x49209d85d475ad634600) (.leaf 2 0x21ab343ffec294b16080))))))) (.node 1125887792669539 (.node 565073021109451 (.node 453823420202881 (.node 420009411221663 (.node 378230917824469 (.leaf 3 0x154a7eae114816354d03ce396080) (.node 407452279230511 (.leaf 2 0x200faa014f940) (.leaf 2 0x49a0e13f445fa16080))) (.node 420595680872449 (.leaf 3 0xd541f3f017d074421bccd44f000) (.node 442835099744641 (.leaf 2 0x913b093f63df52b35580) (.leaf 2 0x137d3baed001634400)))) (.node 521645907731233 (.node 458907426506761 (.leaf 3 0xaf9d90a9e714b241d89b5487395100) (.node 459016039825291 (.leaf 2 0x3b40974e080) (.leaf 2 0x105188ec0f6d5800))) (.node 545355544131583 (.leaf 3 0x35506befe1f14fad331e9d000f900) (.node 562944400171561 (.leaf 2 0x10693a8008a081001634500) (.leaf 2 0x6a211a91bad48c0))))) (.node 841185140942623 (.node 700947259427203 (.node 637062085378051 (.leaf 3 0x7583587e4528b18a9073f8257140) (.node 682109834097667 (.leaf 2 0x2a69e506cb556840) (.leaf 2 0x1bfda89167d3940))) (.node 808089471970783 (.leaf 3 0x2126209f6b60af921878ff30d47568c0) (.node 833462025720817 (.leaf 2 0x46921116ea1ffd5840) (.leaf 2 0x8000bd8190000)))) (.node 961890341401361 (.node 841192966850017 (.leaf 3 0xb55102ef292450be3c3921a5500) (.node 914242103443489 (.leaf 2 0x284a9c7063d3d7900) (.leaf 2 0x688887b45ce8d2ab54c0))) (.node 1116966383246281 (.leaf 3 0x5f8a9fcd077ab05a8d87e016217800) (.node 1125761394137983 (.leaf 2 0xff7be4210e2b04c0) (.leaf 2 0x16aa00004900f940)))))) (.node 3359687751370943 (.node 1901237603663681 (.node 1401191108339713 (.node 1130146042218859 (.leaf 3 0x347fc1001425841ef9390080) (.node 1353564283756543 (.leaf 2 0x9b7f8b16513040) (.leaf 2 0x1261632d93729057140))) (.node 1682167681769473 (.leaf 3 0x313882a59b0b014abd28c3d0fd7940) (.node 1712018223528841 (.leaf 2 0x36567a1c03ffd3200) (.leaf 2 0xa61dc08992880)))) (.node 2234203365703681 (.node 2180863999606783 (.leaf 3 0x9cf3cb374e38c0085e9d2966116800) (.node 2233932766492561 (.leaf 2 0x208615f8110170c0) (.leaf 2 0x1f7834773f24c0))) (.node 2457011063887189 (.leaf 3 0xe0386f281cac9ffdf7e0000ac35500) (.node 2568436930609663 (.leaf 2 0xb8ac9af835dd6840) (.leaf 2 0x1a233ffc7ec069d98daa4fc0))))) (.node 16749001772247553 (.node 8154011396204321 (.node 4468379961294721 (.leaf 3 0x62801420cfc8320cb6980680c55800) (.node 5116668869162593 (.leaf 2 0x5ff0d6f1f03056840) (.leaf 2 0x1f9cd462d5a3419840))) (.node 10191155742705667 (.leaf 3 0x4ffec3433f27980c0fd84a4a42459000) (.node 12103331656630273 (.leaf 2 0xcb5fceb32d8c188c0) (.leaf 2 0x2a4f2c04fafc19080)))) (.node 34902488553263113 (.node 20980180343653249 (.leaf 3 0x24ae7f140041184fd8ec5ffac019080) (.node 27388572782727073 (.leaf 2 0x1418352e0435e91a080) (.leaf 2 0x6a8d3dfaef232dbd9840))) (.node 46889827264456081 (.leaf 3 0x1a22d23edfee25081a80fbfeedff53040) (.node 144113674035927553 (.leaf 2 0x1655ce87cdd596d2680) (.leaf 2 0xbc0002c1079fcbfde840))))))))), by decide +kernel⟩
private def tabRoot : GoodC 0 := (GoodC.join 11784923851 (GoodC.join 401285281 (GoodC.join 33548287 (GoodC.join 3135487 tab0 tab1) (GoodC.join 133152769 tab2 tab3)) (GoodC.join 2519708647 (GoodC.join 1039980547 tab4 tab5) (GoodC.join 5589768523 tab6 tab7))) (GoodC.join 266286161923 (GoodC.join 49741239169 (GoodC.join 23755587511 tab8 tab9) (GoodC.join 110743210009 tab10 tab11)) (GoodC.join 2648048328703 (GoodC.join 788482129217 tab12 tab13) (GoodC.join 17023054166281 tab14 tab15))))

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
private def done0 : PLift (Dead 12242 75 [12241,8191,1663,991,73,127,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal0 := pack done0.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Dead 3405824 141 [3405823,1048573,131071,9343,127,6121,8221,16381,2029567]) := ⟨replay [] (by decide +kernel)⟩
private def seal1 := pack done1.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Dead 524288 118 [524287,16381,8221,6121,127,991,1663,9343,131071]) := ⟨replay [seal1] (by decide +kernel)⟩
private def seal2 := pack done2.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Dead 8192 73 [8191,4111,1663,991,73,127,6121]) := ⟨replay [seal0,seal2] (by decide +kernel)⟩
private def seal3 := pack done3.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Dead 12242 77 [12241,7927,4111,1663,73,127,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal4 := pack done4.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Dead 524288 115 [524287,131071,16381,7933,13,12553,24481,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal5 := pack done5.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Dead 1015424 124 [1015423,524287,131071,8191,127,9931,12553,783421]) := ⟨replay [] (by decide +kernel)⟩
private def seal6 := pack done6.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Dead 524288 116 [524287,131071,8191,127,7933,9931,12553,391711]) := ⟨replay [seal6] (by decide +kernel)⟩
private def seal7 := pack done7.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Dead 262112 97 [262111,12553,9931,7933,127,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal8 := pack done8.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Dead 6122 56 [6121,127,13,43,73,191,3967]) := ⟨replay [seal5,seal7,seal8] (by decide +kernel)⟩
private def seal9 := pack done9.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Dead 63464 84 [63463,8191,73,127,5503,9931,24481]) := ⟨replay [] (by decide +kernel)⟩
private def seal10 := pack done10.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Dead 783422 134 [783421,131071,8191,127,5503,7933,19861,149503,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal11 := pack done11.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Dead 262112 114 [262111,131071,12241,127,5503,7933,19861,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal12 := pack done12.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Dead 1048448 134 [1048447,524287,97927,73,127,5503,19861,131071,1015423]) := ⟨replay [] (by decide +kernel)⟩
private def seal13 := pack done13.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Dead 524288 120 [524287,97927,8191,73,127,5503,7933,19861,131071]) := ⟨replay [seal13] (by decide +kernel)⟩
private def seal14 := pack done14.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Dead 19862 81 [19861,7933,5503,127,73,8191,12241]) := ⟨replay [seal11,seal12,seal14] (by decide +kernel)⟩
private def seal15 := pack done15.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Dead 391712 108 [391711,131071,5503,7933,9931,18541,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal16 := pack done16.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Dead 1566848 132 [1566847,1015423,131071,73,127,5503,9931,16381,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal17 := pack done17.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Dead 1048574 125 [1048573,16381,9931,5503,127,73,12241,131071,1015423]) := ⟨replay [seal17] (by decide +kernel)⟩
private def seal18 := pack done18.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Dead 1015424 124 [1015423,131071,12241,73,127,5503,9931,16381,524287]) := ⟨replay [seal18] (by decide +kernel)⟩
private def seal19 := pack done19.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Dead 524288 117 [524287,16381,9931,7933,5503,127,73,12241,131071]) := ⟨replay [seal19] (by decide +kernel)⟩
private def seal20 := pack done20.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Dead 391712 103 [391711,16381,9931,7933,5503,127,73,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal21 := pack done21.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Dead 16382 81 [16381,9931,7933,5503,127,73,12241]) := ⟨replay [seal20,seal21] (by decide +kernel)⟩
private def seal22 := pack done22.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Dead 12242 80 [12241,8191,73,127,5503,7933,9931]) := ⟨replay [seal10,seal15,seal16,seal22] (by decide +kernel)⟩
private def seal23 := pack done23.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Dead 1397762 126 [1397761,131071,24481,9343,13,191,8191,63463,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal24 := pack done24.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Dead 16777184 146 [16777183,1048447,131071,9343,5503,127,13,191,63463,12534271]) := ⟨replay [] (by decide +kernel)⟩
private def seal25 := pack done25.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Dead 524288 125 [524287,63463,8191,191,13,127,5503,9343,24481,131071]) := ⟨replay [seal24,seal25] (by decide +kernel)⟩
private def seal26 := pack done26.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Dead 63464 89 [63463,8191,191,13,127,5503,9343,24481]) := ⟨replay [seal26] (by decide +kernel)⟩
private def seal27 := pack done27.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done28 : PLift (Dead 16382 86 [16381,9343,7933,5503,127,13,191,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal28 := pack done28.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done29 : PLift (Dead 391712 112 [391711,131071,5503,127,191,7933,121453,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal29 := pack done29.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done30 : PLift (Dead 131072 102 [131071,8191,5503,127,191,7933,12241,121453]) := ⟨replay [seal29] (by decide +kernel)⟩
private def seal30 := pack done30.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done31 : PLift (Dead 97928 87 [97927,7933,191,127,5503,8191,60727]) := ⟨replay [] (by decide +kernel)⟩
private def seal31 := pack done31.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done32 : PLift (Dead 12242 81 [12241,7933,191,127,5503,7591,8191]) := ⟨replay [seal30,seal31] (by decide +kernel)⟩
private def seal32 := pack done32.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done33 : PLift (Dead 6122 63 [6121,3967,191,73,13,127,5503]) := ⟨replay [seal23,seal27,seal28,seal32] (by decide +kernel)⟩
private def seal33 := pack done33.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done34 : PLift (Dead 26408 78 [26407,16381,3967,191,12241,25111]) := ⟨replay [] (by decide +kernel)⟩
private def seal34 := pack done34.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done35 : PLift (Dead 24482 73 [24481,3301,191,73,43,3967,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal35 := pack done35.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done36 : PLift (Dead 4194272 137 [4194271,524287,9343,191,43,3967,52813,783421,2096893]) := ⟨replay [] (by decide +kernel)⟩
private def seal36 := pack done36.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done37 : PLift (Dead 67108352 141 [67108351,1048447,9343,191,43,3967,52813,783421,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal37 := pack done37.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done38 : PLift (Dead 783422 124 [783421,52813,8191,3967,43,191,9343,131071,524287]) := ⟨replay [seal36,seal37] (by decide +kernel)⟩
private def seal38 := pack done38.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done39 : PLift (Dead 262112 104 [262111,52813,12241,3967,43,191,9343,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal39 := pack done39.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done40 : PLift (Dead 52814 82 [52813,12241,8191,3967,43,191,9343]) := ⟨replay [seal38,seal39] (by decide +kernel)⟩
private def seal40 := pack done40.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done41 : PLift (Dead 131072 96 [131071,12241,3967,43,191,3301,9343,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal41 := pack done41.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done42 : PLift (Dead 26408 69 [26407,9343,191,43,7933,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal42 := pack done42.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done43 : PLift (Dead 2096894 125 [2096893,783421,26407,191,73,43,7933,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal43 := pack done43.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done44 : PLift (Dead 783422 117 [783421,26407,8191,191,73,43,7933,131071,524287]) := ⟨replay [seal43] (by decide +kernel)⟩
private def seal44 := pack done44.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done45 : PLift (Dead 524288 116 [524287,131071,7933,43,73,191,8191,26407,391711]) := ⟨replay [seal44] (by decide +kernel)⟩
private def seal45 := pack done45.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done46 : PLift (Dead 524288 116 [524287,131071,12241,7933,43,73,191,26407,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal46 := pack done46.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done47 : PLift (Dead 262112 97 [262111,26407,191,73,43,7933,12241,131071]) := ⟨replay [seal46] (by decide +kernel)⟩
private def seal47 := pack done47.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done48 : PLift (Dead 524288 115 [524287,131071,12241,7933,43,8191,26407,223087]) := ⟨replay [] (by decide +kernel)⟩
private def seal48 := pack done48.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done49 : PLift (Dead 131072 92 [131071,12241,7933,43,73,191,8191,26407]) := ⟨replay [seal45,seal47,seal48] (by decide +kernel)⟩
private def seal49 := pack done49.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done50 : PLift (Dead 26408 75 [26407,8191,191,73,43,7933,12241]) := ⟨replay [seal49] (by decide +kernel)⟩
private def seal50 := pack done50.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done51 : PLift (Dead 524288 109 [524287,24481,8191,3301,191,73,43,7933,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal51 := pack done51.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done52 : PLift (Dead 12242 72 [12241,7933,43,73,191,3301,8191]) := ⟨replay [seal50,seal51] (by decide +kernel)⟩
private def seal52 := pack done52.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done53 : PLift (Dead 8192 71 [8191,6121,3301,191,73,43,7933]) := ⟨replay [seal52] (by decide +kernel)⟩
private def seal53 := pack done53.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done54 : PLift (Dead 12242 72 [12241,6277,3967,191,3301,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal54 := pack done54.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done55 : PLift (Dead 6122 57 [6121,3301,191,73,43,3967]) := ⟨replay [seal34,seal35,seal40,seal41,seal42,seal53,seal54] (by decide +kernel)⟩
private def seal55 := pack done55.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done56 : PLift (Dead 131072 103 [131071,52813,8191,5503,191,73,6121,126943]) := ⟨replay [] (by decide +kernel)⟩
private def seal56 := pack done56.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done57 : PLift (Dead 8192 77 [8191,5503,3301,191,73,3967,6121]) := ⟨replay [seal56] (by decide +kernel)⟩
private def seal57 := pack done57.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done58 : PLift (Dead 5504 63 [5503,3301,191,73,3061,3967]) := ⟨replay [seal57] (by decide +kernel)⟩
private def seal58 := pack done58.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done59 : PLift (Dead 524288 117 [524287,63463,12553,1531,191,127,1663,16381,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal59 := pack done59.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done60 : PLift (Dead 25083392 156 [25083391,1048573,5503,1663,127,191,9343,131071,524221,8123383]) := ⟨replay [] (by decide +kernel)⟩
private def seal60 := pack done60.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done61 : PLift (Dead 1015424 143 [1015423,524221,131071,9343,191,127,1663,5503,48991,524287]) := ⟨replay [seal60] (by decide +kernel)⟩
private def seal61 := pack done61.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done62 : PLift (Dead 388112 120 [388111,131071,9343,7933,1663,5503,48991,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal62 := pack done62.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done63 : PLift (Dead 262112 116 [262111,48991,5503,1663,127,191,7933,9343,131071]) := ⟨replay [seal61,seal62] (by decide +kernel)⟩
private def seal63 := pack done63.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done64 : PLift (Dead 9344 89 [9343,7933,1531,191,127,1663,5503,8191]) := ⟨replay [seal63] (by decide +kernel)⟩
private def seal64 := pack done64.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done65 : PLift (Dead 3968 61 [3967,1531,191,73,43,127,1663]) := ⟨replay [seal59,seal64] (by decide +kernel)⟩
private def seal65 := pack done65.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done66 : PLift (Dead 131072 88 [131071,8191,1663,191,3061,7873,12553]) := ⟨replay [] (by decide +kernel)⟩
private def seal66 := pack done66.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done67 : PLift (Dead 524288 111 [524287,50221,16381,191,31,127,1663,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal67 := pack done67.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done68 : PLift (Dead 524288 116 [524287,131071,1663,127,31,191,16381,50221,391711]) := ⟨replay [] (by decide +kernel)⟩
private def seal68 := pack done68.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done69 : PLift (Dead 524288 115 [524287,131071,12241,1663,31,16381,50221,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal69 := pack done69.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done70 : PLift (Dead 131072 92 [131071,12241,1663,127,31,191,16381,50221]) := ⟨replay [seal67,seal68,seal69] (by decide +kernel)⟩
private def seal70 := pack done70.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done71 : PLift (Dead 50222 75 [50221,16381,191,31,127,1663,12241]) := ⟨replay [seal70] (by decide +kernel)⟩
private def seal71 := pack done71.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done72 : PLift (Dead 1048574 124 [1048573,223087,63487,16381,43,127,1663,24481,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal72 := pack done72.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done73 : PLift (Dead 63488 83 [63487,16381,191,73,43,127,1663,24481]) := ⟨replay [seal72] (by decide +kernel)⟩
private def seal73 := pack done73.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done74 : PLift (Dead 650511872 171 [650511871,33548287,43,131071,391711,1048573,65011447,303775741]) := ⟨replay [] (by decide +kernel)⟩
private def seal74 := pack done74.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done75 : PLift (Dead 33548288 145 [33548287,1270531,18541,43,131071,391711,1048573,8126431]) := ⟨replay [seal74] (by decide +kernel)⟩
private def seal75 := pack done75.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done76 : PLift (Dead 1048574 127 [1048573,391711,131071,16381,191,43,1663,18541,253951]) := ⟨replay [seal75] (by decide +kernel)⟩
private def seal76 := pack done76.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done77 : PLift (Dead 33554168 148 [33554167,8126431,18541,1663,43,191,16381,6267367,16777183]) := ⟨replay [] (by decide +kernel)⟩
private def seal77 := pack done77.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done78 : PLift (Dead 33548288 156 [33548287,8126431,4194271,18541,1663,43,191,6267367,16777183]) := ⟨replay [] (by decide +kernel)⟩
private def seal78 := pack done78.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done79 : PLift (Dead 8126432 140 [8126431,4194271,524287,18541,1663,43,191,16381,6267367]) := ⟨replay [seal77,seal78] (by decide +kernel)⟩
private def seal79 := pack done79.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done80 : PLift (Dead 4194272 132 [4194271,524287,253951,18541,1663,43,191,16381,783421]) := ⟨replay [seal79] (by decide +kernel)⟩
private def seal80 := pack done80.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done81 : PLift (Dead 8126432 146 [8126431,3405823,524287,18541,43,191,16381,131071,6267367]) := ⟨replay [] (by decide +kernel)⟩
private def seal81 := pack done81.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done82 : PLift (Dead 2373248 134 [2373247,524287,253951,1663,43,191,16381,131071,783421]) := ⟨replay [] (by decide +kernel)⟩
private def seal82 := pack done82.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done83 : PLift (Dead 783422 127 [783421,131071,16381,191,43,1663,18541,253951,524287]) := ⟨replay [seal80,seal81,seal82] (by decide +kernel)⟩
private def seal83 := pack done83.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done84 : PLift (Dead 391712 107 [391711,131071,16381,191,43,1663,18541,253951]) := ⟨replay [seal76,seal83] (by decide +kernel)⟩
private def seal84 := pack done84.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done85 : PLift (Dead 1048574 108 [1048573,253951,18541,1663,43,191,16381,97927]) := ⟨replay [] (by decide +kernel)⟩
private def seal85 := pack done85.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done86 : PLift (Dead 131072 92 [131071,18541,1663,31,43,191,16381,97927]) := ⟨replay [] (by decide +kernel)⟩
private def seal86 := pack done86.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done87 : PLift (Dead 18542 72 [18541,12241,1663,31,43,191,16381]) := ⟨replay [seal84,seal85,seal86] (by decide +kernel)⟩
private def seal87 := pack done87.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done88 : PLift (Dead 16382 71 [16381,191,73,43,31,127,1663,12241]) := ⟨replay [seal71,seal73,seal87] (by decide +kernel)⟩
private def seal88 := pack done88.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done89 : PLift (Dead 262112 109 [262111,131071,12241,191,127,1663,85303,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal89 := pack done89.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done90 : PLift (Dead 524288 126 [524287,131071,85303,1663,127,191,8191,97927,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal90 := pack done90.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done91 : PLift (Dead 131072 96 [131071,85303,1663,127,73,191,8191,97927]) := ⟨replay [seal90] (by decide +kernel)⟩
private def seal91 := pack done91.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done92 : PLift (Dead 12242 73 [12241,8191,191,73,127,1663,10663]) := ⟨replay [seal89,seal91] (by decide +kernel)⟩
private def seal92 := pack done92.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done93 : PLift (Dead 783422 145 [783421,524287,253951,191,1663,9343,131071,524221,699007]) := ⟨replay [] (by decide +kernel)⟩
private def seal93 := pack done93.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done94 : PLift (Dead 507902 118 [507901,262111,131071,9343,1663,127,43,191,391711]) := ⟨replay [] (by decide +kernel)⟩
private def seal94 := pack done94.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done95 : PLift (Dead 391712 117 [391711,253951,191,43,127,1663,9343,131071,262111]) := ⟨replay [seal93,seal94] (by decide +kernel)⟩
private def seal95 := pack done95.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done96 : PLift (Dead 783422 142 [783421,524287,253951,43,1663,9343,131071,262111,776221]) := ⟨replay [] (by decide +kernel)⟩
private def seal96 := pack done96.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done97 : PLift (Dead 6267368 145 [6267367,524287,131071,9343,1663,43,253951,388111,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal97 := pack done97.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done98 : PLift (Dead 524288 141 [524287,391711,131071,9343,1663,43,253951,388111,524221]) := ⟨replay [seal97] (by decide +kernel)⟩
private def seal98 := pack done98.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done99 : PLift (Dead 391712 121 [391711,262111,131071,9343,1663,43,253951,388111]) := ⟨replay [seal96,seal98] (by decide +kernel)⟩
private def seal99 := pack done99.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done100 : PLift (Dead 262112 112 [262111,131071,9343,1663,127,43,191,12241,253951]) := ⟨replay [seal95,seal99] (by decide +kernel)⟩
private def seal100 := pack done100.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done101 : PLift (Dead 131072 94 [131071,9343,1663,127,31,43,191,8191,12241]) := ⟨replay [seal100] (by decide +kernel)⟩
private def seal101 := pack done101.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done102 : PLift (Dead 262112 98 [262111,97927,9343,1663,127,43,191,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal102 := pack done102.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done103 : PLift (Dead 524288 120 [524287,131071,8191,43,31,1663,9343,97927,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal103 := pack done103.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done104 : PLift (Dead 524288 121 [524287,131071,191,43,31,127,1663,9343,97927,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal104 := pack done104.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done105 : PLift (Dead 4194272 127 [4194271,524221,191,43,31,127,1663,9343,97927,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal105 := pack done105.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done106 : PLift (Dead 524288 122 [524287,97927,9343,1663,127,31,43,191,131071,524221]) := ⟨replay [seal105] (by decide +kernel)⟩
private def seal106 := pack done106.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done107 : PLift (Dead 1270532 132 [1270531,131071,8191,43,127,9343,97927,253951,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal107 := pack done107.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done108 : PLift (Dead 8126432 158 [8126431,3405823,97927,9343,127,43,191,524287,2096893,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal108 := pack done108.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done109 : PLift (Dead 33554168 156 [33554167,8126431,1270531,43,127,9343,97927,1048447,16777183]) := ⟨replay [] (by decide +kernel)⟩
private def seal109 := pack done109.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done110 : PLift (Dead 8126432 148 [8126431,1270531,524287,43,127,9343,97927,1048447,4194271]) := ⟨replay [seal109] (by decide +kernel)⟩
private def seal110 := pack done110.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done111 : PLift (Dead 4194272 142 [4194271,1048447,253951,97927,9343,1663,127,43,191,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal111 := pack done111.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done112 : PLift (Dead 1048574 137 [1048573,131071,191,43,127,1663,9343,97927,253951,1048447]) := ⟨replay [seal111] (by decide +kernel)⟩
private def seal112 := pack done112.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done113 : PLift (Dead 1048448 136 [1048447,253951,97927,9343,1663,127,43,191,131071,524287]) := ⟨replay [seal108,seal110,seal112] (by decide +kernel)⟩
private def seal113 := pack done113.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done114 : PLift (Dead 803498 130 [803497,253951,97927,1663,127,191,8191,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal114 := pack done114.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done115 : PLift (Dead 507902 111 [507901,131071,8191,191,43,127,1663,9343,97927]) := ⟨replay [] (by decide +kernel)⟩
private def seal115 := pack done115.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done116 : PLift (Dead 388112 114 [388111,131071,8191,43,1663,9343,97927,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal116 := pack done116.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done117 : PLift (Dead 262112 115 [262111,131071,191,43,127,1663,9343,97927,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal117 := pack done117.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done118 : PLift (Dead 131072 97 [131071,8191,191,43,31,127,1663,9343,97927]) := ⟨replay [seal103,seal104,seal106,seal107,seal113,seal114,seal115,seal116,seal117] (by decide +kernel)⟩
private def seal118 := pack done118.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done119 : PLift (Dead 262112 93 [262111,12241,191,43,127,1663,9343,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal119 := pack done119.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done120 : PLift (Dead 524288 124 [524287,63487,9343,1663,127,43,191,8191,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal120 := pack done120.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done121 : PLift (Dead 131072 105 [131071,12241,8191,191,43,127,1663,9343,63487]) := ⟨replay [seal120] (by decide +kernel)⟩
private def seal121 := pack done121.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done122 : PLift (Dead 63488 88 [63487,9343,1663,127,43,191,8191,12241]) := ⟨replay [seal119,seal121] (by decide +kernel)⟩
private def seal122 := pack done122.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done123 : PLift (Dead 131072 96 [131071,9343,6121,1663,127,191,8191,10663]) := ⟨replay [] (by decide +kernel)⟩
private def seal123 := pack done123.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done124 : PLift (Dead 8192 69 [8191,191,73,43,31,127,1663,6121]) := ⟨replay [seal88,seal92,seal101,seal102,seal118,seal122,seal123] (by decide +kernel)⟩
private def seal124 := pack done124.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done125 : PLift (Dead 12242 65 [12241,7873,191,43,1663,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal125 := pack done125.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done126 : PLift (Dead 4194272 117 [4194271,524287,62983,6121,43,73,16381,1270531]) := ⟨replay [] (by decide +kernel)⟩
private def seal126 := pack done126.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done127 : PLift (Dead 524288 110 [524287,62983,6121,1663,43,73,191,16381,131071]) := ⟨replay [seal126] (by decide +kernel)⟩
private def seal127 := pack done127.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done128 : PLift (Dead 524288 90 [524287,8191,1663,43,73,191,7873,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal128 := pack done128.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done129 : PLift (Dead 524288 95 [524287,7873,191,73,43,1663,8191,391711]) := ⟨replay [] (by decide +kernel)⟩
private def seal129 := pack done129.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done130 : PLift (Dead 262112 76 [262111,1663,43,73,191,7873,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal130 := pack done130.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done131 : PLift (Dead 8192 70 [8191,6121,1663,43,73,191,7873]) := ⟨replay [seal127,seal128,seal129,seal130] (by decide +kernel)⟩
private def seal131 := pack done131.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done132 : PLift (Dead 388112 80 [388111,12553,31,1663,12241,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal132 := pack done132.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done133 : PLift (Dead 524288 108 [524287,131071,12241,1663,127,191,12553,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal133 := pack done133.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done134 : PLift (Dead 253952 89 [253951,12553,191,127,1663,12241,131071]) := ⟨replay [seal133] (by decide +kernel)⟩
private def seal134 := pack done134.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done135 : PLift (Dead 6122 56 [6121,1663,127,31,43,73,191]) := ⟨replay [seal124,seal125,seal131,seal132,seal134] (by decide +kernel)⟩
private def seal135 := pack done135.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done136 : PLift (Dead 24482 65 [24481,191,73,31,127,1663,5503]) := ⟨replay [] (by decide +kernel)⟩
private def seal136 := pack done136.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done137 : PLift (Dead 65011448 134 [65011447,6267367,1048573,18541,5503,131071,1270531]) := ⟨replay [] (by decide +kernel)⟩
private def seal137 := pack done137.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done138 : PLift (Dead 1048574 121 [1048573,253951,18541,191,1663,5503,131071,783421]) := ⟨replay [seal137] (by decide +kernel)⟩
private def seal138 := pack done138.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done139 : PLift (Dead 253952 95 [253951,18541,191,1663,5503,12241,131071]) := ⟨replay [seal138] (by decide +kernel)⟩
private def seal139 := pack done139.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done140 : PLift (Dead 131072 93 [131071,6121,191,73,31,127,1663,5503,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal140 := pack done140.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done141 : PLift (Dead 1073733344 168 [1073733343,260045791,74167,6121,5503,262111,1048573,650511871]) := ⟨replay [] (by decide +kernel)⟩
private def seal141 := pack done141.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done142 : PLift (Dead 607576064 167 [607576063,33554167,1048573,262111,5503,6121,1270531,260045791]) := ⟨replay [] (by decide +kernel)⟩
private def seal142 := pack done142.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done143 : PLift (Dead 524288 133 [524287,253951,74167,6121,191,1663,5503,131071,262111]) := ⟨replay [seal141,seal142] (by decide +kernel)⟩
private def seal143 := pack done143.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done144 : PLift (Dead 16777184 144 [16777183,131071,5503,1663,191,6121,74167,524221,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal144 := pack done144.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done145 : PLift (Dead 262112 114 [262111,131071,5503,1663,191,6121,74167,253951]) := ⟨replay [seal143,seal144] (by decide +kernel)⟩
private def seal145 := pack done145.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done146 : PLift (Dead 131072 96 [131071,8191,5503,1663,31,191,6121,74167]) := ⟨replay [seal145] (by decide +kernel)⟩
private def seal146 := pack done146.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done147 : PLift (Dead 524288 129 [524287,63487,6121,191,73,127,1663,5503,131071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal147 := pack done147.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done148 : PLift (Dead 262112 109 [262111,63487,6121,191,73,127,1663,5503,131071]) := ⟨replay [seal147] (by decide +kernel)⟩
private def seal148 := pack done148.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done149 : PLift (Dead 524288 125 [524287,63487,6121,191,127,5503,8191,131071,485593]) := ⟨replay [] (by decide +kernel)⟩
private def seal149 := pack done149.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done150 : PLift (Dead 149504 115 [149503,63487,6121,191,127,1663,5503,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal150 := pack done150.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done151 : PLift (Dead 131072 104 [131071,8191,5503,1663,127,73,191,6121,63487]) := ⟨replay [seal148,seal149,seal150] (by decide +kernel)⟩
private def seal151 := pack done151.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done152 : PLift (Dead 8192 76 [8191,5503,1663,127,31,73,191,6121]) := ⟨replay [seal140,seal146,seal151] (by decide +kernel)⟩
private def seal152 := pack done152.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done153 : PLift (Dead 5504 62 [5503,1663,127,31,73,191,3061]) := ⟨replay [seal136,seal139,seal152] (by decide +kernel)⟩
private def seal153 := pack done153.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done154 : PLift (Dead 2031104 122 [2031103,131071,16381,1663,43,191,3061,18541,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal154 := pack done154.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done155 : PLift (Dead 1048574 114 [1048573,131071,16381,3967,1663,43,191,3061,18541]) := ⟨replay [] (by decide +kernel)⟩
private def seal155 := pack done155.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done156 : PLift (Dead 131072 94 [131071,16381,3967,1663,43,191,3061,18541]) := ⟨replay [seal154,seal155] (by decide +kernel)⟩
private def seal156 := pack done156.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done157 : PLift (Dead 388112 108 [388111,131071,3061,43,1663,3967,9343,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal157 := pack done157.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done158 : PLift (Dead 1048574 124 [1048573,131071,9343,1663,127,43,191,3061,8191,126943]) := ⟨replay [] (by decide +kernel)⟩
private def seal158 := pack done158.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done159 : PLift (Dead 1048448 130 [1048447,131071,9343,1663,127,43,191,3061,126943,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal159 := pack done159.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done160 : PLift (Dead 524288 123 [524287,126943,8191,3061,191,43,127,1663,9343,131071]) := ⟨replay [seal158,seal159] (by decide +kernel)⟩
private def seal160 := pack done160.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done161 : PLift (Dead 131072 104 [131071,9343,1663,127,43,191,3061,8191,126943]) := ⟨replay [seal160] (by decide +kernel)⟩
private def seal161 := pack done161.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done162 : PLift (Dead 9344 82 [9343,3967,1663,127,43,191,3061,8191]) := ⟨replay [seal157,seal161] (by decide +kernel)⟩
private def seal162 := pack done162.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done163 : PLift (Dead 131072 87 [131071,7933,3061,191,43,127,1663,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal163 := pack done163.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done164 : PLift (Dead 1048574 84 [1048573,12241,3967,1663,127,43,73,191]) := ⟨replay [] (by decide +kernel)⟩
private def seal164 := pack done164.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done165 : PLift (Dead 12242 64 [12241,3967,1663,127,43,73,191]) := ⟨replay [seal164] (by decide +kernel)⟩
private def seal165 := pack done165.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done166 : PLift (Dead 3968 62 [3967,1663,127,43,73,191,3061]) := ⟨replay [seal156,seal162,seal163,seal165] (by decide +kernel)⟩
private def seal166 := pack done166.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done167 : PLift (Dead 1532 47 [1531,191,73,43,31,13,127]) := ⟨replay [seal9,seal33,seal55,seal58,seal65,seal66,seal135,seal153,seal166] (by decide +kernel)⟩
private def seal167 := pack done167.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done168 : PLift (Dead 262112 94 [262111,63463,1531,127,73,191,1117,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal168 := pack done168.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done169 : PLift (Dead 195968 96 [195967,63463,127,73,191,1117,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal169 := pack done169.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done170 : PLift (Dead 131072 89 [131071,8191,1117,191,73,127,1531,63463]) := ⟨replay [seal168,seal169] (by decide +kernel)⟩
private def seal170 := pack done170.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done171 : PLift (Dead 571904 119 [571903,131071,8191,191,73,127,7933,48991,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal171 := pack done171.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done172 : PLift (Dead 524288 110 [524287,48991,7933,127,73,191,1117,8191,131071]) := ⟨replay [seal171] (by decide +kernel)⟩
private def seal172 := pack done172.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done173 : PLift (Dead 131072 91 [131071,8191,1117,191,73,127,7933,48991]) := ⟨replay [seal172] (by decide +kernel)⟩
private def seal173 := pack done173.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done174 : PLift (Dead 48992 74 [48991,7933,127,73,191,1117,8191]) := ⟨replay [seal173] (by decide +kernel)⟩
private def seal174 := pack done174.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done175 : PLift (Dead 8192 69 [8191,1117,191,73,127,1531,7933]) := ⟨replay [seal170,seal174] (by decide +kernel)⟩
private def seal175 := pack done175.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done176 : PLift (Dead 149504 91 [149503,16381,3061,1117,191,31,127,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal176 := pack done176.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done177 : PLift (Dead 8192 62 [8191,127,31,73,191,1117,3061]) := ⟨replay [seal176] (by decide +kernel)⟩
private def seal177 := pack done177.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done178 : PLift (Dead 9932 74 [9931,8191,991,43,127,1531,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal178 := pack done178.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done179 : PLift (Dead 25112 73 [25111,8191,1531,127,7927,9931]) := ⟨replay [] (by decide +kernel)⟩
private def seal179 := pack done179.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done180 : PLift (Dead 19862 71 [19861,8191,1531,127,43,73,7927]) := ⟨replay [] (by decide +kernel)⟩
private def seal180 := pack done180.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done181 : PLift (Dead 524288 114 [524287,131071,9931,7927,43,8191,18541,195967]) := ⟨replay [] (by decide +kernel)⟩
private def seal181 := pack done181.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done182 : PLift (Dead 131072 88 [131071,9931,7927,43,1531,8191,18541]) := ⟨replay [seal181] (by decide +kernel)⟩
private def seal182 := pack done182.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done183 : PLift (Dead 131072 88 [131071,9931,7927,73,43,127,1531,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal183 := pack done183.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done184 : PLift (Dead 16382 76 [16381,1531,127,13,43,191,7927,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal184 := pack done184.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done185 : PLift (Dead 8192 68 [8191,1531,127,13,43,73,191,7927]) := ⟨replay [seal179,seal180,seal182,seal183,seal184] (by decide +kernel)⟩
private def seal185 := pack done185.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done186 : PLift (Dead 131072 92 [131071,7927,1531,127,43,191,8191,121453]) := ⟨replay [] (by decide +kernel)⟩
private def seal186 := pack done186.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done187 : PLift (Dead 524288 121 [524287,242911,48991,7927,43,8191,131071,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal187 := pack done187.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done188 : PLift (Dead 8192 71 [8191,7591,191,43,127,1531,7927]) := ⟨replay [seal186,seal187] (by decide +kernel)⟩
private def seal188 := pack done188.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done189 : PLift (Dead 1048448 112 [1048447,131071,7927,1531,127,13,191,6277,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal189 := pack done189.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done190 : PLift (Dead 131072 86 [131071,7927,1531,127,13,191,6277,8191]) := ⟨replay [seal189] (by decide +kernel)⟩
private def seal190 := pack done190.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done191 : PLift (Dead 6278 53 [6277,991,191,13,127,1531]) := ⟨replay [seal190] (by decide +kernel)⟩
private def seal191 := pack done191.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done192 : PLift (Dead 16382 73 [16381,5503,991,191,73,13,127,1531]) := ⟨replay [] (by decide +kernel)⟩
private def seal192 := pack done192.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done193 : PLift (Dead 524288 115 [524287,131071,1531,127,73,991,5503,9931,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal193 := pack done193.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done194 : PLift (Dead 195968 98 [195967,9931,5503,991,73,127,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal194 := pack done194.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done195 : PLift (Dead 131072 91 [131071,8191,1531,127,73,991,5503,9931]) := ⟨replay [seal193,seal194] (by decide +kernel)⟩
private def seal195 := pack done195.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done196 : PLift (Dead 9932 74 [9931,5503,991,73,127,1531,8191]) := ⟨replay [seal195] (by decide +kernel)⟩
private def seal196 := pack done196.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done197 : PLift (Dead 524288 102 [524287,9343,5503,991,13,1531,8191,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal197 := pack done197.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done198 : PLift (Dead 3135488 126 [3135487,524287,127,13,191,5503,9343,524221,2029567]) := ⟨replay [] (by decide +kernel)⟩
private def seal198 := pack done198.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done199 : PLift (Dead 262112 84 [262111,1531,127,13,191,991,5503,9343]) := ⟨replay [seal198] (by decide +kernel)⟩
private def seal199 := pack done199.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done200 : PLift (Dead 2096894 113 [2096893,524287,9343,5503,991,191,13,127,195967]) := ⟨replay [] (by decide +kernel)⟩
private def seal200 := pack done200.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done201 : PLift (Dead 2147483648 154 [2147483647,131071,8191,127,13,191,5503,9343,2029567,100335583]) := ⟨replay [] (by decide +kernel)⟩
private def seal201 := pack done201.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done202 : PLift (Dead 3135488 118 [3135487,131071,8191,127,13,191,5503,9343,2029567]) := ⟨replay [seal201] (by decide +kernel)⟩
private def seal202 := pack done202.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done203 : PLift (Dead 131072 96 [131071,8191,1531,127,13,191,991,5503,9343]) := ⟨replay [seal202] (by decide +kernel)⟩
private def seal203 := pack done203.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done204 : PLift (Dead 8192 72 [8191,1531,127,13,73,191,991,5503]) := ⟨replay [seal192,seal196,seal197,seal199,seal200,seal203] (by decide +kernel)⟩
private def seal204 := pack done204.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done205 : PLift (Dead 524288 100 [524287,9931,5503,73,127,1531,7927,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal205 := pack done205.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done206 : PLift (Dead 5504 59 [5503,991,191,73,13,127,1531]) := ⟨replay [seal204,seal205] (by decide +kernel)⟩
private def seal206 := pack done206.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done207 : PLift (Dead 1532 52 [1531,127,13,43,73,191,991]) := ⟨replay [seal178,seal185,seal188,seal191,seal206] (by decide +kernel)⟩
private def seal207 := pack done207.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done208 : PLift (Dead 384 45 [383,127,13,31,43,73,191]) := ⟨replay [seal167,seal175,seal177,seal207] (by decide +kernel)⟩
private def seal208 := pack done208.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done209 : PLift (Dead 263072 92 [263071,60733,127,191,3967,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal209 := pack done209.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done210 : PLift (Dead 131072 87 [131071,8191,3967,191,127,8221,60733]) := ⟨replay [seal209] (by decide +kernel)⟩
private def seal210 := pack done210.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done211 : PLift (Dead 30368 69 [30367,8191,3967,191,127,8221]) := ⟨replay [seal210] (by decide +kernel)⟩
private def seal211 := pack done211.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done212 : PLift (Dead 2096894 116 [2096893,131071,13,191,3967,18541,524287,1052287]) := ⟨replay [] (by decide +kernel)⟩
private def seal212 := pack done212.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done213 : PLift (Dead 67108352 119 [67108351,1048573,18541,3967,191,13,8221,2096893]) := ⟨replay [] (by decide +kernel)⟩
private def seal213 := pack done213.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done214 : PLift (Dead 2031104 118 [2031103,1048447,131071,8221,13,191,18541,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal214 := pack done214.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done215 : PLift (Dead 1048448 108 [1048447,131071,8221,13,191,3967,18541,524287]) := ⟨replay [seal212,seal213,seal214] (by decide +kernel)⟩
private def seal215 := pack done215.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done216 : PLift (Dead 851864 104 [851863,131071,8221,191,3967,18541,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal216 := pack done216.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done217 : PLift (Dead 524288 101 [524287,18541,8191,3967,191,13,8221,131071]) := ⟨replay [seal215,seal216] (by decide +kernel)⟩
private def seal217 := pack done217.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done218 : PLift (Dead 131072 82 [131071,8221,13,191,3967,8191,18541]) := ⟨replay [seal217] (by decide +kernel)⟩
private def seal218 := pack done218.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done219 : PLift (Dead 18542 65 [18541,8191,3967,191,13,8221]) := ⟨replay [seal218] (by decide +kernel)⟩
private def seal219 := pack done219.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done220 : PLift (Dead 16382 65 [16381,3967,191,73,13,127,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal220 := pack done220.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done221 : PLift (Dead 8192 63 [8191,3967,191,73,13,127,4111]) := ⟨replay [seal211,seal219,seal220] (by decide +kernel)⟩
private def seal221 := pack done221.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done222 : PLift (Dead 131072 87 [131071,32887,191,73,13,127,8191,63463]) := ⟨replay [] (by decide +kernel)⟩
private def seal222 := pack done222.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done223 : PLift (Dead 8192 64 [8191,4111,127,13,73,191,7933]) := ⟨replay [seal222] (by decide +kernel)⟩
private def seal223 := pack done223.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done224 : PLift (Dead 7934 51 [7933,191,73,13,127,4111]) := ⟨replay [seal223] (by decide +kernel)⟩
private def seal224 := pack done224.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done225 : PLift (Dead 4112 50 [4111,127,13,73,191,3967]) := ⟨replay [seal221,seal224] (by decide +kernel)⟩
private def seal225 := pack done225.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done226 : PLift (Dead 131072 75 [131071,8191,3301,191,73,31,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal226 := pack done226.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done227 : PLift (Dead 8192 57 [8191,3301,191,73,31,4111]) := ⟨replay [seal226] (by decide +kernel)⟩
private def seal227 := pack done227.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done228 : PLift (Dead 52814 70 [52813,16447,3967,73,191,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal228 := pack done228.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done229 : PLift (Dead 52814 65 [52813,16381,3967,257,73,191]) := ⟨replay [] (by decide +kernel)⟩
private def seal229 := pack done229.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done230 : PLift (Dead 524288 107 [524287,63487,8191,257,191,1663,18541,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal230 := pack done230.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done231 : PLift (Dead 524288 119 [524287,388111,131071,8191,73,1663,16447,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal231 := pack done231.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done232 : PLift (Dead 1270532 122 [1270531,524221,253951,16447,73,127,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal232 := pack done232.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done233 : PLift (Dead 1048574 121 [1048573,524221,253951,16447,1663,191,73,127,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal233 := pack done233.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done234 : PLift (Dead 524288 123 [524287,262111,131071,73,1663,16447,253951,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal234 := pack done234.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done235 : PLift (Dead 262112 100 [262111,131071,127,73,191,1663,16447,253951]) := ⟨replay [seal232,seal233,seal234] (by decide +kernel)⟩
private def seal235 := pack done235.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done236 : PLift (Dead 242798 83 [242797,16447,191,31,127,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal236 := pack done236.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done237 : PLift (Dead 149504 93 [149503,16447,1663,191,31,127,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal237 := pack done237.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done238 : PLift (Dead 131072 82 [131071,8191,127,31,73,191,1663,16447]) := ⟨replay [seal231,seal235,seal236,seal237] (by decide +kernel)⟩
private def seal238 := pack done238.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done239 : PLift (Dead 16448 65 [16447,1663,191,73,31,127,8191]) := ⟨replay [seal238] (by decide +kernel)⟩
private def seal239 := pack done239.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done240 : PLift (Dead 524288 123 [524287,263167,131071,73,1663,16381,253951,388111]) := ⟨replay [] (by decide +kernel)⟩
private def seal240 := pack done240.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done241 : PLift (Dead 253952 90 [253951,16381,1663,191,73,127,257,131071]) := ⟨replay [seal240] (by decide +kernel)⟩
private def seal241 := pack done241.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done242 : PLift (Dead 253952 91 [253951,131071,257,127,191,16381,242797]) := ⟨replay [] (by decide +kernel)⟩
private def seal242 := pack done242.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done243 : PLift (Dead 16777184 135 [16777183,4194271,257,127,191,1663,16381,149503,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal243 := pack done243.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done244 : PLift (Dead 8126432 130 [8126431,524287,149503,16381,1663,191,127,257,4194271]) := ⟨replay [seal243] (by decide +kernel)⟩
private def seal244 := pack done244.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done245 : PLift (Dead 524288 120 [524287,149503,16381,1663,191,127,257,131071,253951]) := ⟨replay [seal244] (by decide +kernel)⟩
private def seal245 := pack done245.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done246 : PLift (Dead 149504 88 [149503,16381,1663,191,31,127,257,131071]) := ⟨replay [seal245] (by decide +kernel)⟩
private def seal246 := pack done246.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done247 : PLift (Dead 131072 77 [131071,257,127,31,73,191,1663,16381]) := ⟨replay [seal241,seal242,seal246] (by decide +kernel)⟩
private def seal247 := pack done247.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done248 : PLift (Dead 16382 60 [16381,1663,191,73,31,127,257]) := ⟨replay [seal247] (by decide +kernel)⟩
private def seal248 := pack done248.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done249 : PLift (Dead 258 39 [257,127,13,31,73,191]) := ⟨replay [seal225,seal227,seal228,seal229,seal230,seal239,seal248] (by decide +kernel)⟩
private def seal249 := pack done249.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done250 : PLift (Dead 524288 86 [524287,9343,283,43,31,13,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal250 := pack done250.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done251 : PLift (Dead 9344 50 [9343,283,43,31,13,8191]) := ⟨replay [seal250] (by decide +kernel)⟩
private def seal251 := pack done251.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done252 : PLift (Dead 8192 43 [8191,73,13,31,43,283]) := ⟨replay [seal251] (by decide +kernel)⟩
private def seal252 := pack done252.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done253 : PLift (Dead 44 24 [3,3,13,31,37,43]) := ⟨replay [seal3,seal4,seal208,seal249,seal252] (by decide +kernel)⟩
private def seal253 := pack done253.down

private theorem no_solution : Dead 44 24 [3,3,13,31,37,43] := seal253.dead

theorem root_implies_leaf (dead : Dead 44 24 [3,3,13,31,37,43]) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H4 := by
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
    have e : ([3,3,13,31,37,43] : List ℕ).prod = 5770557 := by decide
    exact ⟨a, by rw [e]; exact ha⟩
  · have e : 3*([3,3,13,31,37,43] : List ℕ).prod = 17311671 := by decide
    rw [e]
    change 16777216*(∏ q ∈ Q,(q+1)) < 17311671*∏ q ∈ Q,q
    change 2^24*(∏ q ∈ Q,(q+1)) < 3*5770557*(∏ q ∈ Q,q) at below
    omega
  · have e : 3*([3,3,13,31,37,43] : List ℕ).prod = 17311671 := by decide
    rw [e]
    change 2^64*17311671*(∏ q ∈ Q,q) ≤ (2^64+1)*16777216*∏ q ∈ Q,(q+1)
    change 2^256*(3*5770557)*(∏ q ∈ Q,q) ≤ (2^256+1)*(2^24)*(∏ q ∈ Q,(q+1)) at near
    change 2^24*(∏ q ∈ Q,(q+1)) < 3*5770557*(∏ q ∈ Q,q) at below
    linarith

end Supply43H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H4 :=
  Supply43H4.root_implies_leaf Supply43H4.no_solution
