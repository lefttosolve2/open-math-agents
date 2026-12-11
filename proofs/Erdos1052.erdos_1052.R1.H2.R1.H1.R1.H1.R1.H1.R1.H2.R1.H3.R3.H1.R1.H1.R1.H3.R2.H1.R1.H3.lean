import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1

/-! This is the case of @mkahugu's reduction splitting by 47/61/103 in which 103 lies in the set
and 47, 61 do not. The supply here is 3²·31·37·43·103, with every remaining prime above 43 and
other than 47, 61 and 103. A least remaining prime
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

namespace Supply43H3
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
private def tab0 : GoodC 0 := ⟨(.node 65983 (.node 12381 (.node 2469 (.node 383 (.node 111 (.node 43 (.node 9 (.leaf 2 0x6a0a03f28288a069862ffed3c170f364cd5952040c307ff03c1) (.leaf 3 0x24ac1a18204432d93354c164ffd7fb0ac3b284a505082feb7c0)) (.node 73 (.leaf 2 0x8d3c1607b56d7c0) (.leaf 3 0x1ba0aa47b2f424435944458912328ffa6f4140c0b6aecbc0))) (.node 257 (.node 129 (.leaf 2 0x8dd73e02871251bcc0) (.leaf 3 0xb5527e0a49fe1a4d9220711390493febbc0)) (.node 309 (.leaf 3 0x181ca88e164927d1fb0a0695e8d223eb3c0) (.leaf 3 0x10a0b0a10a2a8a4ff55f018a2102b1815070c207905feafc0)))) (.node 1031 (.node 657 (.node 557 (.leaf 2 0x315150caa27d0f81d405b50de93c0) (.leaf 3 0x1d415a06f31ec192347002800)) (.node 823 (.leaf 3 0x899b2c16cc4a9e6f3deb0f4a4a6ae63c0) (.leaf 3 0x1ead1a2f00783228183e8fa0fa07532b7c0))) (.node 1487 (.node 1147 (.leaf 2 0xe6c50b647a0fc0765700) (.leaf 3 0x1d11703247a7f704128b1042440)) (.node 2063 (.leaf 3 0x21c1aa25ba043507ec7d83080) (.leaf 3 0x1a4d661041f20809ead80))))) (.node 6789 (.node 4463 (.node 3937 (.node 3061 (.leaf 2 0x754fe098818493d80) (.leaf 3 0xb6acf7d864302c2b4080fd279c380806b3c0)) (.node 4111 (.leaf 3 0x6ca928cd1f3be0180c0a0b27a1fe162c2693c0) (.leaf 3 0x41ad5a6f2e270ceacef80a110c438493ea7c0))) (.node 5461 (.node 4933 (.leaf 2 0x214a647ce07433485a99be63c0) (.leaf 3 0x8374673e0c15d5a4f035326fc0)) (.node 6121 (.leaf 3 0xc7d1125baafd432db0d52d5e9bc0) (.leaf 3 0x927bc3101055d737a1f6175416d41e7bc0)))) (.node 9417 (.node 7967 (.node 7873 (.leaf 2 0x99ab37eda284c2230493e77c0) (.leaf 3 0xaa4693e0c153767bec37ab467bc0)) (.node 8221 (.leaf 3 0xc64e7b0a0bdb84a927d6fe02053c0) (.leaf 3 0x1b657790382f06ce4f41e0d1696cc0c533357e77c0))) (.node 11811 (.node 9871 (.leaf 2 0x250f21413e67d1100acb9322abe63c0) (.leaf 3 0x40ed1acf84140b06299ca999fa7f0170c0b6ae93c0)) (.node 11903 (.leaf 3 0x2c9d61007099b95ff0d4688eae67c0) (.leaf 3 0x80b0ad130927f37fd0815551728be4fde1c87f5677c0)))))) (.node 28737 (.node 20367 (.node 16383 (.node 13577 (.node 13081 (.leaf 2 0x5aa63d611531644a9be53c0) (.leaf 3 0xa42862f43f40eaa161f30e5380e0e9bc0)) (.node 14829 (.leaf 2 0x10b0a5323ccfb712d6f566fc0) (.leaf 3 0x5b29fe0e2eccf02e9eae80))) (.node 18429 (.node 16469 (.leaf 2 0x10f803b1a242e488268fe83c0) (.leaf 3 0x5505f5739f7917ca0668e5fd0302f4667c0)) (.node 18831 (.leaf 3 0x37f708082b4b1a4a8d215fe7bf01c38342c9e7fc0) (.leaf 3 0x669af02149a1ba39af462622ac6e67c0)))) (.node 25111 (.node 23781 (.node 22557 (.leaf 2 0x10675663d205380) (.leaf 3 0xb6af4d10d334349e5fc262c973154de53c0)) (.node 24571 (.leaf 3 0x4051b399fe8255737750855480) (.leaf 3 0x10a7665be11026933473fe08873567fc0))) (.node 26573 (.node 26161 (.leaf 2 0x16e93f92260d2693c0) (.leaf 3 0x1b379c1807cd93f36240d268bc0)) (.node 28029 (.leaf 3 0xe54d792232c97f360b858366e57c0) (.leaf 3 0x249a4884b1c9ffae100601c1415d5f4de0887482ae9bc0))))) (.node 45041 (.node 36671 (.node 31991 (.node 29663 (.leaf 2 0x229194c51e7bf385746c0) (.leaf 3 0x117142c52145f9df40c41dc63445653c0)) (.node 35389 (.leaf 3 0xeaa6f1040cfe00abb24fc0) (.leaf 3 0x9ad5f0a13ca2cded830468dc0))) (.node 39503 (.node 37659 (.leaf 2 0x10a12d623cd7ba223500) (.leaf 3 0x7aa5fe7110a4a119737cffc605f4680)) (.node 39861 (.leaf 3 0x5dd37e082434693dc30c0) (.leaf 3 0xf568f75a2c3081babf6cc524cd1595e5fc0)))) (.node 54239 (.node 49143 (.node 47491 (.leaf 2 0x202f4771286040) (.leaf 3 0x1061b32ff80841dd5a3f3f0b030468e4fc0)) (.node 50221 (.leaf 3 0x124a7bd129b485482f97f830d0768e7fc0) (.leaf 3 0x20485099be5be7450408100c1021abf9df0686418d60ce77c0))) (.node 57471 (.node 55623 (.leaf 2 0x3abc40ef6640) (.leaf 3 0x7027aad6628e79566bc0)) (.node 63463 (.leaf 3 0xa6b0635a4cc7a30314c2ec0) (.leaf 3 0x3acac6e87fa892af8147fc0))))))) (.node 194587 (.node 114941 (.node 84093 (.node 74167 (.node 73153 (.node 67671 (.leaf 2 0x2140df6745e00ea6600) (.leaf 3 0xb669ce2dd1c8c75500)) (.node 73713 (.leaf 2 0x5ae2063c0) (.leaf 3 0x3fab35e043334663e0d3e81babe40))) (.node 78691 (.node 75333 (.leaf 2 0x24842c0d36687c0) (.leaf 3 0x61b3673f3c2da89168a26884b9be73c0)) (.node 79719 (.leaf 3 0xd5308eaf39e029aa67e3090326bc0) (.leaf 3 0x609100c6af9af4415917d1065490493e00)))) (.node 98297 (.node 95967 (.node 90227 (.leaf 2 0x4196cd579745c1a2075123e67c0) (.leaf 3 0x41ea8482ac4706d485cdf40)) (.node 97309 (.leaf 3 0xcb6a9a6fc04b6740c46adc0) (.leaf 3 0x33fc0f061b341e6a284fc0))) (.node 102073 (.node 99053 (.leaf 2 0x9b548508d1f39e1880304cdf80) (.leaf 3 0x6ca3f588b498668e73c05688aec0)) (.node 106291 (.leaf 3 0xd18e042d98dc460c0) (.leaf 3 0xf558be2c67d580d850568984357e5bc0))))) (.node 153233 (.node 132071 (.node 120157 (.node 117847 (.leaf 2 0x10a4b9e76af99f5c8601b3663c0) (.leaf 3 0xe8e41899c901426740)) (.node 127937 (.leaf 3 0x13649ff9120a0b6aea3ea08d1b24fc0) (.leaf 3 0x2a1814d5eb3c093623337f0d8cf56c0))) (.node 146301 (.node 141711 (.leaf 2 0x18f46c346fc0) (.leaf 3 0x21b102acaf905754c0)) (.node 149503 (.leaf 3 0xd92deea2815a337e27d697249e4fc0) (.leaf 3 0x5bc01c02416dbaabc0)))) (.node 170581 (.node 157951 (.node 156971 (.leaf 2 0x89e6a8e5bf49198675657c0) (.leaf 3 0x2d92dfe8481bd596fbc43aa67c0)) (.node 162933 (.leaf 3 0x1945b01a58edd1cc7b9c59448ec0) (.leaf 3 0x83c996f2ec645aa0bf76031204cde00))) (.node 189967 (.node 188949 (.leaf 2 0xdb263e080b36667c0) (.leaf 3 0xb0ad01f7ac4ad309c5e8dc0)) (.node 190461 (.leaf 3 0x41b366bf1100a6ae3811366c0) (.leaf 3 0x712a666af96f6152d417ca2acae77c0)))))) (.node 285693 (.node 235449 (.node 212291 (.node 197069 (.node 195967 (.leaf 2 0xeead2ff2122740) (.leaf 3 0x2291306037473de682863c0)) (.node 210943 (.leaf 2 0xa860f37e8605940) (.leaf 3 0x5468ccc0502bab2fe38288bc0))) (.node 223453 (.node 212587 (.leaf 2 0x3952fe044800) (.leaf 3 0x2c2666fc945018972044d317f37e6ba39ec36663c0)) (.node 226007 (.leaf 3 0x1aa4ff8592e750ca5640) (.leaf 3 0x34723e180a10266f6e5c6218a46e57c0)))) (.node 262111 (.node 253921 (.node 237287 (.leaf 2 0x62879b94fc50b35580) (.leaf 3 0x35507ce2314c2b5b3667c0)) (.node 254851 (.leaf 3 0x428405cdf48c282428403219a5493fd3ff0adba6bc0) (.leaf 3 0x2c1a57389d1fa1f043fe101736700))) (.node 264127 (.node 263071 (.leaf 2 0x1306cdf80a7641e4eafc0) (.leaf 3 0xc502487e01c0c862891e6fc0)) (.node 283111 (.leaf 3 0x4a4e2610d17f6145bc0) (.leaf 3 0x42828493e43c1806350df980935540))))) (.node 325799 (.node 301341 (.node 292601 (.node 289591 (.leaf 2 0x3d5616260dd5f00) (.leaf 3 0x15a2627d0f6306fd4342a53c0)) (.node 300103 (.leaf 3 0x3bf2017061b335ec6287bc0) (.leaf 3 0x754b7f063b3848165ba63c0))) (.node 315283 (.node 306511 (.leaf 2 0x2325fd090d096af80) (.leaf 3 0x3ec96f3f8b15fcfc3463c0)) (.node 318873 (.leaf 3 0xee9dfa824d5e5615060568e77c0) (.leaf 3 0xb1543734408e6680)))) (.node 379471 (.node 340903 (.node 338539 (.leaf 2 0x99b27fe046840) (.leaf 3 0xad197f1d06428d9368f31ea19a464a9b407e57c0)) (.node 360401 (.leaf 3 0xf6c1a0601ed5cffb0b8e0334653c0) (.leaf 3 0x1ab220f91cb627a66d00))) (.node 383811 (.node 379553 (.leaf 2 0x10d41c9ff0b1a981f40) (.leaf 3 0x14145523f32091b34ec48c0)) (.node 389173 (.leaf 3 0x16ac2421a0b9bb4071366e00) (.leaf 3 0x2fecc170a869393f3d46280)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab1 : GoodC 393187 := ⟨(.node 1019519 (.node 699007 (.node 562483 (.node 448509 (.node 408673 (.node 398653 (.node 393191 (.leaf 2 0x32099a395f040a6ae40) (.leaf 3 0xc33b3d3b8318c1818ecf47ec2b80)) (.node 401749 (.leaf 2 0x4fdfd19b6740) (.leaf 3 0x1af824615ad5f6b23014164e8bc0))) (.node 425081 (.node 411897 (.leaf 2 0x32d99afe1417a5677c0) (.leaf 3 0x2d9bfe1439ed10390c76653c0)) (.node 445001 (.leaf 3 0x23ab7bb4340c168dcfff0675700) (.leaf 3 0x2bd994f918bdb399417d3364fc0)))) (.node 507873 (.node 459761 (.node 451989 (.leaf 2 0x2af46d590cc307eae7bc0) (.leaf 3 0x3445087e14364b664fc0)) (.node 470889 (.leaf 3 0xf82ac1240) (.leaf 3 0xc31ab2de4089089d1dc0a36680))) (.node 511829 (.node 509857 (.leaf 2 0xb753fe0a76680) (.leaf 3 0x504f0d82f234aa28164dc0)) (.node 524287 (.leaf 3 0x18b76a3dc1c5be018774740) (.leaf 3 0x1d529f2b238077567fc000d81c144eafc0))))) (.node 599549 (.node 574801 (.node 566911 (.node 566809 (.leaf 2 0xcd90de34141748e77c0) (.leaf 3 0x223b8290f0ad1ce7f06050b66d1e4fc0)) (.node 571383 (.leaf 3 0x35a5d1f0c334a8d1f03f8d1b287c0) (.leaf 3 0x20c96f50c24e891986f565bc0))) (.node 583853 (.node 579109 (.leaf 2 0x8593be3c600f2653c0) (.leaf 3 0x1168dd486082ad88b0db54e4e67c0)) (.node 589749 (.leaf 3 0xd81e8c91aea95f540b75600) (.leaf 3 0xe78000e3b24fc13435657c0)))) (.node 637733 (.node 611447 (.node 602543 (.leaf 2 0xb56c90574640) (.leaf 3 0xea9e041a0aea5237e102057c0)) (.node 630463 (.leaf 3 0x106cd94ffc81dcab28675640) (.leaf 3 0x106933ff20ef64af8da305fc0))) (.node 651731 (.node 637761 (.leaf 2 0x108575640) (.leaf 3 0x2d0f8d3548484734480)) (.node 672767 (.leaf 3 0x1d9b47837353b3870c0) (.leaf 3 0x16c0cd7aa5878980d6363700)))))) (.node 815593 (.node 778441 (.node 758941 (.node 721821 (.node 704383 (.leaf 2 0x808492a77c0) (.leaf 3 0xe240b68c7d20e5b26fc0)) (.node 755903 (.leaf 2 0x4cd5c04b24022186ce5bc0) (.leaf 3 0x65f161217a393fc08b3b257c0))) (.node 761853 (.node 761701 (.leaf 2 0x9b03de0d6a0e80) (.leaf 3 0x2c030d9ae145fc0)) (.node 767777 (.leaf 3 0x31a4e60e3172dd86cda204cde73c0) (.leaf 3 0x6cea5e0e341b00)))) (.node 787447 (.node 786271 (.node 780287 (.leaf 2 0xb9b31f5c17d01614a6727e57c0) (.leaf 3 0xb784382e9198f87c65590deae87c0)) (.node 786381 (.leaf 3 0xaeaf0098bcb6ae8bfc301a156ce7fc0) (.leaf 3 0x236fb104ff2184fc0))) (.node 792563 (.node 792383 (.leaf 2 0x4b56a68c6b00) (.leaf 3 0x187766fe81cd5c007755c0)) (.node 803497 (.leaf 3 0x3a4653d41c6c96f20836540d91f80) (.leaf 3 0x90635727e40e6cfe347bc0))))) (.node 903989 (.node 862203 (.node 843673 (.node 817099 (.leaf 2 0x12f055aa63c0) (.leaf 3 0x1023abb41057e7f0dc82665fc0)) (.node 848513 (.leaf 3 0x14f9c1506e8caf8da31a257c0) (.leaf 3 0x6696a572feac164d6273480))) (.node 875781 (.node 868899 (.leaf 2 0xf6646b8d05e8d80) (.leaf 3 0xec9df50cc416247aae4fc0)) (.node 893593 (.leaf 3 0x16a94f25860294c8e5bef1c714640) (.leaf 3 0x2d99ae63487cda3fa0c6300)))) (.node 949147 (.node 919533 (.node 904023 (.leaf 2 0x2a91d81b00) (.leaf 3 0x3031ab94fe341c303b5500)) (.node 942203 (.leaf 3 0x291f4795b38f3186c50f1430f37e57c0) (.leaf 3 0x28cd3de1a87e140aeae40))) (.node 962431 (.node 954913 (.leaf 2 0x22d4acd7d0b93a77c0) (.leaf 3 0x1535fc28ee6baad1e97f3e0d15a564fc0)) (.node 1015743 (.leaf 3 0x3a110d129f3c010927bc0) (.leaf 3 0x30f8bdb389b0c85895323f40))))))) (.node 1535453 (.node 1226019 (.node 1149457 (.node 1052287 (.node 1040257 (.node 1022239 (.leaf 2 0x3c2204fc0) (.leaf 3 0x10cf665bce110bd197f498b85500)) (.node 1048507 (.leaf 2 0x58b09d57fff1a13a83c0) (.leaf 3 0x2d515f1c4320cb66a7c21c2c265fc0))) (.node 1098289 (.node 1056639 (.leaf 2 0x302a8d1b263c0) (.leaf 3 0x14c8d0102b4692f11e2a98a222c4e8fe63c0)) (.node 1133851 (.leaf 3 0xd57d6435a24fe80a3c6bc0) (.leaf 3 0x374657ec10ea98830e0302c9e80)))) (.node 1186561 (.node 1167519 (.node 1157341 (.leaf 2 0x19a3e204240) (.leaf 3 0xc3fc3956c285bc0)) (.node 1179421 (.leaf 3 0x52a8bcc68de11ca2e40) (.leaf 3 0xbfd2226cd810164f40))) (.node 1202237 (.node 1195959 (.leaf 2 0x3dab35e4243824282cd9e9bc0) (.leaf 3 0x4082a901fbaf0b0366edc2183668e00)) (.node 1205333 (.leaf 3 0x11815226f39ed0ec69386d0674680) (.leaf 3 0x92821c0a1b4755e01c4bbae6e7bc0))))) (.node 1354153 (.node 1275423 (.node 1255649 (.node 1226109 (.leaf 2 0x1ea0a7672dfe19a257c0) (.leaf 3 0xeaa95b0e01c173733e0857c0)) (.node 1263607 (.leaf 3 0x109a0c621b1afba77c0) (.leaf 3 0x10b9059be0ae4742c18ece8bc011836580))) (.node 1334951 (.node 1275509 (.leaf 2 0xd01e24449902747e5bc0) (.leaf 3 0x1ab0901106085478c0)) (.node 1345317 (.leaf 3 0xc82e428d6832c0) (.leaf 3 0x8cb18bdf03040dd99f34474680)))) (.node 1515203 (.node 1436129 (.node 1397761 (.leaf 2 0x49a80c0a16e8d1e53c0) (.leaf 3 0x19a4ff8575613c502818d41e4fc0)) (.node 1511681 (.leaf 3 0x4e8dffc2d228ac469c0) (.leaf 3 0x7aa57c7418980775780))) (.node 1519711 (.node 1518001 (.leaf 2 0x2494f4ec60c0) (.leaf 3 0x176754a2cd56834e4e40)) (.node 1523703 (.leaf 3 0x249aba218d12328fed146280) (.leaf 3 0xaf4cdcafd03cac6edae47298234691947e83c0)))))) (.node 1780003 (.node 1621951 (.node 1572663 (.node 1564481 (.node 1535563 (.leaf 2 0x656827810cf6680) (.leaf 3 0x156cf785726507940)) (.node 1568767 (.leaf 2 0x14f27c6380) (.leaf 3 0x93267ee1026312190635663c0))) (.node 1584767 (.node 1572861 (.leaf 2 0xb55981c1421eee7bc0) (.leaf 3 0xeaf31059b610cb0a268c0d27e87c0)) (.node 1585149 (.leaf 3 0x245097283a80) (.leaf 3 0x16a99f8841d0693b1bd1dd20c6ae57c0)))) (.node 1700607 (.node 1687243 (.node 1674241 (.leaf 2 0xda2399018f8325bc0) (.leaf 3 0x170a4f5f01c35fc280e124ea7c0)) (.node 1696307 (.leaf 3 0x272657e700d9362d4733f388db26fc0) (.leaf 3 0x16c99f10418060d755c0))) (.node 1724403 (.node 1700733 (.leaf 2 0xf57161c9630d14a4a4fe4fc0) (.leaf 3 0x1335757910c27edfd1f8a0668e57c0)) (.node 1751433 (.leaf 3 0x24918f7b8eb559624774540) (.leaf 3 0xa8605e8d70332c7d1dc0))))) (.node 1909753 (.node 1864711 (.node 1793829 (.node 1784513 (.leaf 2 0xf649f81daa57c0) (.leaf 3 0xcd1f4d51a0668e914183ba53c0)) (.node 1807991 (.leaf 3 0x1154e39a27bcd10124e00) (.leaf 3 0x5a8e88060a0b9be061f36c0))) (.node 1898087 (.node 1883537 (.leaf 2 0x4b3664461fb6780) (.leaf 3 0x57f082f37a05754c0)) (.node 1898447 (.leaf 3 0x15e8444cd9c83880) (.leaf 3 0x833465bd7c873184c1d479cf40d0aeae00)))) (.node 2080387 (.node 2029567 (.node 1932383 (.leaf 2 0xd52bfb0439a24fc0) (.leaf 3 0x276119a18546c4500)) (.node 2038781 (.leaf 3 0x10a1e6ec0086896f800b35780) (.leaf 3 0x1ec94f4e036956a086340))) (.node 2097021 (.node 2096893 (.leaf 2 0x20c9bafc01c162566fc0) (.leaf 3 0xcf806e976657d81c87c0)) (.node 2105087 (.leaf 3 0x1060535731faf06a180c13379df05068568e5bc0) (.leaf 3 0x42c996f57c37a36808c65640)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab2 : GoodC 2113471 := ⟨(.node 3587657 (.node 2886987 (.node 2432939 (.node 2335373 (.node 2285103 (.node 2267701 (.node 2165369 (.leaf 2 0x7aaf29190098608d1e77c0) (.leaf 3 0x15f497445393aba3c3f4640)) (.node 2267743 (.leaf 2 0x902200) (.leaf 3 0x3c931c34e4634580))) (.node 2299177 (.node 2285289 (.leaf 2 0x23438c0) (.leaf 3 0x14f54cd6d5f35ec2b2b3e0815a8d80)) (.node 2335243 (.leaf 3 0x19ae808cd5182880182c4ae67c0) (.leaf 3 0x202babc20a0605cdc9fa039c0)))) (.node 2397623 (.node 2358911 (.node 2340861 (.leaf 2 0x42c445cde4fcfd8d09eae00) (.leaf 3 0x8334663f054951a8c407e2e6f80)) (.node 2373247 (.leaf 3 0x2c415966f98f2624945ab28927e57d81c5bc0) (.leaf 3 0x11320bcfc208d9137d1dc8f927fc0))) (.node 2410313 (.node 2401151 (.leaf 2 0x21448e90e0cc5540) (.leaf 3 0x6c38c35090a0f2bf70f76780)) (.node 2410679 (.leaf 3 0x12871321ac6fccff83a7eadac3280) (.leaf 3 0x2682bf47a441f224fc0))))) (.node 2606883 (.node 2530783 (.node 2452223 (.node 2439421 (.leaf 2 0x443380) (.leaf 3 0x446bc0923fd0e0568d00)) (.node 2511407 (.leaf 3 0xb54af9b544065381f9a67c0) (.leaf 3 0x2c358d0db9923757364fc0))) (.node 2551103 (.node 2531019 (.leaf 2 0xa57b85b5680) (.leaf 3 0x75610812d5c1c087d4c8ec0)) (.node 2606697 (.leaf 3 0x6bdc303f131e76640) (.leaf 3 0xa85f5538354540)))) (.node 2708269 (.node 2670011 (.node 2669903 (.leaf 2 0x745583200) (.leaf 3 0x3202c9d981d242a80)) (.node 2690783 (.leaf 3 0x2433241794fb84669a08c78c0) (.leaf 3 0x18d594fc266c0712fba67c0))) (.node 2727223 (.node 2708401 (.leaf 2 0x68ca86054c0) (.leaf 3 0x366c7403cd535fd88096a11e80)) (.node 2795521 (.leaf 3 0x10768cffa866dd2fea78cb5680) (.leaf 3 0x7aababe38e1cc4882840593e00)))))) (.node 3145719 (.node 3070671 (.node 3039457 (.node 3035737 (.node 2887193 (.leaf 2 0xd929ed0f8a86e8e67c0) (.leaf 3 0x96a37187090b9bcf0b06c8f80)) (.node 3036001 (.leaf 2 0x1b02900) (.leaf 3 0x41f4611030468e00))) (.node 3047207 (.node 3046851 (.leaf 2 0x1d678c35700) (.leaf 3 0x354a7e06754c10995600)) (.node 3047411 (.leaf 3 0x8108c2a00) (.leaf 3 0x4e8d5ab43c67e08bba87c0)))) (.node 3121087 (.node 3071231 (.node 3070943 (.leaf 2 0xd5088e4d00) (.leaf 3 0x1905ba6205c2880)) (.node 3120517 (.leaf 3 0xc069395f84861283134bc8100) (.leaf 3 0x3080668f31e00813ff879263c0))) (.node 3145327 (.node 3135487 (.leaf 2 0xbe043467c0) (.leaf 3 0x2dc4341415d5c9fd0459aa53c0)) (.node 3145511 (.leaf 3 0x745c41e2359d64f3bf841b27bc0) (.leaf 3 0x544e343328a4e4fd08765c0))))) (.node 3387361 (.node 3189181 (.node 3149791 (.node 3145937 (.leaf 2 0x103bab49e08219a4e6bc0) (.leaf 3 0x88bf205aa045340)) (.node 3170261 (.leaf 3 0x10bd1b0112d133670f5b25fc0) (.leaf 3 0x4cf1f0a50e30781b3653c0))) (.node 3295133 (.node 3294867 (.leaf 2 0x24f13c62216a5663c0) (.leaf 3 0x1d0668ab2763440281a4e5bc0)) (.node 3374771 (.leaf 3 0x1a2f3581e061b349f4191075500) (.leaf 3 0x1ad04b030c7200)))) (.node 3466843 (.node 3401311 (.node 3388081 (.leaf 2 0x4278a854c0) (.leaf 3 0x475657f6095b3517439561426d9e7bc0)) (.node 3401471 (.leaf 3 0x73a53f830b7e8605740) (.leaf 3 0x3ec481b77219a5bc0))) (.node 3559683 (.node 3475903 (.leaf 2 0x70a90e0568d80) (.leaf 3 0x125038904e2079c0)) (.node 3576343 (.leaf 3 0x3325bec306e9e6e7fff105ba6fc0) (.leaf 3 0x1b6706dc70affd45980))))))) (.node 4821431 (.node 4209917 (.node 3796271 (.node 3678057 (.node 3615999 (.node 3587711 (.leaf 2 0x418d5a9f90d0aeae80) (.leaf 3 0x1c1c48ac703c87c0)) (.node 3616127 (.leaf 2 0xb01e164e40) (.leaf 3 0x19a57861fd1105808340))) (.node 3678333 (.node 3678243 (.leaf 2 0x38a1f3540) (.leaf 3 0x25556e8188c18368cc0)) (.node 3767201 (.leaf 3 0x1091810354dae3209016d5e80) (.leaf 3 0xf555f5e3c4400682e6d40)))) (.node 4088729 (.node 3879731 (.node 3796971 (.leaf 2 0x24a138a756c0) (.leaf 3 0xf41a210668f97be3e143658da3e5bc0)) (.node 4062857 (.leaf 3 0x481027993909240) (.leaf 3 0x9aff044ae79bc4039c0))) (.node 4094933 (.node 4094231 (.leaf 2 0xeac06ac0) (.leaf 3 0xcd880c0a0a86e8f2fe704a80)) (.node 4194271 (.leaf 3 0x53cfc566bc01722aa06cdf40) (.leaf 3 0x6893fae41c0160b8324693c0))))) (.node 4670553 (.node 4541753 (.node 4528969 (.node 4216063 (.leaf 2 0x666acdf60d2324fc0) (.leaf 3 0x20cd1f0593c9946566fcff47345c0)) (.node 4535043 (.leaf 3 0x1ba6b673dfc04dad4357c57e34202ad9f80) (.leaf 3 0x13a364c0346404880))) (.node 4597759 (.node 4570299 (.leaf 2 0x3562eae3c3440) (.leaf 3 0x29ecc482bab2bf884844f95ec0)) (.node 4634551 (.leaf 3 0x19c999038b788e042164cc0) (.leaf 3 0x205c82035ea18201814d5e5bc0)))) (.node 4718583 (.node 4681727 (.node 4680839 (.leaf 2 0x1a2ad0e0648e40) (.leaf 3 0xd9b940404851b397f3c14f6640)) (.node 4717821 (.leaf 3 0x37fe8f13118e6856e8e6fc0) (.leaf 3 0xc64af8101696145905f96f5040281a4e4fc0))) (.node 4796201 (.node 4782693 (.leaf 2 0x5aa63ed063fcc268e6bc0) (.leaf 3 0x8f1238d4206e53ee850c0)) (.node 4820349 (.leaf 3 0x149e34242c9e22c0d655c0) (.leaf 3 0x10b0a6ae73d609cd27e7e290c36663c0)))))) (.node 5458549 (.node 5062591 (.node 5022723 (.node 4891573 (.node 4865853 (.leaf 2 0xe54af903baa63c0) (.leaf 3 0x18468f14ff04745c0)) (.node 4942463 (.leaf 2 0xad1cc918eb5500) (.leaf 3 0xf83b40dba83ac0))) (.node 5049089 (.node 5022977 (.leaf 2 0x1183cdc9fb43a280f6ae77c0) (.leaf 3 0x3344078c7c0a86080bd1e53c0)) (.node 5055487 (.leaf 3 0x6cd920a394b1a0a0bd1e80) (.leaf 3 0x12d1bb35148a0b124f27f0c46980)))) (.node 5340009 (.node 5102079 (.node 5100971 (.leaf 2 0x2d542de3457c0) (.leaf 3 0x927330492c62e66c4a80)) (.node 5172763 (.leaf 3 0x2c98f91c417c0f524d1dc0) (.leaf 3 0x14f45e225518604380))) (.node 5381561 (.node 5340021 (.leaf 2 0x8088b6ae40) (.leaf 3 0x9227ec10214223540)) (.node 5382071 (.leaf 3 0x13f04b67210941f3667c0) (.leaf 3 0x5b3c2d8c898831c0))))) (.node 6141347 (.node 5774583 (.node 5729259 (.node 5593843 (.leaf 2 0x14cb81631235640) (.leaf 3 0x21421ab93f6bbc448bd27120b6740)) (.node 5773351 (.leaf 3 0xeaa9db87b44f6a07140) (.leaf 3 0x8120b1903880))) (.node 6086623 (.node 6047201 (.leaf 2 0xcde0242e6f40) (.leaf 3 0xcb8d217649ff0b76740)) (.node 6094073 (.leaf 3 0x4428c9d70d008458c0) (.leaf 3 0x2dcf1009d1b3412e6740)))) (.node 6267367 (.node 6142463 (.node 6141791 (.leaf 2 0x1a2f404880) (.leaf 3 0x124220d279404980)) (.node 6227713 (.leaf 3 0xd5b9825a24fd2ac110366dc0) (.leaf 3 0x214249e80102ff4083853c0))) (.node 6291039 (.node 6290679 (.leaf 2 0x745e670d35700) (.leaf 3 0x20c48cf82a3040349e67c0)) (.node 6291069 (.leaf 3 0x3b36c2a0121a4f00) (.leaf 3 0x36c8cae7fc6096303a00)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab3 : GoodC 6291617 := ⟨(.node 9592783 (.node 7759299 (.node 7120031 (.node 6741193 (.node 6529681 (.node 6378103 (.node 6339447 (.leaf 2 0x16753c8040) (.leaf 3 0x3898b2106e8fb8c511a4ec0)) (.node 6428671 (.leaf 2 0x6ae455e405fc0) (.leaf 3 0x1cd28d431abc7412445fc0))) (.node 6589019 (.node 6539161 (.leaf 2 0xa6aded80d355c0) (.leaf 3 0x568fb8518f20785b5657c0)) (.node 6590041 (.leaf 3 0x730ec321416c8ec0) (.leaf 3 0x354d7d0c5226384080)))) (.node 6915697 (.node 6765883 (.node 6749409 (.leaf 2 0x3449ffff1ab6780) (.leaf 3 0x3a83fab6084ac0)) (.node 6802841 (.leaf 3 0xe8f2498e4894b347b80) (.leaf 3 0x2c3347e10c371c04457c0))) (.node 7005883 (.node 7005111 (.leaf 2 0xaf8d4640544ec0) (.leaf 3 0x90581a0a28235480)) (.node 7006247 (.leaf 3 0x6f0402dab9587b5500) (.leaf 3 0x1b60d93f04a6a575731f76ac8eae6e00))))) (.node 7356669 (.node 7231943 (.node 7175627 (.node 7157431 (.leaf 2 0x12257f01ebba63c0) (.leaf 3 0x133622e41ed1c20785600)) (.node 7230939 (.leaf 3 0x62bc828cd87000) (.leaf 3 0x5e22738568ef418368d80))) (.node 7232241 (.node 7231967 (.leaf 2 0xe82980) (.leaf 3 0xa54dc2063b2dc2b40)) (.node 7355897 (.leaf 3 0x494040e45d570525c0) (.leaf 3 0xcf097571b8965580)))) (.node 7593057 (.node 7534243 (.node 7533129 (.leaf 2 0x4c7822253a49e00) (.leaf 3 0x1d57108b1028568f40)) (.node 7534759 (.leaf 3 0xdc080f83b4700) (.leaf 3 0x147124c1ec8300))) (.node 7639201 (.node 7593727 (.leaf 2 0xb5613050c0) (.leaf 3 0x9fcc39d993440c0)) (.node 7699423 (.leaf 3 0x25ab35e47e3a6c94f875080282f9c9e63c0) (.leaf 3 0x68a5b68e0b2d241a24fc0)))))) (.node 9070781 (.node 8187937 (.node 8125937 (.node 8124923 (.node 8117281 (.leaf 2 0xb3ab4733e50df26504dc0) (.leaf 3 0x4f570ff162befac6940)) (.node 8125079 (.leaf 2 0x2d53420c0) (.leaf 3 0x3bfb881783ac0))) (.node 8147011 (.node 8126401 (.leaf 2 0x54db81f4680) (.leaf 3 0xd58b61c10234854c221820493ff43fc2b0f265fc0)) (.node 8168581 (.leaf 3 0x2c99ba030202b407bfff1a124cc0) (.leaf 3 0x9c2b44a092400)))) (.node 8418271 (.node 8386563 (.node 8189263 (.leaf 2 0x455152580) (.leaf 3 0x85088a1c2c9f98ff877564605180)) (.node 8388053 (.leaf 3 0x7d9e5d8b05cdc0133440) (.leaf 3 0x64551519aa6accf9863b04e8e7bc0))) (.node 8661767 (.node 8454143 (.leaf 2 0x3ec94f0fdc8300) (.leaf 3 0x2621516a564fe4fc49040806cde6bc0)) (.node 9070351 (.leaf 3 0x14fa05b2486056951a03f2ffcc348880) (.leaf 3 0x654d21d0c11a398f8c42610a6727e80))))) (.node 9362313 (.node 9266839 (.node 9142241 (.node 9140783 (.leaf 2 0x60b3580) (.leaf 3 0x56e14765d9c5240)) (.node 9196807 (.leaf 3 0x4cad00040b82a40) (.leaf 3 0x10cd1cd561a16a579ca69035480))) (.node 9341291 (.node 9339401 (.leaf 2 0xe38090b5640) (.leaf 3 0x145a2ceea2b34c0)) (.node 9361551 (.leaf 3 0x25c1c0304a40) (.leaf 3 0xceaf417aacf44840)))) (.node 9437171 (.node 9435641 (.node 9363329 (.leaf 2 0x19315a394fda15115695f40) (.leaf 3 0x1d53188c47ecee43b00)) (.node 9436023 (.leaf 3 0xc63b32be072b1b27ea04b00) (.leaf 3 0x1ed4a9b9af83f30be1b8ba8f6c8e53c0))) (.node 9567543 (.node 9565383 (.leaf 2 0x6db33df683103b25fc0) (.leaf 3 0x1195a527d0f05c2e6d5f85180)) (.node 9568183 (.leaf 3 0x2ece103a70362e284cde4fc0) (.leaf 3 0x1424535ddc3c67c0))))))) (.node 12145423 (.node 10203377 (.node 10044049 (.node 9732263 (.node 9641963 (.node 9605047 (.leaf 2 0x346dfc471c0) (.leaf 3 0x2b91a38ec78a1647240)) (.node 9642991 (.leaf 2 0x76cd96f4a14d675667c0) (.leaf 3 0x614246b64c8a00))) (.node 9808121 (.node 9782161 (.leaf 2 0x332608140) (.leaf 3 0x33acc7b4469053408d00)) (.node 9808891 (.leaf 3 0x3a3a8229d52bfc2b40) (.leaf 3 0x1031a8900ab711086ae00)))) (.node 10108927 (.node 10046207 (.node 10045627 (.leaf 2 0xe64bfae45980) (.leaf 3 0x67fc302e6e318935700)) (.node 10098841 (.leaf 3 0xb608ef29c75a83d9010f29d00c0b9be5bc0) (.leaf 3 0x1225c00c74c3980))) (.node 10124591 (.node 10123457 (.leaf 2 0x2dabdf80b35500) (.leaf 3 0x82818146ce6fe7c574640)) (.node 10202459 (.leaf 3 0x118241736a5c508900) (.leaf 3 0x235a18566a4c38c0))))) (.node 10833247 (.node 10679049 (.node 10345847 (.node 10204031 (.leaf 2 0x51614c6600) (.leaf 3 0x152eef2446fc48c0)) (.node 10359649 (.leaf 3 0x10d41d383496844080) (.leaf 3 0xc805001e71135480))) (.node 10762317 (.node 10679973 (.leaf 2 0x4997d140b10d5f80) (.leaf 3 0x2412c473524324a8cc0)) (.node 10763903 (.leaf 3 0x93144eaf27f04234d996f92151e6d80) (.leaf 3 0x13f0d9444d52fe684a00)))) (.node 11511589 (.node 11184127 (.node 10834591 (.leaf 2 0x5ba8ff511d24d80) (.leaf 3 0xdb267d0a2da9058882c1a4e53c0)) (.node 11458829 (.leaf 3 0x9569b90c9019a345ea4ec8c0f266bc0) (.leaf 3 0xc897d38e2586f5540))) (.node 12123151 (.node 11548891 (.leaf 2 0x34bc8f8568dc0) (.leaf 3 0x217d5e8522252d54084200)) (.node 12143041 (.leaf 3 0x9281251ff6799918b6640) (.leaf 3 0x20d9dc0b25f8c51c0)))))) (.node 12681173 (.node 12453289 (.node 12189603 (.node 12188859 (.node 12187463 (.leaf 2 0x4cdba41a4053c0) (.leaf 3 0xff111244542c14266e5bc0)) (.node 12188921 (.leaf 2 0x12430468cc0) (.leaf 3 0x27e28285c28c0))) (.node 12283629 (.node 12189647 (.leaf 2 0x19a6fd05454951f80) (.leaf 3 0x2513a3ab43b455ac7114374657c0)) (.node 12358243 (.leaf 3 0x12f46d044b6205140) (.leaf 3 0x90663827ee88880)))) (.node 12582083 (.node 12535807 (.node 12482321 (.leaf 2 0x11a229564e40) (.leaf 3 0xd090101bf15c6300)) (.node 12581763 (.leaf 3 0x7ba6bcff420110cd1f0818d1b257c0) (.leaf 3 0xf56b511764afa03f4640))) (.node 12602753 (.node 12583771 (.leaf 2 0x4643076af37eda28266f00) (.leaf 3 0x11268e2a14306fc0)) (.node 12678893 (.leaf 3 0x11337170f0b26c51f88800) (.leaf 3 0x148320211876700))))) (.node 13604853 (.node 13498957 (.node 13126423 (.node 12855967 (.leaf 2 0xa9cf274c473740) (.leaf 3 0x6d931ea183ad5697012413a73c0)) (.node 13393927 (.leaf 3 0x4968a333b3b5100568d80) (.leaf 3 0x4aa2e222fff049aa7bc0))) (.node 13535023 (.node 13499489 (.leaf 2 0x3183900) (.leaf 3 0x2993bed428a670b27bc83f4540)) (.node 13603313 (.leaf 3 0x3d64f7a10709fd205ac0) (.leaf 3 0x219d594f5e0b45757320e76600)))) (.node 13903653 (.node 13795031 (.node 13605863 (.leaf 2 0x133b144e993657c0) (.leaf 3 0x501ad9e4161415d5f40)) (.node 13867591 (.leaf 3 0xdd0040560875540) (.leaf 3 0x500e47c9011c0fb5540))) (.node 14239479 (.node 14010963 (.leaf 2 0x27c39c0) (.leaf 3 0x124c389355d705040)) (.node 14240183 (.leaf 3 0x6cc1612e0c244fc0) (.leaf 3 0x216d5cb6458fce7203ba57c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab4 : GoodC 14349463 := ⟨(.node 21359223 (.node 18141693 (.node 16251887 (.node 15068931 (.node 14597559 (.node 14461047 (.node 14350631 (.leaf 2 0x70905980) (.leaf 3 0xef8d85e68c83a00)) (.node 14463993 (.leaf 2 0x496de8b05080a102462fe4fc0) (.leaf 3 0x39d29f60848a9612e6780))) (.node 14712527 (.node 14598293 (.leaf 2 0x1143940) (.leaf 3 0x16f41110a133540)) (.node 15068169 (.leaf 3 0x40212445260beae63c0) (.leaf 3 0x6f045aa61c4940)))) (.node 15516077 (.node 15277783 (.node 15069311 (.leaf 2 0x1103866ac80) (.leaf 3 0x75550d1810266ef89488980)) (.node 15398809 (.leaf 3 0x5ab8f44ed9ee04300) (.leaf 3 0x8aba1f8426c12a49e4ff8505850593f80))) (.node 16247999 (.node 15518597 (.leaf 2 0x25d1a0a430266d80) (.leaf 3 0xab191113f278f4a04e8e80)) (.node 16249951 (.leaf 3 0xc7f03daa6bd8050c0) (.leaf 3 0x5ab1c028374bfe10a95cc6ce63c0))))) (.node 16776167 (.node 16375873 (.node 16294591 (.node 16252861 (.leaf 2 0x3a6bf245340) (.leaf 3 0xb414884931e4186fc0)) (.node 16315423 (.leaf 3 0x16020616b64734500) (.leaf 3 0xd124070f68e688ab5740))) (.node 16379731 (.node 16378111 (.leaf 2 0x6ad81c5b4640) (.leaf 3 0x9eaf00d3f085b27fc0)) (.node 16646017 (.leaf 3 0x48374727f02a871036780) (.leaf 3 0x1346a1dd5bf018440d268bc0)))) (.node 17436973 (.node 16906223 (.node 16777183 (.leaf 2 0x13f8160d0aeae63c0) (.leaf 3 0x1d1ce77c842cd82396f0020448fc0)) (.node 17187507 (.leaf 3 0x954efc4129ba7be082c4fc0) (.leaf 3 0x1231650696252440))) (.node 17574229 (.node 17571079 (.leaf 2 0x380e0c90c0) (.leaf 3 0x8568f0145492be9d172640)) (.node 18140701 (.leaf 3 0x304cdf280a96f8242840593e40) (.leaf 3 0xd56c1735b0c5140)))))) (.node 19234643 (.node 18726977 (.node 18586019 (.node 18282219 (.node 18280447 (.leaf 2 0x5f446468cc0) (.leaf 3 0x17a3b0714029152580)) (.node 18284527 (.leaf 2 0x70a86080) (.leaf 3 0x2dabe11c62463ae7492c0))) (.node 18681357 (.node 18678833 (.leaf 2 0x20d707840) (.leaf 3 0x10a106cfd5c2b345ee2c35c0)) (.node 18723099 (.leaf 3 0x59850b064172540) (.leaf 3 0x19a377c065aa7004f44c0)))) (.node 19134103 (.node 18874111 (.node 18871967 (.leaf 2 0xc31864a3540) (.leaf 3 0x5d9c836b0994f18785e8dc0)) (.node 18874343 (.leaf 3 0xaa0a0b9bf81445b3e9041aa63c0) (.leaf 3 0x244d7dbc122168d99f8145fc0))) (.node 19135043 (.node 19134307 (.leaf 2 0x3a04939c43daa7fc0) (.leaf 3 0xa1026a670b27e829257c0)) (.node 19204183 (.leaf 3 0xb0ee90cd6c84180) (.leaf 3 0x4d9d44034590160b6af00))))) (.node 20092313 (.node 19464527 (.node 19283947 (.node 19281271 (.leaf 2 0x187c2c266d40) (.leaf 3 0xa10eeaa48c5980)) (.node 19285887 (.leaf 3 0x71a05b40c073565bc0) (.leaf 3 0x14a9f2483090b9bca7fc3940))) (.node 19766627 (.node 19617483 (.leaf 2 0xd528d30844480) (.leaf 3 0x80ad1eda1fa660b0b27fac105648e40)) (.node 19769809 (.leaf 3 0x99b49f1590a341b46040) (.leaf 3 0x15f420c79cf4498468c80)))) (.node 20249387 (.node 20221933 (.node 20183173 (.leaf 2 0xb55593d486c42140ceae57c0) (.leaf 3 0x12b9cf31ed019b28582b464fc0)) (.node 20248227 (.leaf 3 0x1287aaf720ff64c7cc087a80) (.leaf 3 0xacf8294204900))) (.node 20408523 (.node 20269493 (.leaf 2 0x33a85200) (.leaf 3 0x2ccecd8584239c9000)) (.node 20854271 (.leaf 3 0x124f81e14142347e0a74c9900) (.leaf 3 0x4e82b345f452c0))))))) (.node 25100287 (.node 24282913 (.node 22376451 (.node 21666493 (.node 21525071 (.node 21359621 (.leaf 2 0xfa348365a54dec0) (.leaf 3 0x35221d427478f84300)) (.node 21526247 (.leaf 2 0x61285980) (.leaf 3 0xa0d802451a062c0))) (.node 21839743 (.node 21669181 (.leaf 2 0x271945180) (.leaf 3 0x16cd22c01214f20c36780)) (.node 22368253 (.leaf 3 0x35ab35e03fa1418fe07db26bc0) (.leaf 3 0xaa46dfe2b34de30ddb26bc0)))) (.node 23098269 (.node 23010257 (.node 22544341 (.leaf 2 0x63d097890c0) (.leaf 3 0x3a00a454daf8e4c83c0)) (.node 23095893 (.leaf 3 0x568ce18621249468d754c0) (.leaf 3 0x3880be8133764515275657c0))) (.node 24184991 (.node 23098351 (.leaf 2 0x17c3180) (.leaf 3 0x113366bd4e48904086ad00)) (.node 24188897 (.leaf 3 0x641571290c2a013766c0) (.leaf 3 0x1186c81efc020fba6fc0))))) (.node 24567167 (.node 24376571 (.node 24315521 (.node 24286051 (.leaf 2 0x57e86240) (.leaf 3 0x1aa6d0e4e90bb55c0)) (.node 24374927 (.leaf 3 0x5c0992b9801075580) (.leaf 3 0x6eae83e2decc9b120685e8e5bc0))) (.node 24379293 (.node 24377823 (.leaf 2 0x2c9a1b059c0) (.leaf 3 0x18c95f60d6af2c85980)) (.node 24563873 (.leaf 3 0x1d92dfc2baa57c41c0cb665bc0) (.leaf 3 0x3226ca622ccbc4840)))) (.node 24716443 (.node 24569469 (.node 24569023 (.leaf 2 0x8dc5180) (.leaf 3 0x1dd09756743140)) (.node 24712549 (.leaf 3 0x5b3406ca2e8f6f44880) (.leaf 3 0xec2d68b0c35580))) (.node 24966041 (.node 24906577 (.leaf 2 0x4d2c08934440) (.leaf 3 0x5aa53ea82cd5cc98b35540)) (.node 25072651 (.leaf 3 0x77782ca91b588fbe1c57c0) (.leaf 3 0x6aeff0320ced021a124d00)))))) (.node 27205081 (.node 26249653 (.node 25357567 (.node 25164273 (.node 25163431 (.leaf 2 0x31fc0010925fc0) (.leaf 3 0x68a7c208d26db848c0)) (.node 25164481 (.leaf 2 0x3d57c22c0) (.leaf 3 0x1530c302407f67610b54c0))) (.node 25362429 (.node 25358303 (.leaf 2 0x14cbc1900) (.leaf 3 0x18260c3547105280)) (.node 25951711 (.leaf 3 0x1a28a9df26766c1546c0) (.leaf 3 0x1af8246262b509180)))) (.node 26998549 (.node 26788351 (.node 26358627 (.leaf 2 0x1a95a4fb51c08800) (.leaf 3 0x24c70a6a93f19c6140)) (.node 26997433 (.leaf 3 0xa8e5d24c3a6fd822d3b566bc0) (.leaf 3 0xc0830568f6cc286fc0))) (.node 27104653 (.node 26999177 (.leaf 2 0x2c2852c0) (.leaf 3 0x68c3db5239bb06766c0)) (.node 27146299 (.leaf 3 0x20e60801a4d60c2fa3465fc0) (.leaf 3 0x48e0a127887900))))) (.node 28594903 (.node 28020441 (.node 27662881 (.node 27209711 (.leaf 2 0x5cc38c0) (.leaf 3 0x115571939377205a80)) (.node 27703573 (.leaf 3 0x14b24201e16164d40) (.leaf 3 0x755ddf182bf16588880))) (.node 28024043 (.node 28023659 (.leaf 2 0xeaa1b63334c0) (.leaf 3 0x11d5b80a48c40c0)) (.node 28478973 (.leaf 3 0x72ed5e4f164db6450c0) (.leaf 3 0x53b3d2502454211611ecf00)))) (.node 28928147 (.node 28703743 (.node 28601983 (.leaf 2 0x9f686080) (.leaf 3 0x218230af9608b4580)) (.node 28925889 (.leaf 3 0x68d47212cd0c6afb262a2ca6673c0) (.leaf 3 0x680e1828493f3bc2c164d40))) (.node 29419993 (.node 28928981 (.leaf 2 0x54a56d3a28a46cc0) (.leaf 3 0x1eab82b24991430c0)) (.node 29426379 (.leaf 3 0x1d57c0143bd86000) (.leaf 3 0x34455c1c90c989a82c80)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab5 : GoodC 29827873 := ⟨(.node 40181657 (.node 35142157 (.node 32505763 (.node 30557089 (.node 30138243 (.node 30132147 (.node 29833129 (.leaf 2 0xc1cc6900) (.leaf 3 0xa8d1ca865b3c238c1b24fc0)) (.node 30136329 (.leaf 2 0x24e631266c40) (.leaf 3 0x7ff14214152440))) (.node 30370371 (.node 30138621 (.leaf 2 0x3052528fa7440c0) (.leaf 3 0x2e6d35243e14ecf803280)) (.node 30375791 (.leaf 3 0x1d9e6b464927e6e8c354c0) (.leaf 3 0xc5ed72486099b95f50d9a53c0)))) (.node 32493697 (.node 30910609 (.node 30797617 (.leaf 2 0x24f68cf9208861513f80) (.leaf 3 0x74410bc11357b83340)) (.node 32247967 (.leaf 3 0x611c34babe08980) (.leaf 3 0x16ff87834d99cfdc46300))) (.node 32501857 (.node 32499741 (.leaf 2 0x6ab3aa1a366c0) (.leaf 3 0xbd199ffc41abb804a62c00)) (.node 32503773 (.leaf 3 0x3355c3495d10b925fc0) (.leaf 3 0x21fda8b3e06896aec0))))) (.node 33552381 (.node 32754433 (.node 32612563 (.node 32556331 (.leaf 2 0xd7f0a5ba63c0) (.leaf 3 0x6c38d3b330201e124e80)) (.node 32620897 (.leaf 3 0x125be78d090200fc0) (.leaf 3 0x689b474f2204515f8c355c0))) (.node 33544129 (.node 32759679 (.leaf 2 0x5efc5940) (.leaf 3 0xdba67fb01837e040894fb253c0)) (.node 33548287 (.leaf 3 0x8aca00ab55835192540) (.leaf 3 0x27f428affd63073c0)))) (.node 33816511 (.node 33673207 (.node 33562699 (.leaf 2 0x1aa8befa2c5bc0) (.leaf 3 0x2959ffc8f8349d97da232500)) (.node 33809653 (.leaf 3 0x728f8405bde1072c0) (.leaf 3 0xbfec05c19d593f85140668f00))) (.node 34376487 (.node 33816571 (.leaf 2 0x38c99f6140d0a6ae5fc0) (.leaf 3 0x7841884f6507bc0)) (.node 34646673 (.leaf 3 0x181bc64ca098a223226c40) (.leaf 3 0xa338bb552e5289040)))))) (.node 37741567 (.node 36783391 (.node 36283391 (.node 36275137 (.node 35148457 (.leaf 2 0xd1c4e86300) (.leaf 3 0x4e9ca1217f9f41ca380)) (.node 36283011 (.leaf 2 0x10249ed79192400) (.leaf 3 0x5b07689e03840))) (.node 36564623 (.node 36562051 (.leaf 2 0x16ad877fc9880) (.leaf 3 0x114368ecd0e1f04140)) (.node 36568809 (.leaf 3 0x4844729413c72e3334c0) (.leaf 3 0x5aa46e40e6a96fe0db6700)))) (.node 37364423 (.node 37076773 (.node 37067647 (.leaf 2 0x162371266a0dc0) (.leaf 3 0x1a2235c698fe192580)) (.node 37362657 (.leaf 3 0x1f466c3308c451e07c92c0) (.leaf 3 0x1c90af55f03545c0))) (.node 37446963 (.node 37365161 (.leaf 2 0x3681476680) (.leaf 3 0xd563d0b05695215d5f31e8880366e40)) (.node 37453697 (.leaf 3 0x704ea0a373540) (.leaf 3 0x5ac2bcd027350624e4e36c0))))) (.node 38409073 (.node 38268613 (.node 37748439 (.node 37743983 (.leaf 2 0xd9b2486340) (.leaf 3 0x2ece025b2ec0eabeaec0)) (.node 38261417 (.leaf 3 0x5c120d9bda84180) (.leaf 3 0x386122ff4786940))) (.node 38270129 (.node 38268623 (.leaf 2 0xecd01a40) (.leaf 3 0x2be1d73c4a80)) (.node 38272951 (.leaf 3 0x51040943140) (.leaf 3 0x77f164414b766bc81d540c10d5e63c0)))) (.node 39085093 (.node 38570491 (.node 38471201 (.leaf 2 0x59c71cb6640) (.leaf 3 0x52a5bd033abaf3288840)) (.node 38571959 (.leaf 3 0x1a205344a7ba125ba63c0) (.leaf 3 0x36f22dece2c7109f4640))) (.node 39235367 (.node 39132607 (.leaf 2 0x5aa9484880) (.leaf 3 0x593384a045aec0c35480)) (.node 39235583 (.leaf 3 0x512215c2b00) (.leaf 3 0x8905d30e2d44ee12676640))))))) (.node 48750817 (.node 41711337 (.node 40807771 (.node 40346233 (.node 40184827 (.node 40182503 (.leaf 2 0x419a3df07f5780) (.leaf 3 0x6018b755a2c5340)) (.node 40287241 (.leaf 2 0x5a3720636780) (.leaf 3 0xc4226ad2767d8cb5640))) (.node 40493729 (.node 40356223 (.leaf 2 0x16246900) (.leaf 3 0x2fe210c8c949591db6740)) (.node 40498517 (.leaf 3 0xc3a18941c674640) (.leaf 3 0x182f4729e368c21c233680)))) (.node 41331883 (.node 40813511 (.node 40810243 (.leaf 2 0xd5134860c0) (.leaf 3 0x350cd1480c6200)) (.node 40817589 (.leaf 3 0x49f1491a5e0b75500) (.leaf 3 0x42c9ac11d6d5cf06f5540))) (.node 41384503 (.node 41380147 (.leaf 2 0x460ec8140) (.leaf 3 0xffc2ca85160a6af80)) (.node 41708543 (.leaf 3 0x26a1c64c99f85b5640) (.leaf 3 0x119c58d95088b45500))))) (.node 45835203 (.node 44728351 (.node 43049267 (.node 42719241 (.leaf 2 0x3b33d77f1415440) (.leaf 3 0xf5632895548a882cdd00)) (.node 43334413 (.leaf 3 0x4434582c40fa3f62c8d75580) (.leaf 3 0x17bd8d70c8f89900))) (.node 45088639 (.node 45075073 (.leaf 2 0x6eea8c3053c0) (.leaf 3 0x1af50d9ba7fff50da5780)) (.node 45834069 (.leaf 3 0x5452a30d8893427a5063c0) (.leaf 3 0x4b0e4028b35480)))) (.node 48504641 (.node 46196427 (.node 46023799 (.leaf 2 0xda4c090c0) (.leaf 3 0x255a70183ba53d2070934480)) (.node 46555791 (.leaf 3 0x3351510268735440) (.leaf 3 0x18162c9f5dab72b2500))) (.node 48687103 (.node 48576127 (.leaf 2 0x355020811756c0) (.leaf 3 0x124628077aaaa089035540)) (.node 48749731 (.leaf 3 0x3608e8b10dcd1bc7c824580) (.leaf 3 0x14093c0e36600)))))) (.node 50328573 (.node 49771837 (.node 49130287 (.node 48758403 (.node 48754157 (.leaf 2 0x450589d1f9641636740) (.leaf 3 0x92790819f85840)) (.node 48758583 (.leaf 2 0xafb03ac0) (.leaf 3 0x1ec93f7079566c1da257c0))) (.node 49138937 (.node 49134103 (.leaf 2 0x37c4840) (.leaf 3 0x3e646098acfb310b6680)) (.node 49139691 (.leaf 3 0x4dc24e004f4480) (.leaf 3 0x49045021318b4c09900)))) (.node 50142241 (.node 49930303 (.node 49816951 (.leaf 2 0x8b12212680) (.leaf 3 0x756be1d56ca48b80)) (.node 50063201 (.leaf 3 0x7fdf0901dd597fe44344fc0) (.leaf 3 0x2de82da2c416c8900))) (.node 50322751 (.node 50200193 (.leaf 2 0x2142377e86140) (.leaf 3 0x3b8516f5e25d7364fc0)) (.node 50327813 (.leaf 3 0x1340adb39000c8568e00) (.leaf 3 0x12a882018a75580))))) (.node 51905281 (.node 50724477 (.node 50715103 (.node 50331549 (.leaf 2 0x3f42656aec0) (.leaf 3 0x49209c881e35c70606e349e67c0)) (.node 50718669 (.leaf 3 0xd53f57ad0755516090568dc0) (.leaf 3 0x42dabb216344083c8e40))) (.node 51027511 (.node 50724767 (.leaf 2 0x7b34663eb11166c0) (.leaf 3 0x334663f7118d101eaa9333257c0)) (.node 51428863 (.leaf 3 0x851b3b53635a32f3e5272600) (.leaf 3 0xe688a433465bf36204c53c0)))) (.node 52717453 (.node 52310143 (.node 52250593 (.leaf 2 0x6aa7c3c1a4ec0) (.leaf 3 0x9b286c283a6a408200)) (.node 52713237 (.leaf 3 0x2dd2de584c196ccbfe4c305fc0) (.leaf 3 0x22689561430a46c40))) (.node 53985287 (.node 52722687 (.leaf 2 0xaa85b44c0) (.leaf 3 0xc8b486490675580)) (.node 53995063 (.leaf 3 0xdba6bf402d3b886900) (.leaf 3 0x62dda1f987eb499cf962346fc0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab6 : GoodC 54195313 := ⟨(.node 72566057 (.node 61114177 (.node 57843959 (.node 55615269 (.node 54423449 (.node 54413661 (.node 54212401 (.leaf 2 0x2851c7b00) (.leaf 3 0x24590aa91b54f2c911b5740)) (.node 54420991 (.leaf 2 0x56372cec68a4c80) (.leaf 3 0x1ad428d00160b9c9f00))) (.node 55311881 (.node 55180093 (.leaf 2 0x136eee5063c0) (.leaf 3 0x2be283e0eb6640)) (.node 55604173 (.leaf 3 0x590889ac707040) (.leaf 3 0x75e31a111c6080)))) (.node 57110527 (.node 56951753 (.node 56036499 (.leaf 2 0xcd2bf688086adc0) (.leaf 3 0x81a06157ac7000)) (.node 56960191 (.leaf 3 0x48349caf8345c9582c35a06e40) (.leaf 3 0x7568d092dd2df8849c0))) (.node 57397783 (.node 57194551 (.leaf 2 0xb6af8d59919b25bc0) (.leaf 3 0x5bb129fc948300)) (.node 57403743 (.leaf 3 0x84829a2a35c6b4500) (.leaf 3 0x321b844d61437e6583430dd5d40))))) (.node 60133823 (.node 57858039 (.node 57851853 (.node 57847927 (.leaf 2 0x2c84000) (.leaf 3 0xf55225182601436540)) (.node 57855737 (.leaf 3 0x2a64685048aa4191234dd80) (.leaf 3 0x96c280c767dcc4f4640))) (.node 58852757 (.node 58390391 (.leaf 2 0x3b2ca47105cc0) (.leaf 3 0xb020e4c6b70c754c0)) (.node 59201413 (.leaf 3 0x50e246cb2a131c6c40) (.leaf 3 0xd9b7898b445100)))) (.node 60348121 (.node 60274751 (.node 60273753 (.leaf 2 0x1002212f5500) (.leaf 3 0xd13404067675c2b00)) (.node 60277247 (.leaf 3 0x660fead840333500) (.leaf 3 0x91e80815cc03c53c0))) (.node 60744447 (.node 60740233 (.leaf 2 0xea94505840) (.leaf 3 0x1a90614045000)) (.node 60751101 (.leaf 3 0x1d12818b71f45840) (.leaf 3 0x16f618a138366ef88935440)))))) (.node 65517601 (.node 65002283 (.node 62074391 (.node 61595551 (.node 61588129 (.leaf 2 0xb56232be4c4fc0) (.leaf 3 0xb74e789d1ad131ec70c05480)) (.node 61813699 (.leaf 2 0x13496240a8608d1e63c0) (.leaf 3 0x4528c1f2699285500))) (.node 64930057 (.node 64491997 (.leaf 2 0x16a99a05900) (.leaf 3 0x41a4d079f0adb24fd45471c0)) (.node 64983427 (.leaf 3 0x36cd8124415ed638164f40) (.leaf 3 0x4900e06344bd447140)))) (.node 65112473 (.node 65007433 (.node 65003713 (.leaf 2 0x3479782f3580) (.leaf 3 0xe3841aad738cb5700)) (.node 65007713 (.leaf 3 0x19676c1decddc3940) (.leaf 3 0x5b5a6220a6acbfe9630266c80))) (.node 65245249 (.node 65217193 (.leaf 2 0xd177840c0) (.leaf 3 0x354b851be807980)) (.node 65347573 (.leaf 3 0x20c10239a475f1e124d40) (.leaf 3 0x61e61a258e25c90c0))))) (.node 67631071 (.node 67125909 (.node 66584449 (.node 65519589 (.leaf 2 0x1fab2df2e1736740) (.leaf 3 0x6a96fcc8638041e95096af00)) (.node 67104669 (.leaf 3 0x57c0003c7d80026c3a93c0) (.leaf 3 0x10668d37e083395e687924fc0))) (.node 67342291 (.node 67272683 (.leaf 2 0x12685b5490c0) (.leaf 3 0x2ff320b6740247080)) (.node 67456981 (.leaf 3 0x300003d6c9efe186200) (.leaf 3 0x193a32de5a0c05d0a0092c0)))) (.node 71997697 (.node 69294333 (.node 68752847 (.leaf 2 0x65099b9bfe80b6de348e7bc0) (.leaf 3 0x68314149828aaeae40)) (.node 70289671 (.leaf 3 0x6b68f93923b44840) (.leaf 3 0x250a2ed527f3f648a84600))) (.node 72551449 (.node 72476629 (.leaf 2 0xd81457c0) (.leaf 3 0x14008d307962324c0)) (.node 72562807 (.leaf 3 0x3620ac8a5c4330d264fc0) (.leaf 3 0x471160a6acc7c605980))))))) (.node 79084193 (.node 74907907 (.node 74118019 (.node 73137017 (.node 73121791 (.node 72653153 (.leaf 2 0x20f45000) (.leaf 3 0x24d9fc594131c80813c5540)) (.node 73124781 (.leaf 2 0x1a243a0cb5640) (.leaf 3 0x2a8319556d0ba5500))) (.node 73138173 (.node 73137741 (.leaf 2 0x1940a75640) (.leaf 3 0x113081b382888f15d5ec0)) (.node 73570657 (.leaf 3 0x12688fc72d999970932366e80) (.leaf 3 0x86ae3736a4c53ddf18366c0)))) (.node 74721377 (.node 74424887 (.node 74125927 (.leaf 2 0xad1a75a1a366c0) (.leaf 3 0x12f46496cf1258e35540)) (.node 74719661 (.leaf 3 0x124c44624c6a2a3b3580) (.leaf 3 0xea960b91150c66640))) (.node 74898123 (.node 74730333 (.leaf 2 0x2e086040) (.leaf 3 0x60f0c1330a75540)) (.node 74903551 (.leaf 3 0xcd4f078d1fc40c0) (.leaf 3 0x5a82b9820b21e8305bc0))))) (.node 76808803 (.node 76529183 (.node 75497251 (.node 75485181 (.leaf 2 0x1d9e191f8a180) (.leaf 3 0xc40815733e4a46380)) (.node 75938761 (.leaf 3 0x13f18446f183a80) (.leaf 3 0x3b466bd6c0d756875042836600))) (.node 76541011 (.node 76537231 (.leaf 2 0x1b3ba306940) (.leaf 3 0x334d61046a4641a4ec0)) (.node 76545829 (.leaf 3 0x5310120735500) (.leaf 3 0x23311a36472240b0668e67c0)))) (.node 77858009 (.node 77141269 (.node 76817023 (.leaf 2 0x2dfa868c0) (.leaf 3 0x8da259e13236107b46c0)) (.node 77842333 (.leaf 3 0x2606cdf2087649fade305bc0) (.leaf 3 0x8eaf78545618287100))) (.node 78455203 (.node 78056543 (.leaf 2 0x2361a39c9040) (.leaf 3 0xa86a444cc46980)) (.node 78471103 (.leaf 3 0x85b5653d5c51b4f47040) (.leaf 3 0x56369b229a24518b145b263c0)))))) (.node 82766993 (.node 80985913 (.node 80692363 (.node 80367631 (.node 80182573 (.leaf 2 0x814ab0a8c0) (.leaf 3 0xc60dd5caf8458ef5694f749080)) (.node 80369561 (.leaf 2 0x74e85b00) (.leaf 3 0x5932b68a45b34644b36c0))) (.node 80785423 (.node 80693143 (.leaf 2 0x8124e67c48c0) (.leaf 3 0x5994841a26f046880)) (.node 80870807 (.leaf 3 0x3467f6077aa8ce46b4500) (.leaf 3 0x2f47470167ba53edba91754c0)))) (.node 81615549 (.node 80997549 (.node 80992299 (.leaf 2 0x2dac5ac0) (.leaf 3 0x2bab6018373cd9ce0a8846e8e5bc0)) (.node 81008713 (.leaf 3 0x2d42279bfb3452610202c9fbea460c0) (.leaf 3 0x89ca10114947a4680))) (.node 81634941 (.node 81627071 (.leaf 2 0x65601080) (.leaf 3 0x745dac504f56d06068c0)) (.node 82119379 (.leaf 3 0x135dca4dd53822430e23abe80) (.leaf 3 0x2d208749d33c50a344c0))))) (.node 87340633 (.node 85438361 (.node 83414211 (.node 82767551 (.leaf 2 0x19a5c2940) (.leaf 3 0x306b9e142b805900)) (.node 85436891 (.leaf 3 0x861fa282f438164e80) (.leaf 3 0x18b26d075136173600))) (.node 86111231 (.node 85442321 (.leaf 2 0x2be8333480) (.leaf 3 0x95ea5c1c040068a080)) (.node 87271381 (.leaf 3 0x57c4ac0280b6ae1b0180aeaf00) (.leaf 3 0xd1201d6446a1a164d00)))) (.node 90166399 (.node 89499387 (.node 89456671 (.leaf 2 0x1d64cc09350b200) (.leaf 3 0x454c0618244dfb20b6740)) (.node 89503913 (.leaf 3 0x754ea418788421a249ec0) (.leaf 3 0xd12bea121e438db4a74440))) (.node 92040079 (.node 91666389 (.leaf 2 0x46d3aa545fc0) (.leaf 3 0x1d67b24766cc38db508d1e00)) (.node 92386461 (.leaf 3 0x8d1aa823189eb526124d00) (.leaf 3 0x2dc39aa31ec682e6ec0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab7 : GoodC 92393031 := ⟨(.node 115703583 (.node 101449713 (.node 98276351 (.node 97262623 (.node 96743901 (.node 93111587 (.node 93092739 (.leaf 2 0x3b825142079be00) (.leaf 3 0x259453aa63681e2480)) (.node 96739933 (.leaf 2 0x12e9bf0b74440) (.leaf 3 0x8894f0f4602c992445b4400))) (.node 96991901 (.node 96753697 (.leaf 2 0xd18cc460c0) (.leaf 3 0x8f449d92bf31172600)) (.node 97152031 (.leaf 3 0x24a510e2230c98fe8ead80) (.leaf 3 0xd5218b32f1db6740)))) (.node 97511319 (.node 97505137 (.node 97497473 (.leaf 2 0x2a66ccc45200) (.leaf 3 0x3a24fa2ba25058c75480)) (.node 97509343 (.leaf 3 0x3c31a3364481a4ec0) (.leaf 3 0x4cbac389da2e0cb665fc0))) (.node 97517351 (.node 97517181 (.leaf 2 0x1d570436600) (.leaf 3 0x6281a4f950e31e0863c0)) (.node 98255613 (.leaf 3 0xa830d458d2747d60b66680) (.leaf 3 0xc04c70475688b46880))))) (.node 100640769 (.node 99876737 (.node 98864611 (.node 98279037 (.leaf 2 0x1598582e6cc0) (.leaf 3 0x12a69ac68468322936680)) (.node 99856417 (.leaf 3 0x876c0882b466972594b5740) (.leaf 3 0xc5cd6ce53dc407759a3472bfd846900))) (.node 100278271 (.node 100138817 (.leaf 2 0x1b373ce824857c0) (.leaf 3 0xb5640b185f0ee4415ecf40)) (.node 100388513 (.leaf 3 0xa70a0816ff02036680) (.leaf 3 0x3ab120e08ef03126b66ec0)))) (.node 100672087 (.node 100655501 (.node 100646911 (.leaf 2 0x1d531fff0c0568d40) (.leaf 3 0xa8d19364fa399fd0065aa67c0)) (.node 100657143 (.leaf 3 0x14ad1b9c3a693e45940) (.leaf 3 0x5f5657ca8544c8f6282f95f4ee34959415d5e53c0))) (.node 101431293 (.node 100792961 (.leaf 2 0xcf3d08980) (.leaf 3 0x22d0b282606d17948366e80)) (.node 101446607 (.leaf 3 0x480a12a3e3641812d623eeb05b2a6d00) (.leaf 3 0x4b32c9f821dd5d6dc6240)))))) (.node 108838831 (.node 105434499 (.node 103810561 (.node 102055021 (.node 102036553 (.leaf 2 0x20df2250389d1d00) (.leaf 3 0x9fabf1a0a124f7b1c6880)) (.node 103789759 (.leaf 2 0x1a3d10e494354c0) (.leaf 3 0x24c6c4581857393cb7cd80e35600))) (.node 104588569 (.node 104474089 (.leaf 2 0x16aa8ee7e5063c0) (.leaf 3 0x6cf1a7d220ae80f354c0)) (.node 105028961 (.leaf 3 0x1c0dfc984cdc594078c0) (.leaf 3 0x9074420c498c0)))) (.node 107996221 (.node 107146471 (.node 105445371 (.leaf 2 0x1e086940) (.leaf 3 0x1411ec94fb44240)) (.node 107990041 (.leaf 3 0x17fafb844b74a7b0fe2500c6ae40) (.leaf 3 0x1263f6180cc26176d0ae7bc0))) (.node 108271979 (.node 107996731 (.leaf 2 0x5ab1d04a40) (.leaf 3 0x364dfcc38bfc481a36640)) (.node 108385561 (.leaf 3 0x27ca245beac6880) (.leaf 3 0x428b68955eb89940))))) (.node 113915881 (.node 110913353 (.node 110350173 (.node 108841981 (.leaf 2 0x49b8606300) (.leaf 3 0xb80262c91da023007b565fc0)) (.node 110358047 (.leaf 3 0x4cf630a7b0c754c0) (.leaf 3 0x689084e098d2164974540))) (.node 111230319 (.node 111210609 (.leaf 2 0x2216e1375540) (.leaf 3 0x754fc1c37780e87744c0)) (.node 112099937 (.leaf 3 0x438180b2654ab994f5540) (.leaf 3 0x7d9c8271c1b6d32543640)))) (.node 114805829 (.node 114367663 (.node 113920511 (.leaf 2 0xd127e0d0cb5700) (.leaf 3 0x1b37004b47494004fa66f40)) (.node 114784251 (.leaf 3 0xd1911c024b665f107240) (.leaf 3 0x1bd5eff8301cf5e1d2480))) (.node 114818303 (.node 114806623 (.leaf 2 0x644e0c5080) (.leaf 3 0xe164ecf44b453a095324fc0)) (.node 114836081 (.leaf 3 0x59b3db044468f44c502f4657c0) (.leaf 3 0x7451c3bb28593c8440fc0))))))) (.node 135214213 (.node 123664993 (.node 120545343 (.node 116786377 (.node 115715877 (.node 115703703 (.leaf 2 0x1ac3a80) (.leaf 3 0xe89b363315a36e5a373680)) (.node 115715903 (.leaf 2 0x4819c0) (.leaf 3 0x5558de00fa9950d25c40c0))) (.node 117706629 (.node 117699583 (.leaf 2 0x8284840) (.leaf 3 0x2266c9a1c92ec6b80)) (.node 118408903 (.leaf 3 0x453bbca0905b54c0) (.leaf 3 0x69cc60c1163cb0c0)))) (.node 121503163 (.node 120674563 (.node 120552969 (.leaf 2 0x6a9876324eae80) (.leaf 3 0x754e0877a0b35440)) (.node 121494143 (.leaf 3 0x939c14089750a180) (.leaf 3 0x6693ffc41d970f11d76700))) (.node 122228737 (.node 122215783 (.leaf 2 0xd60cca7a82063c0) (.leaf 3 0x16cc08e322c91e6e23053c0)) (.node 123041719 (.leaf 3 0x5abb19129427c3900) (.leaf 3 0x96257bc2831e0588b4700))))) (.node 131015207 (.node 129950473 (.node 124144311 (.node 124123673 (.leaf 2 0x10c549040) (.leaf 3 0x218d5da48ab55c1803c0fc0)) (.node 129852187 (.leaf 3 0x5fca1ed25c06f86880) (.leaf 3 0x7e840f5333dec6800))) (.node 130022401 (.node 130014991 (.leaf 2 0x5cdd6e9641a25bc0) (.leaf 3 0xf552832383140)) (.node 130530823 (.leaf 3 0x3a24e611e7c27813cb666ae57c0) (.leaf 3 0x68a9cac9211a29c9a4540)))) (.node 134206741 (.node 131039189 (.node 131025407 (.leaf 2 0x67577c2f46c0) (.leaf 3 0x3d935e8fc386b58c856911e40)) (.node 134182231 (.leaf 3 0x2993ffe8238241a14d5e8fc08058b100) (.leaf 3 0xeac7d21b13a3760c6140))) (.node 134668201 (.node 134208847 (.leaf 2 0x1249fdd45900) (.leaf 3 0x1680a226f673a891b24fc0)) (.node 134725567 (.leaf 3 0x59f868d9a80308100) (.leaf 3 0x1f693ef043d9bfa01c265c0)))))) (.node 148270519 (.node 145103071 (.node 138575373 (.node 135249791 (.node 135249061 (.leaf 2 0x10a0b278d490fb5640) (.leaf 3 0xfb257fe1d6cd968a9253c0)) (.node 135266003 (.leaf 2 0x13a39f7f1c0675657c0) (.leaf 3 0x668005212cd210b2f2c867565fc0))) (.node 140570329 (.node 139477759 (.leaf 2 0xdf98694480) (.leaf 3 0x2091ca5426a06a584e40)) (.node 143963983 (.leaf 3 0x2b85356a6c07000) (.leaf 3 0x81100654156ccf7a1b87b4600)))) (.node 146257907 (.node 145133441 (.node 145115133 (.leaf 2 0x2bc60e35740) (.leaf 3 0xb552c78d355d1c87000)) (.node 146249553 (.leaf 3 0x5aa61da38aa601f35c0) (.leaf 3 0xc568e9a6184a8c1b469d1d80))) (.node 146275749 (.node 146274367 (.leaf 2 0x7f861cf6680) (.leaf 3 0x6aae10487d1bd28a35480)) (.node 147133561 (.leaf 3 0x24c8a1213d5b2212f66c0) (.leaf 3 0x4f817e51dc546ac0))))) (.node 150177761 (.node 149464361 (.node 149450597 (.node 148290887 (.leaf 2 0x42546900) (.leaf 3 0x144aa9955b25ff3307140)) (.node 149461261 (.leaf 3 0x4cb477aaa0048c0) (.leaf 3 0x2d58b1ac8a04c0))) (.node 149790909 (.node 149466623 (.leaf 2 0x1d141706080) (.leaf 3 0xcabf18a19cd989880)) (.node 149814787 (.leaf 3 0x33473d9174ac263478c0) (.leaf 3 0xb65d7e024d5f44a00)))) (.node 151895047 (.node 150976367 (.node 150966271 (.leaf 2 0x37feb4a080) (.leaf 3 0xeac40386b9280e35780)) (.node 151868251 (.leaf 3 0x19a4fd830a78e787a00) (.leaf 3 0x43c993f21b0f30705a40))) (.node 153074461 (.node 153064063 (.leaf 2 0x15f1967c5453c0) (.leaf 3 0x95baa4350c10d5f881180a0a0ad1e57c0)) (.node 153080687 (.leaf 3 0x6a11230ec38cb5500) (.leaf 3 0x4911511cd8b45480)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab8 : GoodC 153467927 := ⟨(.node 200800771 (.node 174700543 (.node 161583001 (.node 156342841 (.node 154271573 (.node 153680767 (.node 153633901 (.leaf 2 0x93c86584a3640) (.leaf 3 0xadd8d85356fb6a1f2600)) (.node 154254593 (.leaf 2 0x23ab471562536640) (.leaf 3 0xd92ded043889486980))) (.node 155703143 (.node 154283383 (.leaf 2 0x5b576b0a39a06f00) (.leaf 3 0xc04c90c6300)) (.node 155712287 (.leaf 3 0xb98c19ec5f4480) (.leaf 3 0x68a2fc304e82b3440)))) (.node 156942311 (.node 156930429 (.node 156521759 (.leaf 2 0x74489e5c9040) (.leaf 3 0x248bb30c9842347080)) (.node 156940687 (.leaf 3 0x9219448409d1dc9b4702c4c593f40) (.leaf 3 0x19a55ee10a1b257da450c0))) (.node 160707023 (.node 158159633 (.leaf 2 0x24e808aa80) (.leaf 3 0x150b1026582b07744c0)) (.node 161373103 (.leaf 3 0x2d933f74286ffab83f35c0) (.leaf 3 0x2d98e07690ae5ed4734540))))) (.node 165533521 (.node 163232689 (.node 161984289 (.node 161975311 (.leaf 2 0xb60f89a00) (.leaf 3 0x4821a25228cb5640)) (.node 162004683 (.leaf 3 0x16a95f1560fe8be10a8819413f80) (.leaf 3 0x8d32b51c5416207060927e6bcc892b253c0))) (.node 163269753 (.node 163239653 (.leaf 2 0x25e06040) (.leaf 3 0x345c422ea1ae6f4d8c1e76580)) (.node 164235619 (.leaf 3 0x13230b28629148aeaec0) (.leaf 3 0x42b0dc28668b6ca9c0)))) (.node 170876963 (.node 166828421 (.node 165753641 (.leaf 2 0xa92b886c62c0) (.leaf 3 0x1837c3b34c10b09575480)) (.node 170855259 (.leaf 3 0xc93249faeb8689e387100) (.leaf 3 0x7788a111087800))) (.node 172199393 (.node 170880573 (.leaf 2 0x646908765c0) (.leaf 3 0x2b1b249c611031115754c0)) (.node 173331583 (.leaf 3 0x2b3b8f080a1337b8ac5880) (.leaf 3 0xd59279aa551004900)))))) (.node 195010273 (.node 184786149 (.node 183333407 (.node 179002423 (.node 177604547 (.leaf 2 0x50598782b465fc0) (.leaf 3 0x126fa2243f83e573480)) (.node 180353653 (.leaf 2 0x33401d0668f00) (.leaf 3 0x67cc3c6d0d26585bc0))) (.node 183810569 (.node 183342531 (.leaf 2 0x1a275ec6880) (.leaf 3 0x4773920fc05921440)) (.node 184749349 (.leaf 3 0x2bfc90203a289880) (.leaf 3 0x3564e3288d4b8247a00)))) (.node 194288377 (.node 193472023 (.node 184786747 (.leaf 2 0x3b39f049c0) (.leaf 3 0xcd1241480556401535780)) (.node 193507393 (.leaf 3 0xe2046911cc724480) (.leaf 3 0x291b372bfba16765ba85100))) (.node 194526083 (.node 194347297 (.leaf 2 0xcc449035500) (.leaf 3 0x172447f44467789000)) (.node 194999423 (.leaf 3 0x16de84923935492c0) (.leaf 3 0xcd37d0b3b3518166a8aec0))))) (.node 197721193 (.node 195034351 (.node 195022629 (.node 195011111 (.leaf 2 0x22dabd8414b65c0) (.leaf 3 0x2b7c387829c0)) (.node 195033647 (.leaf 3 0x754afc1a1a494c634580) (.leaf 3 0xa222e6fd6627d5e50273500))) (.node 196542293 (.node 195034577 (.leaf 2 0x695f8840405663c0) (.leaf 3 0x6d90e0b5acc2af6600)) (.node 196557687 (.leaf 3 0x3a25fe0692b71546f4440) (.leaf 3 0x3a2480e40e0b886ae80)))) (.node 199753471 (.node 199288759 (.node 199280863 (.leaf 2 0x35594318b6680) (.leaf 3 0x428273c38b5b345bc6f468d40)) (.node 199721089 (.leaf 3 0x29d127898282c9d543100) (.leaf 3 0xe366cbfc4747c1a4faf20d255c0))) (.node 200548351 (.node 200277443 (.leaf 2 0x7d061270b36667c0) (.leaf 3 0x2fa46176594974640)) (.node 200669701 (.leaf 3 0xe3783da379c06ac0) (.leaf 3 0xd1e1f0bbb37437c89c0))))))) (.node 220700343 (.node 209239739 (.node 202873871 (.node 201314303 (.node 201313271 (.node 201303253 (.leaf 2 0x51f8ba86adc0) (.leaf 3 0x136a3086b46a00)) (.node 201314007 (.leaf 2 0x25185040) (.leaf 3 0x920029bf112680))) (.node 201356159 (.node 201325053 (.leaf 2 0x19a53d3947140) (.leaf 3 0x1d1097f1c39e2116c64366e5fc0)) (.node 202866303 (.leaf 3 0x36196e54d5266248040) (.leaf 3 0x5a89d5bb1a5844000)))) (.node 205709311 (.node 204073033 (.node 202899069 (.leaf 2 0x295b2e38f65600) (.leaf 3 0x6ce8de022aa0041c0)) (.node 205668223 (.leaf 3 0x9fab48ee836653f6c87040) (.leaf 3 0x3fec16397e6a38554cf00))) (.node 208765471 (.node 207605821 (.leaf 2 0x3aa80d058568e77c0) (.leaf 3 0x93d00e114d886240)) (.node 209174047 (.leaf 3 0xa555204680024b6740) (.leaf 3 0x32629a2377e901b253c0))))) (.node 216507433 (.node 215971501 (.node 210891049 (.node 210869013 (.leaf 2 0x70820a080) (.leaf 3 0x1d569111d1a70a06800)) (.node 214306783 (.leaf 3 0x6cc18d1b26276b18b100) (.leaf 3 0x118f9a498b0c14adaa4fc0))) (.node 215989153 (.node 215979979 (.leaf 2 0x1b2cba86980) (.leaf 3 0xc220d4349bf50a356c0)) (.node 215993091 (.leaf 3 0x92e042815a354dc6280) (.leaf 3 0x7aa57e7112ac1039c0)))) (.node 217654347 (.node 216820801 (.node 216587263 (.leaf 2 0x869408940) (.leaf 3 0x68c4c3c9a65b124b6640)) (.node 217126913 (.leaf 3 0x81662260b6acaf804c7800) (.leaf 3 0x10bd1d96b189b45a84e89040))) (.node 217687513 (.node 217677643 (.leaf 2 0x10b6ae5af43f3440) (.leaf 3 0x1821cd0e46a00)) (.node 217693173 (.leaf 3 0x3449162da36898cb5640) (.leaf 3 0x5f608e91ab66baa42cc668f00)))))) (.node 231407411 (.node 227807011 (.node 222438143 (.node 221079217 (.node 220712033 (.leaf 2 0x1dad871c0) (.leaf 3 0x21b449819d5e0b80e75580)) (.node 221880361 (.leaf 2 0x10bff0a080) (.leaf 3 0x12a5d9564ad53170634440))) (.node 224174459 (.node 222461003 (.leaf 2 0x1aa6770682e6dc0) (.leaf 3 0xd5510715b0aa8eae00)) (.node 224190999 (.leaf 3 0x7f07000147800) (.leaf 3 0x546811dee0a94b03185080)))) (.node 229601921 (.node 228889093 (.node 227839351 (.leaf 2 0x2309e3c164d00) (.leaf 3 0x6c1b028b64af810581a4f00)) (.node 229568883 (.leaf 3 0x4ed8923249b22c83c0) (.leaf 3 0x1524e35d4702c9c02207840))) (.node 229637487 (.node 229609893 (.leaf 2 0x92f64c6baa67c0) (.leaf 3 0x428475727f3e01e4344080)) (.node 229934743 (.leaf 3 0x93d6880de2440c0) (.leaf 3 0x4c21ac47ded487baa4c01b0a840))))) (.node 241099007 (.node 235413309 (.node 231432153 (.node 231422973 (.leaf 2 0x3b968702e6f80) (.leaf 3 0xcd3587e88d08ab5500)) (.node 233560851 (.leaf 3 0x3344110830c0) (.leaf 3 0x24b6207a2aeaa343840))) (.node 238682113 (.node 235413473 (.leaf 2 0x3aa710e5ba5bc0) (.leaf 3 0x428493b9e4909a45d91be0b040)) (.node 241055281 (.leaf 3 0x4282c9dcdcc70468c707fa95b5500) (.leaf 3 0x55a1398f0adc07b4480)))) (.node 242961793 (.node 241108991 (.node 241107431 (.leaf 2 0x1d11d646100) (.leaf 3 0x142299420493ea8890366d80)) (.node 242949507 (.leaf 3 0x181a908869f84902e6f40) (.leaf 3 0x1415a3c6661b1c98ea033164f00))) (.node 243004413 (.node 242962989 (.leaf 2 0x108850c0) (.leaf 3 0x25df8d55950e25480)) (.node 243007487 (.leaf 3 0x28d540a2efc5880) (.leaf 3 0x41815a393f99b1c05a5145453c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab9 : GoodC 244444441 := ⟨(.node 313858201 (.node 292528029 (.node 269778689 (.node 260030933 (.node 248257231 (.node 247318553 (.node 246337477 (.leaf 2 0x2a4d47280) (.leaf 3 0x199ee653a220cb1e2640)) (.node 247329883 (.leaf 2 0x3223c3c6800) (.leaf 3 0x68be067851225bf85b56c0))) (.node 259752001 (.node 248295703 (.leaf 2 0x689b65c7900) (.leaf 3 0xe548c267058c0)) (.node 260029643 (.leaf 3 0x1eccbaa04295cbbdf25b6700) (.leaf 3 0x5aacc8285a44980)))) (.node 268364801 (.node 262045139 (.node 260046847 (.leaf 2 0x2161421a82be77f41475a86d00) (.leaf 3 0x124c93204c491e4d25057c0)) (.node 262078463 (.leaf 3 0xe8ca43829ab803788180) (.leaf 3 0xfb5802a93ad2727e03fc22f0aeae00))) (.node 268418911 (.node 268410817 (.leaf 2 0x19a08046880) (.leaf 3 0x4fc022eb74dfc1e1b366c0)) (.node 269450879 (.leaf 3 0x5df5385029558882b465bc0) (.leaf 3 0x5bc0a57cfc7b40))))) (.node 281183923 (.node 270531791 (.node 270488401 (.node 270482383 (.leaf 2 0x95514ca000) (.leaf 3 0xbb3a00e1ba4fce05200)) (.node 270498549 (.leaf 3 0x1aaa9ab94fa48358ec0c35580) (.leaf 3 0x7ab2b0eb44142668e80))) (.node 277146209 (.node 274999167 (.leaf 2 0x5d92be584b2a5bc0) (.leaf 3 0x167c58a945000)) (.node 277178883 (.leaf 3 0x24e20411468c0) (.leaf 3 0xe114d659574a5ca94c8c80)))) (.node 290257567 (.node 287974741 (.node 281188249 (.leaf 2 0x4998306080) (.leaf 3 0x26c14a5d1c190c10d5f40)) (.node 290223469 (.leaf 3 0x1ab2c7c960f6352d2600) (.leaf 3 0x5be8d072143200))) (.node 290671201 (.node 290263199 (.leaf 2 0x5aa73ec051aa57c0) (.leaf 3 0x14ab1505e694845880)) (.node 292505071 (.leaf 3 0x2bab9a541c0662ebe7950700) (.leaf 3 0x3d57458b1450c87180)))))) (.node 306132357 (.node 298930109 (.node 294282721 (.node 292551551 (.node 292551527 (.leaf 2 0x39c947980) (.leaf 3 0xd6d5c41e2fab29e02a40)) (.node 292552301 (.leaf 2 0x668928a65600) (.leaf 3 0x1027477834431376700))) (.node 297699547 (.node 296593833 (.leaf 2 0x8cbcc1635680) (.leaf 3 0x9f001c6f006240)) (.node 298905143 (.leaf 3 0x3448a7568952695356c0) (.leaf 3 0x4932e0bf563e547040)))) (.node 301940733 (.node 299592873 (.node 299559347 (.leaf 2 0x491468674400) (.leaf 3 0xa3383914943b34c0)) (.node 299630211 (.leaf 3 0x3d570bec8146a2c266e80) (.leaf 3 0x1c6316cb1c2f8d35680))) (.node 301989307 (.node 301951869 (.leaf 2 0x4a7c8e95c8e80) (.leaf 3 0xcbf0ba8c0b324053c0)) (.node 303775741 (.leaf 3 0x9a683a550deac9fc4204fc0) (.leaf 3 0x11ae6e2c2be0011f0a0a0ad1e53c0))))) (.node 308507603 (.node 306956863 (.node 306156233 (.node 306148949 (.leaf 2 0x24488b9bf407a3e5eae00) (.leaf 3 0x20f30061d431c0)) (.node 306165063 (.leaf 3 0x6885d03147d86c286dc0) (.leaf 3 0xe882e42a5057c1503d3440))) (.node 307323941 (.node 307266781 (.leaf 2 0x3959949880) (.leaf 3 0x2bc452adfc28226bc0)) (.node 307754287 (.leaf 3 0x1388b09c9824b480c0) (.leaf 3 0x6c7ca9430f4c7840)))) (.node 311369277 (.node 308563963 (.node 308533889 (.leaf 2 0x53b3a7971c76600) (.leaf 3 0x19004c2e6e85fc7100)) (.node 308571583 (.leaf 3 0x1d3c163649fa085b40) (.leaf 3 0x2a2a09847868c0))) (.node 312226141 (.node 311431683 (.leaf 2 0xb567772212440) (.leaf 3 0x43461a5047e29a257c0)) (.node 313827167 (.leaf 3 0x12981b9a505c48a8c0) (.leaf 3 0x248f0a6ae49047800))))))) (.node 366658779 (.node 326541269 (.node 322955161 (.node 316336767 (.node 313884569 (.node 313868287 (.leaf 2 0x393018ea6ae40) (.leaf 3 0x2d55268b46b18e355c0)) (.node 316319309 (.leaf 2 0x9db2cb240) (.leaf 3 0xa8523780e28f3558c3040))) (.node 321454247 (.node 321413251 (.leaf 2 0x6889ace44b840) (.leaf 3 0x25363ed55f841c0)) (.node 321478243 (.leaf 3 0x12e7a3ad5e6b8344fc0) (.leaf 3 0x161e4f283ba3793b5680)))) (.node 323988101 (.node 323945859 (.node 323485079 (.leaf 2 0x5aa730e36540) (.leaf 3 0x356a00968b601d09840)) (.node 323968681 (.leaf 3 0x54601a4fff1c926cf40) (.leaf 3 0xecc1a12189937e688b350653c0))) (.node 324009363 (.node 323990193 (.leaf 2 0x10645000) (.leaf 3 0x5d9b9c462c9d93607980)) (.node 326506567 (.leaf 3 0x7b3d2c4e192df408430713a3f80) (.leaf 3 0x217a3b687116ac7900))))) (.node 341753943 (.node 333631827 (.node 331041133 (.node 328476991 (.leaf 2 0x336943040) (.leaf 3 0x42b547b444d7f00b080)) (.node 331074141 (.leaf 3 0xc5e8dc11e3c4832384fc0) (.leaf 3 0x6681be239610305840))) (.node 341729187 (.node 333656751 (.leaf 2 0x10c5000) (.leaf 3 0x1aa26ec382f591e76680)) (.node 341747383 (.leaf 3 0x67c3bbf10365c0) (.leaf 3 0xcf36e80ea684000)))) (.node 346707841 (.node 344400933 (.node 341763731 (.leaf 2 0x5f70674500) (.leaf 3 0x32267c8e258945c6840)) (.node 344457207 (.leaf 3 0x10a6af042120d6c8ec9f83c368e40) (.leaf 3 0x6ab16cc4041abe8593400))) (.node 349435243 (.node 349084543 (.leaf 2 0x4403a00) (.leaf 3 0x36c95f86a8f40ae049940)) (.node 357998233 (.leaf 3 0x25f0911768da145b45c0) (.leaf 3 0x16cd03b5b060141887d87b4440)))))) (.node 393042211 (.node 387020559 (.node 369544687 (.node 366686589 (.node 366673511 (.leaf 2 0x33546940) (.leaf 3 0xf6c162dc461c0)) (.node 369532673 (.leaf 2 0x356a328124c40) (.leaf 3 0x13f9c2503e16133657c0))) (.node 369572123 (.node 369560497 (.leaf 2 0x8a990858c0) (.leaf 3 0x1245105346038c7280)) (.node 372421323 (.leaf 3 0x1d12559e22c4c84080) (.leaf 3 0xb79180180f6c58c0)))) (.node 389052931 (.node 387647297 (.node 387021197 (.leaf 2 0x1a30244b80) (.leaf 3 0x1c64bf2827d0bf5580)) (.node 388572523 (.leaf 3 0xd11f83f938880f40098c0) (.leaf 3 0xb6afaa81e4c6cb927641226fc0))) (.node 390022067 (.node 389996927 (.leaf 2 0x492c9c08a040) (.leaf 3 0x1b8916d10ceb702f3440)) (.node 390068663 (.leaf 3 0x25985b58f0b2f47a00) (.leaf 3 0xdcdc84c14411ef6780))))) (.node 399458671 (.node 398473249 (.node 393072769 (.node 393045711 (.leaf 2 0x354aa9192440) (.leaf 3 0xf398d30c0a1400)) (.node 393116363 (.leaf 3 0x92222d109215f0c0440) (.leaf 3 0x2477b20b0ca42f3500))) (.node 398577601 (.node 398534977 (.leaf 2 0xc3ad212400) (.leaf 3 0x10f2c81aa697c6a00)) (.node 399456401 (.leaf 3 0xe8bfd20ecdba24f0a1c0) (.leaf 3 0x9fde4582c2dab96f004300)))) (.node 402603647 (.node 401208331 (.node 399506567 (.leaf 2 0x10b248fae86900680) (.leaf 3 0x1f12d270a13a3df423c500c7664fc0)) (.node 401603459 (.leaf 3 0x505757c1f8b428cf09800) (.leaf 3 0xc50f1e7d48aca280))) (.node 402626687 (.node 402624511 (.leaf 2 0x3a266161f0af664fc0) (.leaf 3 0xfc0a754bfc534580)) (.node 402628049 (.leaf 3 0x10222585f46c0) (.leaf 3 0x32280efb24fc5c50c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab10 : GoodC 402650111 := ⟨(.node 492708431 (.node 444833353 (.node 421750493 (.node 405798863 (.node 405724511 (.node 403071217 (.node 402755011 (.leaf 2 0x830d998fd00b33267c0) (.leaf 3 0x18103899aaf4446940)) (.node 403173119 (.leaf 2 0xb246f12248800) (.leaf 3 0x3448762f34cdb704b080))) (.node 405747183 (.node 405726721 (.leaf 2 0x23552851c0) (.leaf 3 0x4284f57dc4d1c13364da46980)) (.node 405797751 (.leaf 3 0x6cb3d9a40f871706c8f00) (.leaf 3 0xf661609926044940)))) (.node 415211737 (.node 408216607 (.node 408176983 (.leaf 2 0x83f6305b35c0) (.leaf 3 0x280aa3d2263d47e3c5fc0)) (.node 411360211 (.leaf 3 0x9274da1eb7a5f42d25c0) (.leaf 3 0x24ef8f08124e4fe2162125c0))) (.node 418433277 (.node 415219393 (.leaf 2 0x23859b24fc0) (.leaf 3 0x18a587a58be406a40)) (.node 421742873 (.leaf 3 0x314242584551488a4d80) (.leaf 3 0xd10360bcd28ba373400))))) (.node 433174271 (.node 431954049 (.node 428543341 (.node 421782313 (.leaf 2 0x1d7ac7b488dc0) (.leaf 3 0xf839b830c0)) (.node 428605663 (.leaf 3 0x24d46c5a3ff87240) (.leaf 3 0x5d42e404b27bc585fc0))) (.node 431981483 (.node 431961917 (.leaf 2 0x2354174640) (.leaf 3 0x1dcfc70583080)) (.node 431986901 (.leaf 3 0x3a6c325730568fb4d46000) (.leaf 3 0x3072c85457d9e43f3640)))) (.node 435344341 (.node 435303809 (.node 433549321 (.leaf 2 0x159e9a4c5fc0) (.leaf 3 0xfeae228858598a200)) (.node 435308691 (.leaf 3 0x7833abc55c6880) (.leaf 3 0x29e0391008eadc145040))) (.node 441400683 (.node 435367927 (.leaf 2 0xca1a0c0af80) (.leaf 3 0x55003520106a00)) (.node 441432157 (.leaf 3 0x12682d071f22c734440) (.leaf 3 0xc8808e3334299870c0)))))) (.node 462814823 (.node 455685141 (.node 455595409 (.node 448351791 (.node 444907753 (.leaf 2 0x1d964f6c834400) (.leaf 3 0xa2ebf2d6ab0ed0e1548d80)) (.node 448399747 (.leaf 2 0x193303c164c40) (.leaf 3 0x1241a1c5200d2540))) (.node 455638789 (.node 455614021 (.leaf 2 0xcd48941c0a6adc0) (.leaf 3 0x44d8c0faf0eb54c0)) (.node 455663613 (.leaf 3 0x1d5878f8f09eac9ffe12b6740) (.leaf 3 0x2d56a1c63b5e0747eae80)))) (.node 459217741 (.node 459182263 (.node 457722913 (.leaf 2 0xb556fdb2951580) (.leaf 3 0x627e354c31c8a880)) (.node 459201241 (.leaf 3 0x92b60c6f45cd8c7080) (.leaf 3 0xd0e0c406240))) (.node 459274901 (.node 459219567 (.leaf 2 0x5b450468e40) (.leaf 3 0x18f54236d53109c8080)) (.node 462779631 (.leaf 3 0x1246a729cb0468e64050c0) (.leaf 3 0x73014a0e188000))))) (.node 482191513 (.node 470826927 (.node 467122763 (.node 462847829 (.leaf 2 0xce23477016c81c0) (.leaf 3 0x22746e398c756143000)) (.node 470824227 (.leaf 3 0x68ac57c786f796cb2c0) (.leaf 3 0x1dbe2fd56cf152640))) (.node 477178297 (.node 473611273 (.leaf 2 0x3b3106265c0) (.leaf 3 0xe6c605d2034b0c0)) (.node 481043063 (.leaf 3 0x5f7c2040b3c252440) (.leaf 3 0x744785e3c6210d4a840)))) (.node 486013327 (.node 485909603 (.node 482215697 (.leaf 2 0x898b9bcb9f87b4440) (.leaf 3 0xf05628b4961c06180)) (.node 485953691 (.leaf 3 0x19a623d6cc9d3c7880) (.leaf 3 0x32c2185aeb881c0))) (.node 488888779 (.node 486014967 (.leaf 2 0x89272d22857c0) (.leaf 3 0x133061002c20a1635740)) (.node 492674953 (.leaf 3 0x1a4e755720124da2370cb2c0) (.leaf 3 0x51da8b0ea6c79c0))))))) (.node 584998223 (.node 524140543 (.node 520029463 (.node 496597093 (.node 493965427 (.node 492761887 (.leaf 2 0x617307a00) (.leaf 3 0x9860b924ff805240)) (.node 496498143 (.leaf 2 0x16b1bca800) (.leaf 3 0x3e4b1c2f03c8000))) (.node 519994749 (.node 519568417 (.leaf 2 0x13250f074c840) (.leaf 3 0x668ce7f7e324b3e8c09800)) (.node 520006961 (.leaf 3 0x79dc34254949e840172440) (.leaf 3 0x6a95fd291cea97c3a80)))) (.node 521926627 (.node 520061921 (.node 520056491 (.leaf 2 0x182c87b40) (.leaf 3 0x66aee8acd2d286180)) (.node 521295493 (.leaf 3 0x33422804291648c9ff0407840) (.leaf 3 0x63ea6d04c0fc017890c0))) (.node 524035607 (.node 521990113 (.leaf 2 0x20512212400) (.leaf 3 0x171243a3c6140)) (.node 524060909 (.leaf 3 0x9e6d9acc7006087080) (.leaf 3 0x39e1e40d56e44340))))) (.node 540998351 (.node 536835349 (.node 524153789 (.node 524148629 (.leaf 2 0xd5cd44180) (.leaf 3 0x8511b766943200)) (.node 532672417 (.leaf 3 0xa063572be041d01830105a40) (.leaf 3 0xd38285e0fe65853c0))) (.node 537007269 (.node 536835583 (.leaf 2 0x12a1853c0) (.leaf 3 0x448d0906ea2fe7e0f5b277c0)) (.node 538901501 (.leaf 3 0x8568db8f920bae95a54164c80) (.leaf 3 0x1a83f90851dd98ff4106573440)))) (.node 575938777 (.node 562230547 (.node 541060959 (.leaf 2 0xb7c4284053c0) (.leaf 3 0x50538c17088b7e062328f00)) (.node 562374037 (.leaf 3 0x164cd3bb201575c8080) (.leaf 3 0xdb03d80245fd0a2c37740))) (.node 580513459 (.node 575949481 (.leaf 2 0x14f507925fc0) (.leaf 3 0x24a895450ba9985961c06540)) (.node 580532191 (.leaf 3 0x4366e5970d922d8c380c6af40) (.leaf 3 0x408d01ea240048c8e3894055c0)))))) (.node 603978429 (.node 593163579 (.node 585103641 (.node 585096189 (.node 585004033 (.leaf 2 0x492ad9c3180) (.leaf 3 0x288c18d12a288fb54c0)) (.node 585101949 (.leaf 2 0x5390bc86aec0) (.leaf 3 0x11c288322e544e00))) (.node 588593311 (.node 585104633 (.leaf 2 0x1e1a266e80) (.leaf 3 0xaa47d0b4465d051c0)) (.node 593078401 (.leaf 3 0xd52207186b1a0b9448c80) (.leaf 3 0x40be1a2be760089c0)))) (.node 599185619 (.node 597802481 (.node 593186333 (.leaf 2 0x141e0774540) (.leaf 3 0x16ae08e32d563fd88000)) (.node 597866403 (.leaf 3 0x266acd311219a9c2840) (.leaf 3 0x5e8d521c3d279638a840))) (.node 603902587 (.node 599260413 (.leaf 2 0x12456c8980) (.leaf 3 0x360012eb811476700)) (.node 603971551 (.leaf 3 0x148db800588c2192540) (.leaf 3 0x24e100af86380))))) (.node 614723071 (.node 612297597 (.node 607576063 (.node 607501897 (.leaf 2 0xe3c4140) (.leaf 3 0x6c0136a97f806c8180)) (.node 612264711 (.leaf 3 0x19f560883468651045da24fc0) (.leaf 3 0xcd1b871c13f1436540))) (.node 612330881 (.node 612309121 (.leaf 2 0x9ba57d9607180) (.leaf 3 0x3a224ca3a4c91c8e35600)) (.node 614536183 (.leaf 3 0x3551bdcd1517f174c8080) (.leaf 3 0x7c50c45827f48980)))) (.node 617130109 (.node 617077121 (.node 617004669 (.leaf 2 0x149804a34540) (.leaf 3 0xa1a34684910b5600)) (.node 617086303 (.leaf 3 0x12712852027c7240) (.leaf 3 0x5579100206a96f3c4380))) (.node 622776863 (.node 617151343 (.leaf 2 0x1aa23b01f26c0) (.leaf 3 0x6dc143204340)) (.node 624452251 (.leaf 3 0x85356e6c49d9d959c8000) (.leaf 3 0xad5a8ca86b46015b5540)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab11 : GoodC 627721663 := ⟨(.node 805254141 (.node 715778731 (.node 656928871 (.node 646969541 (.node 642949057 (.node 642828091 (.node 641393257 (.leaf 2 0x437c04057c0) (.leaf 3 0xd1c53a0e5415448508140)) (.node 642895361 (.leaf 2 0x99c87180) (.leaf 3 0xabce1e38f37e3b3600))) (.node 645547649 (.node 642957247 (.leaf 2 0x5f0f2440) (.leaf 3 0x13b1f92cead803980)) (.node 646459783 (.leaf 3 0x51e8d8a008b149746c0) (.leaf 3 0x35b20e052f209b45c0)))) (.node 647979489 (.node 647932673 (.node 647884931 (.leaf 2 0x1a0e20a000) (.leaf 3 0x73f07073187080)) (.node 647940143 (.leaf 3 0x57420604850593f0940d754c0) (.leaf 3 0xc2147b6fa07280))) (.node 648068881 (.node 648015023 (.leaf 2 0x1b2a5d23a56ad00) (.leaf 3 0x3cc3a9d6182bcaf00)) (.node 653051703 (.leaf 3 0x2284871744d8a35480) (.leaf 3 0x3a2b5f61e378406ead40))))) (.node 688802011 (.node 667313533 (.node 656954989 (.node 656944609 (.leaf 2 0x3bbf8e35780) (.leaf 3 0x125106470f83240)) (.node 662153113 (.leaf 3 0x2d671001a7a94b81a4dc0) (.leaf 3 0x286c889c5f9cbb4580))) (.node 683518053 (.node 667385841 (.leaf 2 0x1f07b5580) (.leaf 3 0x3417a40d623bea7dacc040)) (.node 688749701 (.leaf 3 0x408204357a8306040) (.leaf 3 0x30be4056086840)))) (.node 693415843 (.node 688889423 (.node 688831361 (.leaf 2 0x3d506040) (.leaf 3 0x11008655477c70c0)) (.node 693327829 (.leaf 3 0xd11187681b277f0ff55c0) (.leaf 3 0x34655009105d43080))) (.node 698716873 (.node 698567329 (.leaf 2 0x29110b8ba40) (.leaf 3 0x6850693bed1125440)) (.node 698870443 (.leaf 3 0x5cb10372587940) (.leaf 3 0x92f0616b4286200)))))) (.node 780040847 (.node 736320631 (.node 733330771 (.node 721418869 (.node 715995023 (.leaf 2 0x8cd7252780) (.leaf 3 0xafb2b64016d5ea165e4b8c0)) (.node 733315091 (.leaf 2 0x53da901a310a36663c0) (.leaf 3 0x53a16b1906040))) (.node 733363913 (.node 733333323 (.leaf 2 0x7551509ce4d80) (.leaf 3 0x398734e20368d40)) (.node 734404873 (.leaf 3 0x11c69ba61230835c6840) (.leaf 3 0x17b7c7a99989228a000)))) (.node 774041123 (.node 739072951 (.node 737498299 (.leaf 2 0x5b8844a080) (.leaf 3 0x1d4fd4a491253b8a180)) (.node 773947271 (.leaf 3 0x6234597200407900) (.leaf 3 0x335673420c04e08000))) (.node 777912449 (.node 777018103 (.leaf 2 0x2d56bb86280) (.leaf 3 0x6fd0385da708980)) (.node 780003901 (.leaf 3 0x57e07943559fec09040) (.leaf 3 0x17080f41690e05440))))) (.node 798916233 (.node 786157441 (.node 780137363 (.node 780060289 (.leaf 2 0x5d106200) (.leaf 3 0x2819488e91354c0)) (.node 780140541 (.leaf 3 0x125a5c574097672be84f5e8f80) (.leaf 3 0xf5560816c2fe170911d5f40))) (.node 790844113 (.node 786235053 (.leaf 2 0x5a30212480) (.leaf 3 0x6ab4420266d64334540)) (.node 797069023 (.leaf 3 0x22ee231e194d08080) (.leaf 3 0xaff29443a3366b48a840)))) (.node 802521571 (.node 799014911 (.node 798917341 (.leaf 2 0x6a1bafc402a2879be40) (.leaf 3 0x4fef052dced9105c0)) (.node 802224127 (.leaf 3 0x384c4f2a1fe762560c76673c0) (.leaf 3 0x31aa880d97e0308180))) (.node 805126151 (.node 802683397 (.leaf 2 0x356c7bf8934540) (.leaf 3 0xee08d3ccdf89a00)) (.node 805213183 (.leaf 3 0xdd31e1ff900d94ff48080) (.leaf 3 0xe45a1e2a96887a80))))))) (.node 870710783 (.node 830486401 (.node 811596017 (.node 811408133 (.node 805300007 (.node 805256807 (.leaf 2 0x42e6d91018124d80) (.leaf 3 0x34ce9af8401710c75680)) (.node 805304831 (.leaf 2 0x53e610766c0) (.leaf 3 0x54c689a472290675667c0))) (.node 811494363 (.node 811449021 (.leaf 2 0x230d08200) (.leaf 3 0x249ac30c7daab0088f249d00)) (.node 811586773 (.leaf 3 0x12fc0c2a085a40) (.leaf 3 0x587a5503307140)))) (.node 822686581 (.node 816352951 (.node 811596749 (.leaf 2 0xc0048c0) (.leaf 3 0xe8d286381059c0)) (.node 816441217 (.leaf 3 0x69b8c71cc3225ba4fc0) (.leaf 3 0x1241f0bc25f564dec32c0))) (.node 822820861 (.node 822720421 (.leaf 2 0x9bc30fb55c0) (.leaf 3 0x1b3b8131e57eb1c36580)) (.node 830438881 (.leaf 3 0x3668200bb1ffd205ba4fc0) (.leaf 3 0xc3b83901c19005500))))) (.node 862871881 (.node 843475289 (.node 836949121 (.node 836805413 (.leaf 2 0x1aa6f78702f2400) (.leaf 3 0x2c892091155c36a66d00)) (.node 837022393 (.leaf 3 0x7a28355dff9035540) (.leaf 3 0x8e00b728c5b40))) (.node 843564367 (.node 843500947 (.leaf 2 0x3551785080) (.leaf 3 0x92524238d54711880c0)) (.node 857070301 (.leaf 3 0x1905ab420ef84940) (.leaf 3 0x3549fbe20498c08180)))) (.node 867081913 (.node 863924223 (.node 863908229 (.leaf 2 0x4dd2ff2a248a00) (.leaf 3 0xc3823832946940)) (.node 863973373 (.leaf 3 0xe890730ec91b61dd080c0) (.leaf 3 0x8308e49a25ed498ab4600))) (.node 870666107 (.node 869279701 (.leaf 2 0x1a2f32708b4400) (.leaf 3 0x51040f05cda214ad2b24c0)) (.node 870708031 (.leaf 3 0x2ece5474784330df5640) (.leaf 3 0x191371f8813f3806180)))))) (.node 918439061 (.node 896763939 (.node 882881953 (.node 870775231 (.node 870760447 (.leaf 2 0xac7e10c5500) (.leaf 3 0x966ec20d0a6b1a365c0)) (.node 870776729 (.leaf 2 0xdf0cb6640) (.leaf 3 0x8aed2016f3860c180))) (.node 889816033 (.node 886512511 (.leaf 2 0xe4506840) (.leaf 3 0xafb83a58d27908840)) (.node 889842479 (.leaf 3 0x413e0f5331c29c0) (.leaf 3 0xeab523f9cbe6b5b05800)))) (.node 911376383 (.node 911327223 (.node 896799557 (.leaf 2 0x1383800) (.leaf 3 0x8432236aa5b20e6633480)) (.node 911370281 (.leaf 3 0x1142c60f701e0784e8d80) (.leaf 3 0x905a1431b9613b538b01f3653c0))) (.node 915450733 (.node 914931961 (.leaf 2 0x14f237fc2c9e6ec0) (.leaf 3 0x3561e80db5555e3c9018164e4fc0)) (.node 918391427 (.leaf 3 0x3658470749256024a180) (.leaf 3 0x15042fa34afc6f4540))))) (.node 925728759 (.node 925559043 (.node 918468699 (.node 918454269 (.leaf 2 0x3ad06880) (.leaf 3 0x3cd8c2ad21b063565bc0)) (.node 918550531 (.leaf 3 0x6b444aac56d48840) (.leaf 3 0x668d49070b829d9f121325c0))) (.node 925691783 (.node 925629693 (.leaf 2 0xc1f948880) (.leaf 3 0x267e35a2452110755c0)) (.node 925695741 (.leaf 3 0x16621e0cd195f021c0) (.leaf 3 0x345371470456a3d164e40)))) (.node 954660097 (.node 941648777 (.node 941438609 (.leaf 2 0x103e844c040) (.leaf 3 0x1a139119295da08880)) (.node 941653631 (.leaf 3 0x122c599d0504e8d40) (.leaf 3 0x5932bb6ca17029da34b840))) (.node 964422887 (.node 958228879 (.leaf 2 0x812648880) (.leaf 3 0x20f9242c1dd30f2c2400)) (.node 964435937 (.leaf 3 0x1736afcc6daad5686880) (.leaf 3 0x4d4ecca1685f56c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab12 : GoodC 971807621 := ⟨(.node 1198253957 (.node 1048309599 (.node 993190207 (.node 984214177 (.node 972028613 (.node 971943041 (.node 971905631 (.leaf 2 0x15a748000) (.leaf 3 0x66c9c130a18727b483a40)) (.node 972027789 (.leaf 2 0x691448880) (.leaf 3 0xecb0102584880))) (.node 977756671 (.node 972029931 (.leaf 2 0x1d969074cece40) (.leaf 3 0xc2081ee5bab397b5600)) (.node 977793463 (.leaf 3 0xe9a91e6207086af00) (.leaf 3 0x13f0e603d48180)))) (.node 988179391 (.node 985522849 (.node 984334333 (.leaf 2 0xc33ba62c8980) (.leaf 3 0x107c68d929e14704a980)) (.node 988056649 (.leaf 3 0x2f8514f5fc6080) (.leaf 3 0xdf10441c2800))) (.node 993122189 (.node 992985089 (.leaf 2 0x8b3712b2440) (.leaf 3 0x3a24fc718d921f67489c0)) (.node 993154269 (.leaf 3 0xb4b8f89d1c9745940) (.leaf 3 0x177c4682af82d1f2440))))) (.node 1040123811 (.node 1039786243 (.node 1032053053 (.node 1031931007 (.leaf 2 0x149e0000d380) (.leaf 3 0x2807933b88089c0)) (.node 1039010977 (.leaf 3 0x1a9f1685c493fcc86340) (.leaf 3 0x36e3e84d5cf848940))) (.node 1039989407 (.node 1039794337 (.leaf 2 0x3f1e304fc0) (.leaf 3 0x4af7702409c0c08980)) (.node 1040006047 (.leaf 3 0x26cf1f41a62b46040) (.leaf 3 0x1251aa19766f01811356c0)))) (.node 1043996671 (.node 1043602657 (.node 1042582859 (.leaf 2 0x1364afd84640164c40) (.leaf 3 0x5248080320ac9080)) (.node 1043869231 (.leaf 3 0x1a28d48c8b44149f09140) (.leaf 3 0x4bd9844d56744000))) (.node 1048122367 (.node 1048055863 (.leaf 2 0x17a07090c0) (.leaf 3 0xdd411c18e988180)) (.node 1048199167 (.leaf 3 0xb928100f88a35580) (.leaf 3 0x9d90b2d0212336740)))))) (.node 1124748979 (.node 1077538321 (.node 1073545181 (.node 1048313813 (.node 1048312523 (.leaf 2 0x71846140) (.leaf 3 0x6aa6620db4283500)) (.node 1073475713 (.leaf 2 0x9ff99a9909eae40) (.leaf 3 0x7b32aa8c03fdf1083488d40))) (.node 1073676287 (.node 1073674687 (.leaf 2 0x49ec0488000) (.leaf 3 0x11b0c116ea95f00735780)) (.node 1076486123 (.leaf 3 0x6128a13db273ef7021eaeaf40) (.leaf 3 0xa55b0e182ffff0a000)))) (.node 1101380519 (.node 1081932031 (.node 1077927647 (.leaf 2 0x5b303dc6940) (.leaf 3 0xc7ba2e588a41ecaac0)) (.node 1082128351 (.leaf 3 0xe8d93fa406ccadac79c0) (.leaf 3 0x10fd0b065ec98f01533565fc0))) (.node 1115821969 (.node 1108601463 (.leaf 2 0x68adc42b8bac0) (.leaf 3 0x16c21913c105840)) (.node 1124549449 (.leaf 3 0x16fa6912cf9c7b408d00) (.leaf 3 0x92a42daa69a488800))))) (.node 1177068511 (.node 1161061677 (.node 1151959723 (.node 1151711863 (.leaf 2 0x4983146180) (.leaf 3 0x12a121eb439d24b65c0)) (.node 1160879441 (.leaf 3 0x10ad871ae860e9dc6b40) (.leaf 3 0x14530d9b347c23b3480))) (.node 1169996493 (.node 1161064607 (.leaf 2 0x14d8a55540) (.leaf 3 0x7bd9b017929171c4ac4400)) (.node 1170203807 (.leaf 3 0x10aca2cdf6a08696430c0) (.leaf 3 0x282c30ecbb43c45c0)))) (.node 1186454473 (.node 1186155319 (.node 1185140863 (.leaf 2 0x4945768804600) (.leaf 3 0xc94f1eba7108a180)) (.node 1186198669 (.leaf 3 0x92c1f038840e5ba53c0) (.leaf 3 0xcd07d5e4415a3675148000))) (.node 1195603691 (.node 1186461481 (.leaf 2 0x10668f8470db5580) (.leaf 3 0x85b86b30b1706080)) (.node 1195730911 (.leaf 3 0x9090835079c0) (.leaf 3 0x4aa18de21616c85880))))))) (.node 1290984823 (.node 1227680767 (.node 1224460667 (.node 1198519701 (.node 1198374921 (.node 1198369203 (.leaf 2 0xa36048840) (.leaf 3 0x9b8167666009b5500)) (.node 1198376063 (.leaf 2 0x8885980) (.leaf 3 0x1a2cca86982f909140))) (.node 1207810941 (.node 1198520831 (.leaf 2 0x37e0ab5580) (.leaf 3 0x244f2444319811875780)) (.node 1207956031 (.leaf 3 0x24e593bae01ad1040252540) (.leaf 3 0x366f01dc91aa689c5c5fc0)))) (.node 1224595839 (.node 1224530949 (.node 1224512503 (.leaf 2 0x11046800) (.leaf 3 0x665f830df5687247380)) (.node 1224595451 (.leaf 3 0x48dcdc5e68b58e424c2af80) (.leaf 3 0x14304b56c084900))) (.node 1224645501 (.node 1224613121 (.leaf 2 0x39e022a418493c40) (.leaf 3 0x82b91f251c447180)) (.node 1224734359 (.leaf 3 0x22208e9241c068da4e00) (.leaf 3 0x118e864b09f903b00))))) (.node 1250978569 (.node 1234266991 (.node 1229520823 (.node 1227876161 (.leaf 2 0x136fb12354c0) (.leaf 3 0x1251d21c4cc44144a980)) (.node 1234231293 (.leaf 3 0x1caa2cd591bd9117b5600) (.leaf 3 0x6370a361f87b40))) (.node 1245635301 (.node 1245631367 (.leaf 2 0x249c82010b7657c0) (.leaf 3 0x2043744b711876580)) (.node 1248684553 (.leaf 3 0x105ea226aa32bc7840) (.leaf 3 0xa4c2088eb61c9080)))) (.node 1282920523 (.node 1255518809 (.node 1255243267 (.leaf 2 0x395549a1056164d40) (.leaf 3 0x4964137243ff1c8040)) (.node 1255538047 (.leaf 3 0x3b346a0cf55e0907180) (.leaf 3 0x9283c28a56a9d1835540))) (.node 1285816989 (.node 1285679063 (.leaf 2 0x74452aff8b34480) (.leaf 3 0x24c4da3221bab390775540)) (.node 1287567863 (.leaf 3 0x1661f3b578c6788ac0) (.leaf 3 0xc5ba8480cd7c0a940)))))) (.node 1313909917 (.node 1296023551 (.node 1295802623 (.node 1292566783 (.node 1291182103 (.leaf 2 0x66abd491b5540) (.leaf 3 0xa124e89abd0a9ab0f046840)) (.node 1294200703 (.leaf 2 0x45b0e4a980) (.leaf 3 0x82bd10053572f4d20aa40))) (.node 1295876783 (.node 1295822849 (.leaf 2 0x86d47940) (.leaf 3 0x5aa4fe689033aba920c8140)) (.node 1295880491 (.leaf 3 0x279b59872bac3053c0) (.leaf 3 0x1d13b2288048363e3540)))) (.node 1306103781 (.node 1296128413 (.node 1296032767 (.leaf 2 0x68a4161a1ba6bc0) (.leaf 3 0x5dd39f2c17249fac81a1ba73c0)) (.node 1306033023 (.leaf 3 0x5892844a55fef98f568f40) (.leaf 3 0x1d104866b802134c0))) (.node 1306160819 (.node 1306143823 (.leaf 2 0x2d561091d25c0) (.leaf 3 0x4810596e9c734580)) (.node 1313831581 (.leaf 3 0x75540ca2906900) (.leaf 3 0x661b2012d5c0345a00))))) (.node 1377779709 (.node 1334771681 (.node 1324192801 (.node 1324065751 (.leaf 2 0x365b83100) (.leaf 3 0xb9871b3704448940)) (.node 1334527277 (.leaf 3 0x432e322365a6a87180) (.leaf 3 0x66881b292153d47f4440))) (.node 1367036103 (.node 1366990269 (.leaf 2 0x89267d4fa5cc8c0) (.leaf 3 0xb5510242041d14b65c0)) (.node 1377513231 (.leaf 3 0x1a06d2e743c5495e120c7840) (.leaf 3 0x14fc408e6aa3dc1275500)))) (.node 1397581153 (.node 1386655741 (.node 1377827039 (.leaf 2 0xd10dae8f8812d5ec0) (.leaf 3 0x34c16aaa003880)) (.node 1396166143 (.leaf 3 0x1aa8a546cd9a4d57246a9c9dc0) (.leaf 3 0x10ab948810f2095b5500))) (.node 1397749099 (.node 1397610073 (.leaf 2 0x7352c7b4400) (.leaf 3 0x54185c9c09fe25b6700)) (.node 1431388171 (.leaf 3 0x280024d4d15431c0) (.leaf 3 0x853578a18d594a902406096ae53c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab13 : GoodC 1431990191 := ⟨(.node 1727947649 (.node 1610409967 (.node 1560100513 (.node 1478276791 (.node 1470484333 (.node 1442829181 (.node 1442396833 (.leaf 2 0x6e4107900) (.leaf 3 0x5a86090ad1f57a68934580)) (.node 1466661323 (.leaf 2 0x76a68d86453c0) (.leaf 3 0x30593a7e23335b685040))) (.node 1478136161 (.node 1475744113 (.leaf 2 0x345581d00b000) (.leaf 3 0xc6928f01041216db24fc0)) (.node 1478183423 (.leaf 3 0xad1d902f78a75500) (.leaf 3 0xafc5099ac8c4874580)))) (.node 1554606211 (.node 1547894783 (.node 1478293247 (.leaf 2 0xa946a0171f24c0) (.leaf 3 0x49aafdc85ab012985136d155d5f00)) (.node 1548082121 (.leaf 3 0x35523387214084942e6d00) (.leaf 3 0x3aad060699f418765c0))) (.node 1559987703 (.node 1557991499 (.leaf 2 0x1a2d12e40a900) (.leaf 3 0x66b1bfe413b6f74a940)) (.node 1560066051 (.leaf 3 0xbd1cf580e68889547840) (.leaf 3 0x6d0c632aa45e1f36640))))) (.node 1594247167 (.node 1572298751 (.node 1560278063 (.node 1560271871 (.leaf 2 0x3ab4750c8880) (.leaf 3 0x125e6e2ce32c6c5a365fc0)) (.node 1572118399 (.leaf 3 0xd9f00b48205900) (.leaf 3 0x3d525225f46c8100))) (.node 1581685813 (.node 1572461367 (.leaf 2 0x7e047080) (.leaf 3 0x4e1415a33fac6080)) (.node 1594150489 (.leaf 3 0x982c9cc6b181785ee8c000) (.leaf 3 0x48438f20bc82336700)))) (.node 1604440111 (.node 1597832339 (.node 1594301239 (.leaf 2 0xa74008100) (.leaf 3 0x2eb5124b08470734440)) (.node 1598017251 (.leaf 3 0x124dc551886cddf839c0) (.leaf 3 0xb5634d1890d9a75d62171548d80))) (.node 1605172357 (.node 1604452351 (.leaf 2 0x5b20d0400) (.leaf 3 0x1152a480fdbdc49140)) (.node 1610246161 (.leaf 3 0x1f8249419f78c5240a6ad40) (.leaf 3 0xb54aff3002271fdc8000)))))) (.node 1673616409 (.node 1622948357 (.node 1610600421 (.node 1610506047 (.node 1610432641 (.leaf 2 0x32d1b3ff0206b40) (.leaf 3 0xcd622f4866b7c087a80)) (.node 1610506749 (.leaf 2 0x19a2b0e66600) (.leaf 3 0xd7b3432287f0b15500))) (.node 1622878723 (.node 1610845207 (.leaf 2 0x106a86daa4fc0) (.leaf 3 0x573caf2c085a62424c0)) (.node 1622898041 (.leaf 3 0x493102034c3646880) (.leaf 3 0x929ac21e34a46140)))) (.node 1632882469 (.node 1623182877 (.node 1622997407 (.leaf 2 0x8d54f948100) (.leaf 3 0x24c2f39cc7100cc090c0)) (.node 1632707809 (.leaf 3 0x355dbf1812d01c2400) (.leaf 3 0x116e93085ab15a3c890f2657c0))) (.node 1645736893 (.node 1645334263 (.leaf 2 0x5b57040f25c0) (.leaf 3 0x1b39d914486afd888c0)) (.node 1660876807 (.leaf 3 0x5ca32d4c02dabb8306180) (.leaf 3 0x346f9f4c09fce41b2500))))) (.node 1714422271 (.node 1686821833 (.node 1674038503 (.node 1673744953 (.leaf 2 0x8d4c7da446c9c9dc0) (.leaf 3 0x19f3a3c4d4388940)) (.node 1674051553 (.leaf 3 0x4cf865ab50486900) (.leaf 3 0x241748c9182748cc280))) (.node 1687125981 (.node 1686971389 (.leaf 2 0x1a2fc5a08940) (.leaf 3 0xc5b79101af22324c0)) (.node 1687129391 (.leaf 3 0x460168b103cdf0401736780) (.leaf 3 0x158233573890366d80)))) (.node 1727855567 (.node 1727811251 (.node 1714552831 (.leaf 2 0x57f2ba110936663c0) (.leaf 3 0xcd1ca73454caafd7189253c0)) (.node 1727816583 (.leaf 3 0xdd5c802046b06a40) (.leaf 3 0xd4cc3ad5d11e8f95500))) (.node 1727934583 (.node 1727908993 (.leaf 2 0x194647280) (.leaf 3 0x29823890fc6b80)) (.node 1727947141 (.leaf 3 0x582b358e4470c0) (.leaf 3 0x8a18d484b4540))))))) (.node 1909320163 (.node 1827305617 (.node 1779477123 (.node 1741230347 (.node 1732461013 (.node 1728049849 (.leaf 2 0x9028c0) (.leaf 3 0x23bb9260a8f4ad61683257c0)) (.node 1734164023 (.leaf 2 0x13ec1ca940) (.leaf 3 0x2a0ff9228622e4bb00))) (.node 1741545383 (.node 1741500001 (.leaf 2 0x8ead9d5e890c0) (.leaf 3 0x1d123088f3a32c7b4580)) (.node 1765728721 (.leaf 3 0xa63c480db2b60c9c0) (.leaf 3 0x16578d05e14d5ba3b121605440)))) (.node 1822431971 (.node 1779688607 (.node 1779604097 (.leaf 2 0xcd02074473440) (.leaf 3 0xd1e310784c88405cdd80)) (.node 1793527847 (.leaf 3 0xd52020405cdd6c60d75480) (.leaf 3 0x124dffa3c96fce8ccf4440))) (.node 1822654461 (.node 1822520993 (.leaf 2 0x63ff08840) (.leaf 3 0x1333f88e6ad5c07900)) (.node 1822728191 (.leaf 3 0xa89d105fb18781a4e40) (.leaf 3 0x19aa50c3a0c36657f5dc7300))))) (.node 1851259383 (.node 1836806143 (.node 1832320951 (.node 1830066223 (.leaf 2 0x917384b02c365c0) (.leaf 3 0x87c9c26761430a080)) (.node 1836674969 (.leaf 3 0x159c59aae049a92f2500) (.leaf 3 0x4edd122965c8f8774580))) (.node 1837101061 (.node 1836927111 (.leaf 2 0x6a4f089c0) (.leaf 3 0x570c6a90ed091c0)) (.node 1851137763 (.leaf 3 0xcc0d220a896e4c0c0) (.leaf 3 0x94211f5508983f3440)))) (.node 1851457463 (.node 1851383799 (.node 1851358697 (.leaf 2 0x27466ac108d4600) (.leaf 3 0x334cf603c853069c0)) (.node 1851401471 (.leaf 3 0x64116765e600d05e8dc0) (.leaf 3 0xa6c1839a9c8000))) (.node 1883164989 (.node 1868486343 (.leaf 2 0x3c2800) (.leaf 3 0x2d5534f1c1bd9ab8c1c0)) (.node 1906667143 (.leaf 3 0x3c234884174580) (.leaf 3 0x4aa0e68c99063df4b0c0)))))) (.node 1986246953 (.node 1944057431 (.node 1943616121 (.node 1928862791 (.node 1924164733 (.leaf 2 0x344c317c9040) (.leaf 3 0x121df1148c44b4b840)) (.node 1928871933 (.leaf 2 0x966c45ec71c0) (.leaf 3 0x62f92058ecb4c8879c0))) (.node 1943863293 (.node 1943811461 (.leaf 2 0xa19fc8880) (.leaf 3 0x881c62f2e3037350dc5140)) (.node 1944054033 (.leaf 3 0xb5d0e126271295580) (.leaf 3 0x15d7184322534c0)))) (.node 1970840449 (.node 1955652553 (.node 1955512903 (.leaf 2 0x3142333580) (.leaf 3 0x6cb27642251ee08380)) (.node 1970811937 (.leaf 3 0xd19cd926cc0486c7100) (.leaf 3 0xeab25c4781405180))) (.node 1971051391 (.node 1970861819 (.leaf 2 0x4927e47e39a24fc0) (.leaf 3 0x196cca78d6e40502f44c0)) (.node 1978639669 (.leaf 3 0x2e75fd0bad9a86036164d00) (.leaf 3 0x24b780192e89e064a4bb4500))))) (.node 2080244739 (.node 2079453283 (.node 2064105853 (.node 1986308903 (.leaf 2 0x13c1b3440) (.leaf 3 0x271d89235609f4e766c266d00)) (.node 2064117919 (.leaf 3 0x2be1dda8c6900) (.leaf 3 0x67e044556cd5030806037740))) (.node 2079983603 (.node 2079833983 (.leaf 2 0x89fb899c0) (.leaf 3 0x5bf9204408e5b263c0)) (.node 2080225837 (.leaf 3 0x1238d3008c971d1c8140) (.leaf 3 0xe4c871aa4ea46980)))) (.node 2096150619 (.node 2086942243 (.node 2080358881 (.leaf 2 0x5535cc60c0) (.leaf 3 0x9104603117b54dfe7f1b06b5657c0)) (.node 2087831521 (.leaf 3 0x1a233ff1ed1273dc0a180) (.leaf 3 0x57feb13211fc9205580))) (.node 2096243679 (.node 2096224771 (.leaf 2 0x475a08100) (.leaf 3 0x8689410d87b44c0)) (.node 2096563201 (.leaf 3 0x75539c491689c9d4f820934540) (.leaf 3 0xb66f64180bd1a3c004053c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab14 : GoodC 2096619069 := ⟨(.node 2504670409 (.node 2372513797 (.node 2249092609 (.node 2155072531 (.node 2147074051 (.node 2130702241 (.node 2096627669 (.leaf 2 0x27b08d45e8d80) (.leaf 3 0x4fc07b0c0d02e6dd4374580)) (.node 2146953923 (.leaf 2 0x9320c269ba5bc0) (.leaf 3 0x2c99a4f040d6186f4500))) (.node 2147336193 (.node 2147090321 (.leaf 2 0x1d540071d2780) (.leaf 3 0x35ab2be7b108dabb80e08940)) (.node 2147477503 (.leaf 3 0x18ad1bc59aa4ff5ec7280) (.leaf 3 0x12fdc625c87e000dd327bc0)))) (.node 2164194271 (.node 2158623349 (.node 2155600897 (.leaf 2 0x24e847bc9a80) (.leaf 3 0x8bffea586cbf1e0222580)) (.node 2163867583 (.leaf 3 0xc6f8312e6aaa145840) (.leaf 3 0x1d5a044ab6bf3230668ec0))) (.node 2199999969 (.node 2164254671 (.leaf 2 0xcd2df0e810924fc0) (.leaf 3 0xaac07d8271a57205a40)) (.node 2231927083 (.leaf 3 0x52846f74a3a983033fba332400) (.leaf 3 0x49074146ac3e85840))))) (.node 2322134929 (.node 2321649151 (.node 2249496121 (.node 2249285209 (.leaf 2 0x367165f892584e40) (.leaf 3 0x41b3733622438df88100)) (.node 2249506429 (.leaf 3 0x1afa0c0556900d0480) (.leaf 3 0xd048c64f990f1a0568e00))) (.node 2322067123 (.node 2321787709 (.leaf 2 0x23ab6914e4e40) (.leaf 3 0x744fe42d55b25224b6600)) (.node 2322123369 (.leaf 3 0x1a3ca1887932fe2446b40) (.leaf 3 0x99238ece8245e8d40)))) (.node 2340412119 (.node 2339993087 (.node 2325076297 (.leaf 2 0x1cc0584500) (.leaf 3 0x2df22e0600cc0f37098c0)) (.node 2340403343 (.leaf 3 0x16ba24695373488080) (.leaf 3 0x40f8706b8975500))) (.node 2354382847 (.node 2340421477 (.leaf 2 0x3d553186040) (.leaf 3 0x346694f97305244040)) (.node 2372211791 (.leaf 3 0xd510d5512648f7069c0) (.leaf 3 0x1670901b318d1c8800)))))) (.node 2430318409 (.node 2397037751 (.node 2391380671 (.node 2372922889 (.node 2372890111 (.leaf 2 0x57c96f891c0) (.leaf 3 0xa20755a7079c0)) (.node 2381327713 (.leaf 2 0xe6c712f2a4ae00) (.leaf 3 0x30d51c1327d00c000))) (.node 2396749461 (.node 2396654591 (.leaf 2 0x176693459135540) (.leaf 3 0x26889bcbc3e41a7421075500)) (.node 2396913151 (.leaf 3 0x117fd2444046100) (.leaf 3 0x74563383c705048940)))) (.node 2415621881 (.node 2397044733 (.node 2397041561 (.leaf 2 0xf50f37a2d460c0) (.leaf 3 0xe8b51130b276918c756c0)) (.node 2415610111 (.leaf 3 0x303f87daaa33700cc9ae6f00) (.leaf 3 0x4004346cadfc5940))) (.node 2415914493 (.node 2415900633 (.leaf 2 0x24887cf898c0) (.leaf 3 0x217a37e18b32e80e95640)) (.node 2430187411 (.leaf 3 0x19aec1d4c32af011676740) (.leaf 3 0x924fe05490a878c0))))) (.node 2458891261 (.node 2449236613 (.node 2449058853 (.node 2449008643 (.leaf 2 0x31e3728b0c8c0) (.leaf 3 0x6af68f077f687300)) (.node 2449165183 (.leaf 3 0x1d16fc24d572e060c0) (.leaf 3 0x48b28f2ce0079c0))) (.node 2455489697 (.node 2449299639 (.leaf 2 0x4a8e880c0) (.leaf 3 0x1263f7b11166d5dcc3f246d1e40)) (.node 2458135423 (.leaf 3 0x257fe0c9288b680b100) (.leaf 3 0x68b50202211135804a200)))) (.node 2468605303 (.node 2468018687 (.node 2462058217 (.leaf 2 0x405749100) (.leaf 3 0x18182bbf288980)) (.node 2468343103 (.leaf 3 0x184a2490199dc9200) (.leaf 3 0x5655422e0206300))) (.node 2491316643 (.node 2468609683 (.leaf 2 0x348c58c0) (.leaf 3 0x54284086aeca44900)) (.node 2491447773 (.leaf 3 0x144903991128587840) (.leaf 3 0x42321c2c240b868c472ad00))))))) (.node 2795159659 (.node 2591817727 (.node 2571502223 (.node 2511065471 (.node 2510927147 (.node 2510617481 (.leaf 2 0x2313dacb840) (.leaf 3 0x19aac6b04a15a36b941c765c0)) (.node 2510974337 (.leaf 2 0x48995a47900) (.leaf 3 0x335602c3e25448efdff1075500))) (.node 2511077273 (.node 2511071229 (.leaf 2 0x2d585900) (.leaf 3 0xd7b199137146100)) (.node 2530694653 (.leaf 3 0x3a179041c9e456a0a8c9c0) (.leaf 3 0x12c0f9cb98286598d100)))) (.node 2585329561 (.node 2571796609 (.node 2571581443 (.leaf 2 0x1b3208e489c0) (.leaf 3 0x92ba5f9055cde9a7e406fc0)) (.node 2583169033 (.leaf 3 0x730b60b02c99c903fcb900) (.leaf 3 0x10bc6922874ec9b44c0))) (.node 2591553689 (.node 2588404919 (.leaf 2 0x635f332c124c40) (.leaf 3 0x2ce6081de3194b340)) (.node 2591659409 (.leaf 3 0x783e644e7006a00) (.leaf 3 0x7aab84038ab8fc8900))))) (.node 2733961361 (.node 2612318103 (.node 2592277993 (.node 2591921621 (.leaf 2 0x5556445bc0) (.leaf 3 0x36cee67c79aadd4148840)) (.node 2612215807 (.leaf 3 0x335d033a4cc51db60ca40) (.leaf 3 0x2c2ba22d1140460c0))) (.node 2648601469 (.node 2627793967 (.leaf 2 0x13980d75580) (.leaf 3 0x3a20062a48164e4ea6a41935480)) (.node 2733832733 (.leaf 3 0x3443a22140d3aa87c30c8c900) (.leaf 3 0x12331843e14f6740)))) (.node 2773311487 (.node 2755207463 (.node 2734031541 (.leaf 2 0x120b13d50f75500) (.leaf 3 0x484fbc973b31428c0)) (.node 2755505633 (.leaf 3 0x184763b35474b491c0) (.leaf 3 0xb5583b816993b2d46f90754c0))) (.node 2773662601 (.node 2773620013 (.leaf 2 0x6a92b61b36740) (.leaf 3 0x10a3665ffff8d48f55a87a00)) (.node 2794979203 (.leaf 3 0x54e1c4da2439e1a0ca80) (.leaf 3 0x28a0db561436c924400)))))) (.node 3104297023 (.node 2933488163 (.node 2885156863 (.node 2862612469 (.node 2795492221 (.leaf 2 0x61d5d89840) (.leaf 3 0x18d5e0112850c6a0ae40)) (.node 2863131307 (.leaf 2 0x10a6ae0d598934400) (.leaf 3 0x293fec099b578d42c4fc0))) (.node 2933322719 (.node 2933178411 (.leaf 2 0x16e9afea7593a5740) (.leaf 3 0x2ad8208cba488c0)) (.node 2933334219 (.leaf 3 0x16142747e8088e25805940) (.leaf 3 0x3756d19288b2a8bbf90f5540)))) (.node 3096134011 (.node 2956553581 (.node 2956274303 (.leaf 2 0xb5bb05a673540) (.leaf 3 0x5040f22d139c8d2476600)) (.node 3095765949 (.leaf 3 0x5cd9af6d363276dc8fb5540) (.leaf 3 0x94c898db603e3a8c80))) (.node 3096170211 (.node 3096158781 (.leaf 2 0xff087100) (.leaf 3 0x147b1865d434964dc0)) (.node 3103502273 (.leaf 3 0x1666f711810de1c0aca293e00) (.leaf 3 0x52ab5b1606cdc33107900))))) (.node 3144597501 (.node 3119990691 (.node 3112423073 (.node 3108092929 (.leaf 2 0x1279800b140) (.leaf 3 0x1aa4d229036deac9940)) (.node 3119941641 (.leaf 3 0x3aa9601a2581419f0c579675580) (.leaf 3 0xd54d8a1c207c48040))) (.node 3120169313 (.node 3120035843 (.leaf 2 0x1ae61cb65c0) (.leaf 3 0x1a35c282c998fbc7840)) (.node 3120537983 (.leaf 3 0x16abb3c789faabc284e8d80) (.leaf 3 0x7e15ecd8cd07f4680)))) (.node 3188041981 (.node 3144940413 (.node 3144635993 (.leaf 2 0x1414a4cc0) (.leaf 3 0xcb91d6ab0c12c9f44c0)) (.node 3163538251 (.leaf 3 0x1a28fe6b263131b98673440) (.leaf 3 0x16aaa8829960242c47332480))) (.node 3195458051 (.node 3188492287 (.leaf 2 0x69354ab5930568d40) (.leaf 3 0x7c189127005900)) (.node 3195665947 (.leaf 3 0x8eaa244c7afc88c0) (.leaf 3 0xc8f32a9c994ccd5daab192740)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab15 : GoodC 3196050503 := ⟨(.node 3736905633 (.node 3455409313 (.node 3246385061 (.node 3221026931 (.node 3220627481 (.node 3209166847 (.node 3204441953 (.leaf 2 0x2ffffd0ba80) (.leaf 3 0x494e528240ef7572c76580)) (.node 3210135427 (.leaf 2 0x1a24ffdc224c164e40) (.leaf 3 0x1502002a5123c270f8a080))) (.node 3220852693 (.node 3220695041 (.leaf 2 0x69357fd48040) (.leaf 3 0x88d1bf87daad70048a00)) (.node 3221011711 (.leaf 3 0xdf02a15a39df588080) (.leaf 3 0x1d15804345207c7100)))) (.node 3245796093 (.node 3221200127 (.node 3221028737 (.leaf 2 0x11645900) (.leaf 3 0xc5e8f53940966bf83800)) (.node 3221702399 (.leaf 3 0x99817260b9b33e5801ef66c0) (.leaf 3 0x24ac91b49623e45c99c0))) (.node 3245976389 (.node 3245856769 (.leaf 2 0x9b05100) (.leaf 3 0x6ead0e22d25386840)) (.node 3246338047 (.leaf 3 0xcda33971368ca06f5500) (.leaf 3 0xc568ca7cbc306ab89035580))))) (.node 3347836033 (.node 3321703327 (.node 3265764937 (.node 3246391081 (.leaf 2 0x3503100) (.leaf 3 0x5527324d224a9865564d00)) (.node 3291283447 (.leaf 3 0x13b4682447ce0626453c0) (.leaf 3 0xe6890832b3be48340))) (.node 3347440543 (.node 3321946009 (.leaf 2 0x8568f302909080) (.leaf 3 0x1573c71aa70359f4c8c0)) (.node 3347691271 (.leaf 3 0x28b9648868988940) (.leaf 3 0xfbb6223e5f1d2440)))) (.node 3374246937 (.node 3348096751 (.node 3348089881 (.leaf 2 0xe6b520b6680) (.leaf 3 0xa09180cf8634540)) (.node 3374143589 (.leaf 3 0x1c54a09191ec4e3cb9c0) (.leaf 3 0x17401c722f8874480))) (.node 3428908927 (.node 3374257429 (.leaf 2 0x2746993c6900) (.leaf 3 0x6a0ad663072e7ca964d34640)) (.node 3429105661 (.leaf 3 0x23fe611ccd5a9a50400c6af40) (.leaf 3 0x241ad6163adcaf63236740)))))) (.node 3559010303 (.node 3482387647 (.node 3455879169 (.node 3455633297 (.node 3455473561 (.leaf 2 0x1ced8905b25bc0) (.leaf 3 0x16104774cda0f3e1235680)) (.node 3455763071 (.leaf 2 0x2f9ee4234c0) (.leaf 3 0x1350c3ca72388900))) (.node 3464921983 (.node 3455893801 (.leaf 2 0x7555d647076ad00) (.leaf 3 0x57d9ac4966adac5a00)) (.node 3469379521 (.leaf 3 0x19e9290b49258348140) (.leaf 3 0x1224596307f5f1d2540)))) (.node 3483101183 (.node 3482668857 (.node 3482404027 (.leaf 2 0x1aa53a86940) (.leaf 3 0x6811c1a5908100)) (.node 3482843123 (.leaf 3 0x4b9808952319175500) (.leaf 3 0x16d5c92044075be248254cdd00))) (.node 3531337401 (.node 3483106813 (.leaf 2 0x45685c4680) (.leaf 3 0xf09904b351b5a964d0c0)) (.node 3540848737 (.leaf 3 0x1f93102567e433440) (.leaf 3 0x1a26fc5848e241f90c900))))) (.node 3673564827 (.node 3645481123 (.node 3559391139 (.node 3559369843 (.leaf 2 0xbae909100) (.leaf 3 0xad84b4628f0db54c0)) (.node 3645308921 (.leaf 3 0x344d18f2406c682900) (.leaf 3 0x2d5db0fc8218249ec0e211755c0))) (.node 3664614089 (.node 3645505463 (.leaf 2 0xd163470f8334657c0) (.leaf 3 0x2ba18174120048633500)) (.node 3664641901 (.leaf 3 0x344c47180b479c7840) (.leaf 3 0x1b123fa281ef1e18b508e00)))) (.node 3674205607 (.node 3673789059 (.node 3673737219 (.leaf 2 0x55ae87900) (.leaf 3 0x9268a241059321b24c0)) (.node 3674051201 (.leaf 3 0xa6640712010c5096ae57c0) (.leaf 3 0x6b35608f550a28891c0))) (.node 3702767231 (.node 3702236099 (.leaf 2 0x350c2a0c940) (.leaf 3 0x1b30bec84a4c07ad89900)) (.node 3702782847 (.leaf 3 0x7551fc2f34e8d871c0) (.leaf 3 0xa33c1e458735600))))))) (.node 4177002217 (.node 3941699071 (.node 3887381401 (.node 3818926207 (.node 3766556427 (.node 3766406647 (.leaf 2 0x2a201a508b4540) (.leaf 3 0xc0049420935500)) (.node 3766603261 (.leaf 2 0x52eec8000) (.leaf 3 0x78a8454c814b3b6990540))) (.node 3857722409 (.node 3857353347 (.leaf 2 0x26054193325c0) (.leaf 3 0x3598c222604373480)) (.node 3857743871 (.leaf 3 0x14d635d597d060c0) (.leaf 3 0x68f0db866346a0e84b040)))) (.node 3888098303 (.node 3887630249 (.node 3887622933 (.leaf 2 0x2eb5f12b54c0) (.leaf 3 0x90202dab9338bb5500)) (.node 3887710207 (.leaf 3 0x210d8e24838c0) (.leaf 3 0x25468b6793f17df13046412324c0))) (.node 3911147983 (.node 3888119733 (.leaf 2 0x402b8f3588d00) (.leaf 3 0x120de48daacbb11d8cb00)) (.node 3941383267 (.leaf 3 0x490dc4340fc8f009000) (.leaf 3 0x249d40112207787880))))) (.node 4156023049 (.node 3972493803 (.node 3952187471 (.node 3942102781 (.leaf 2 0x5aa57ff89088668e4fc0) (.leaf 3 0x24cf0b0ad1d91387a00)) (.node 3957505273 (.leaf 3 0x5eaf50a1bc37d4b080) (.leaf 3 0x16a3183c949b4c180))) (.node 4127711551 (.node 3972515167 (.leaf 2 0x6644900) (.leaf 3 0xa2b5881b7d3c9280)) (.node 4128227329 (.leaf 3 0x2ac1e04d6cc3dc079c0) (.leaf 3 0x4ff7118a65c770d03253c0)))) (.node 4160217091 (.node 4159689091 (.node 4159168771 (.leaf 2 0x2401602d2580) (.leaf 3 0xfa77f2623ff8f0568e00)) (.node 4159971331 (.leaf 3 0xb03b713539d0e35500) (.leaf 3 0x46a000079833f91096ae80))) (.node 4160716831 (.node 4160479233 (.leaf 2 0x9c3de48146cec0) (.leaf 3 0x125a0d4e7e3135c0)) (.node 4175916671 (.leaf 3 0x1283cb530b675fe83c67c0) (.leaf 3 0x4fe3294370f07980)))))) (.node 4327729793 (.node 4294699691 (.node 4260632449 (.node 4193238783 (.node 4192813029 (.leaf 2 0x344f810fc312480) (.leaf 3 0xed71895aaab5208940)) (.node 4193247297 (.leaf 3 0xc738d3ac39c0) (.leaf 3 0x105c86849365d46000))) (.node 4294148101 (.node 4261379209 (.leaf 2 0x37d13c91c0) (.leaf 3 0xfc4f60991cf06ec821a4f80)) (.node 4294672257 (.leaf 3 0x53c1fe04d000e1e360564fc0) (.leaf 3 0x1265fc23f357e1c164dc0)))) (.node 4310938627 (.node 4309366051 (.node 4294704643 (.leaf 2 0x24d96d1a76640) (.leaf 3 0x15e7f62834023f8c200)) (.node 4310663047 (.leaf 3 0x601c6c948669ca24500) (.leaf 3 0x18071b6aea0987980))) (.node 4311744511 (.node 4310955007 (.leaf 2 0x3567bc52c0) (.leaf 3 0x24136f284e201252480)) (.node 4327473151 (.leaf 3 0x7c5264843f7f32f0a0ae40) (.leaf 3 0x7f87c8cf9e01235540))))) (.node 4498185217 (.node 4328513171 (.node 4327993343 (.node 4327817173 (.leaf 2 0x8953c8940) (.leaf 3 0x8158724df009100)) (.node 4328456191 (.leaf 3 0xc3a5ff8bc3eeceb1e049980) (.leaf 3 0x66d8021237d3c1e06b5663c0))) (.node 4434654689 (.node 4434392073 (.leaf 2 0xe4dfebc6f3640) (.leaf 3 0x463bc7e688034794580)) (.node 4463525173 (.leaf 3 0x16a9872d65075fcc68c880) (.leaf 3 0x11ce770192a09449b40)))) (.node 4644129817 (.node 4643298271 (.node 4498539007 (.leaf 2 0x20e0070c0) (.leaf 3 0x132e276ca31c281481235680)) (.node 4643571763 (.leaf 3 0x42a60ec226365785b5500) (.leaf 3 0x680d2c4e64cc1cc68c0))) (.node 4680769087 (.node 4644143017 (.leaf 2 0x122446880) (.leaf 3 0xf2f504c81ffed66853c0)) (.node 4680815613 (.leaf 3 0x81101c325c08140) (.leaf 3 0xe884b430a4061ef6600)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab16 : GoodC 4680839167 := ⟨(.node 5726257153 (.node 5022134049 (.node 4898123427 (.node 4794080201 (.node 4745319043 (.node 4708640329 (.node 4680843261 (.leaf 2 0x5f206100) (.leaf 3 0x493e14b4cbfc8c980)) (.node 4743481819 (.leaf 2 0x9293d2088c0) (.leaf 3 0xe93e408de70ca84500))) (.node 4793223857 (.node 4782426151 (.leaf 2 0x16abfc3d89daa6bc0) (.leaf 3 0x19efa006249a32b49a4480)) (.node 4793497271 (.leaf 3 0x17c3e69ffd81275580) (.leaf 3 0x1254eed44c94e868c0)))) (.node 4831801263 (.node 4831045633 (.node 4794154817 (.leaf 2 0x4ff4373480) (.leaf 3 0xcd3c210f0349a8c340f9a75500)) (.node 4831229901 (.leaf 3 0x45e8ed345c904756af9c6840) (.leaf 3 0x2348357928420c0f356c0))) (.node 4860673921 (.node 4860062161 (.leaf 2 0x1abc57b19556c0) (.leaf 3 0xcfffa49aab16272500)) (.node 4897796803 (.leaf 3 0x11ec1a618ba5f34106ce40) (.leaf 3 0x285af23263b954934740))))) (.node 4924361977 (.node 4898507849 (.node 4898427881 (.node 4898342047 (.leaf 2 0x2be1276600) (.leaf 3 0xa1bb37fbaf1e43f088280)) (.node 4898473183 (.leaf 3 0x2a0991e0a6bf387840) (.leaf 3 0x13c0a2488479c0))) (.node 4898937727 (.node 4898647407 (.leaf 2 0x164c80ef89000) (.leaf 3 0x186d166aefedb9235500)) (.node 4916268439 (.leaf 3 0x6ceca283642284c380) (.leaf 3 0xc71302602400054164e00)))) (.node 4937219967 (.node 4937023461 (.node 4936682369 (.leaf 2 0x754dc0d41312500) (.leaf 3 0x1d314690ba19e6780)) (.node 4937187029 (.leaf 3 0x11bcb1eab8e1c16600) (.leaf 3 0x20720e0b8c47f4580))) (.node 4982891609 (.node 4982262717 (.leaf 2 0xcd4407354c0) (.leaf 3 0x27802e4a341049880)) (.node 5022012161 (.leaf 3 0xd1535fc80c89a774d140) (.leaf 3 0x2027a402346469448940)))))) (.node 5224636223 (.node 5170659019 (.node 5143266813 (.node 5131145953 (.node 5061082069 (.leaf 2 0x220f079c0) (.leaf 3 0x14ae0d0922849800)) (.node 5142503711 (.leaf 2 0x1c2940) (.leaf 3 0x5373489aa947b08800))) (.node 5143619253 (.node 5143363391 (.leaf 2 0x568d5c8011888ad1e40) (.leaf 3 0x1a08008faad01808900)) (.node 5156766847 (.leaf 3 0x42f47920fd133e639103548d00) (.leaf 3 0x4bf4d89747c3940)))) (.node 5183634943 (.node 5183080453 (.node 5174585491 (.leaf 2 0x7b8ecca900) (.leaf 3 0x5b05792e33e1bca344c0)) (.node 5183521963 (.leaf 3 0x103003d249bcdffc9800) (.leaf 3 0x44231221aa0a86900))) (.node 5184149807 (.node 5183989121 (.leaf 2 0xd5467844453c0) (.leaf 3 0x11b582c387fc74fc9140)) (.node 5224132607 (.leaf 3 0xb660c41378d4d8195fa206300) (.leaf 3 0x3548000d1f3dec99c0))))) (.node 5510052927 (.node 5338812291 (.node 5255536669 (.node 5224651001 (.leaf 2 0xed88d75580) (.leaf 3 0x7a66f9cc8fe18d75680)) (.node 5296989673 (.leaf 3 0xd54543e24d1839aa72352400) (.leaf 3 0x1029071aeb2c90c0))) (.node 5467961087 (.node 5339086751 (.leaf 2 0x334768e49040) (.leaf 3 0xe4d180527ae70186f3540)) (.node 5468059803 (.leaf 3 0x62417eaa1605940) (.leaf 3 0x67c2dc8682499850d09980)))) (.node 5511315091 (.node 5510418213 (.node 5510306231 (.leaf 2 0x977909000) (.leaf 3 0xc4a33a2b51308800)) (.node 5510725631 (.leaf 3 0x782c3427ab724aa93b5500) (.leaf 3 0x19ff0101a00009900))) (.node 5589991423 (.node 5547319303 (.leaf 2 0xb65c4a0288d100) (.leaf 3 0x16192162f8674892a30d140)) (.node 5725566337 (.leaf 3 0x3fb8ae161b833479b50b14b5500) (.leaf 3 0x4994d6348aa8c35600))))))) (.node 6421299361 (.node 6241087487 (.node 6192317559 (.node 5911771337 (.node 5866538709 (.node 5769609343 (.leaf 2 0x92ad600d100) (.leaf 3 0xedce1a73644fe08a100)) (.node 5866666583 (.leaf 2 0x35ca088c0) (.leaf 3 0xd42349b83297922e7d280c8c0))) (.node 5912943233 (.node 5912522767 (.leaf 2 0xcd56e374a040) (.leaf 3 0x3b3d092cd49fb8f356c0)) (.node 6191097727 (.leaf 3 0x25f0e24686008200) (.leaf 3 0x2d0c09468a6b0f898c0)))) (.node 6239916043 (.node 6192340421 (.node 6192328357 (.leaf 2 0x201040) (.leaf 3 0x6416cf44b449b487080)) (.node 6224822783 (.leaf 3 0x9b00610ce6ac3787980) (.leaf 3 0xb1002174349bf17bfcb800))) (.node 6240326783 (.node 6240031081 (.leaf 2 0x52a8d4988980) (.leaf 3 0x1a26f0f900e4347840)) (.node 6241075031 (.leaf 3 0x1455909a17087100) (.leaf 3 0xd7a960e34985840))))) (.node 6377142133 (.node 6289880423 (.node 6288730779 (.node 6241099231 (.leaf 2 0x1aacc9e383780) (.leaf 3 0x24db9f0ecd49d01d2780)) (.node 6289833987 (.leaf 3 0x1268a111af66c9840) (.leaf 3 0xd085098b0774440))) (.node 6327356407 (.node 6326735347 (.leaf 2 0x52c48c0) (.leaf 3 0x124d110e4cbcc06800)) (.node 6376761253 (.leaf 3 0xab47e28070b0773524c0) (.leaf 3 0xcc140d27e43f07a44e2c889180)))) (.node 6391939457 (.node 6391314623 (.node 6391074847 (.leaf 2 0x35570e6200b6af40) (.leaf 3 0x6eeb8872236680fe09100)) (.node 6391330817 (.leaf 3 0x3821b6f8774700) (.leaf 3 0x1ef28d70685a80))) (.node 6417498301 (.node 6392106723 (.leaf 2 0x148dd1dc392c55c0) (.leaf 3 0x234e1a509d075318756c0)) (.node 6418315333 (.leaf 3 0x8fd038847b9260a6ad40) (.leaf 3 0x2d527ffc48b78b747980)))))) (.node 6492770111 (.node 6442053861 (.node 6441639871 (.node 6441270963 (.node 6425661089 (.leaf 2 0x122c0ffdf2f2400) (.leaf 3 0x4e8d13de528d15c5eb3cc100)) (.node 6441353221 (.leaf 2 0x1d9d184040) (.leaf 3 0x2d55c400249dff8f8568d40))) (.node 6442008571 (.node 6441664507 (.leaf 2 0x100211f2700) (.leaf 3 0x3ce68f621419235740)) (.node 6442033127 (.leaf 3 0xe3f61f91102140) (.leaf 3 0x7468ac070d4d1846580)))) (.node 6491883533 (.node 6442432511 (.node 6442144073 (.leaf 2 0x2d346080) (.leaf 3 0x2c93fff1527062b64c3500)) (.node 6450773759 (.leaf 3 0x1aa537ffa2e06053572be3ff1f9a6bc0) (.leaf 3 0x70876468ff88f5500))) (.node 6491965247 (.node 6491954927 (.leaf 2 0x19a21d508840) (.leaf 3 0x48c39d00c7446c0)) (.node 6492733053 (.leaf 3 0x24789596b405334c0) (.leaf 3 0xb551ac0de8971e0782840da3ec0))))) (.node 6695382439 (.node 6582566911 (.node 6531487021 (.node 6530822401 (.leaf 2 0x57891c76640) (.leaf 3 0x124c61ac4cab76a2636700)) (.node 6581869321 (.leaf 3 0xcd1b97bfc9a1f49054d000) (.leaf 3 0xa5b37949279f61ea6600))) (.node 6643852981 (.node 6643510273 (.leaf 2 0x13401e04d180) (.leaf 3 0x215a0490637391b5600)) (.node 6694011007 (.leaf 3 0x41a4cc7de4efcbc924488e6346a0dc0) (.leaf 3 0x26ff4c9870a5e4c164e00)))) (.node 6857334901 (.node 6748508531 (.node 6696179041 (.leaf 2 0x406fb898c0) (.leaf 3 0xed203f3e8ce3c1dd4d180)) (.node 6748519287 (.leaf 3 0x2d03986907280) (.leaf 3 0x3ced34d8dfaaab0f2580))) (.node 6858211201 (.node 6857765791 (.leaf 2 0x21423b29a881c0) (.leaf 3 0x26ce399d09c29ab798c08180)) (.node 6911265197 (.leaf 3 0x8723c982b47722864269a253c0) (.leaf 3 0xa02245adf648880)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab17 : GoodC 6911526143 := ⟨(.node 8588345347 (.node 7714706691 (.node 7290617781 (.node 6966000313 (.node 6937493383 (.node 6911790177 (.node 6911752877 (.leaf 2 0xcf91e092f5540) (.leaf 3 0x3aaed10c0c4747900)) (.node 6912160153 (.leaf 2 0x2545905100) (.leaf 3 0xb999e42eb028658644fc0))) (.node 6965324427 (.node 6939187327 (.leaf 2 0x2346869ff4a8c0) (.leaf 3 0x237838511dc0cc940)) (.node 6965886463 (.leaf 3 0x66acdf8e1aa3ec9940) (.leaf 3 0x3d5d478244b0049c0)))) (.node 7118244599 (.node 7062674799 (.node 6966201369 (.leaf 2 0x5548d187c8924640) (.leaf 3 0xf677e1f34a7cd98e886ae80)) (.node 7092098263 (.leaf 3 0x8a3d488735e0974400) (.leaf 3 0x2e00b37993555786728b65c0))) (.node 7118768667 (.node 7118500481 (.leaf 2 0x213e189100) (.leaf 3 0x551b0407be489080)) (.node 7289527711 (.leaf 3 0x64545e864c0fe98edbcd100) (.leaf 3 0x575736bf1e4450c8a100))))) (.node 7348362573 (.node 7346737247 (.node 7291001801 (.node 7290750721 (.leaf 2 0x2d54207b5540) (.leaf 3 0x49b33b239b5ca010b56c0)) (.node 7329279277 (.leaf 3 0x1c8ffd79959068e75580) (.leaf 3 0xe6bf1e1214d5ca784fadb320b2663c0))) (.node 7347224503 (.node 7347075023 (.leaf 2 0x149b193f5500) (.leaf 3 0x497e5d8874450b911f5540)) (.node 7347495479 (.leaf 3 0x7ad644853c5d47344c0) (.leaf 3 0xe8dd59440a476c8800)))) (.node 7532470271 (.node 7404126913 (.node 7348406591 (.leaf 2 0x553e88140) (.leaf 3 0xd13603f9a344214b14c100)) (.node 7405602383 (.leaf 3 0x63c9248667a48a9c0) (.leaf 3 0x2c9a5b4d4c9a1025db84d900))) (.node 7577777671 (.node 7533206521 (.leaf 2 0x139b60a240) (.leaf 3 0x767a449a22a202926a164d00)) (.node 7635935179 (.leaf 3 0xd97b4a988c090b2120d140) (.leaf 3 0xc31d0919055b4abae4d0468c80)))))) (.node 8318329609 (.node 7874609023 (.node 7775248331 (.node 7715451041 (.node 7715045087 (.leaf 2 0x11f5789040) (.leaf 3 0x7146c8850ba3f3480)) (.node 7774474371 (.leaf 2 0xbe1f3440) (.leaf 3 0x4c28de2ca2924c0))) (.node 7776229719 (.node 7775453181 (.leaf 2 0x1f32c9100) (.leaf 3 0x4f163d15d6b004a462cc0)) (.node 7822053571 (.leaf 3 0x11288e68c81c4a8cc0) (.leaf 3 0x1b3a9ac1e31178ca240)))) (.node 7925067023 (.node 7883272321 (.node 7882436839 (.leaf 2 0x122ba46880) (.leaf 3 0x20def8a02c2c9e37fc490c0)) (.node 7884242797 (.leaf 3 0x1e8b1a2ceec4a200) (.leaf 3 0x3212d64604685f38ca80))) (.node 7945635941 (.node 7945235611 (.leaf 2 0x65d1564c900) (.leaf 3 0x3346422910dd7f12b5500)) (.node 8312038171 (.leaf 3 0x5efcca5011277b75a773440) (.leaf 3 0x110a0725c7dec6b4480))))) (.node 8385455019 (.node 8320986241 (.node 8320111249 (.node 8319926281 (.leaf 2 0x59335ef48300) (.leaf 3 0x1aa6bcf01203667fd0db55c0)) (.node 8320927651 (.leaf 3 0xcc2c02610dc6000) (.leaf 3 0xb2741ef1e6c301d0a6ae00))) (.node 8364621569 (.node 8321465311 (.leaf 2 0xe36e01335580) (.leaf 3 0xd11e65a58c04f45ac3116ce4e5bc0)) (.node 8384973217 (.leaf 3 0x124e8fd91332c678a30c880) (.leaf 3 0x248a15b92178059c0)))) (.node 8386476789 (.node 8386378709 (.node 8385626111 (.leaf 2 0x19aa44d888c0) (.leaf 3 0x217a3bf22a132b7ab31eacb48900)) (.node 8386445829 (.leaf 3 0x2160041a288546f45c0) (.leaf 3 0x1384470f8a07076ad00))) (.node 8386507391 (.node 8386477563 (.leaf 2 0x8c0935440) (.leaf 3 0x1d4ce3d7e2c686ead80)) (.node 8522760577 (.leaf 3 0x601ef91670b5f0c75580) (.leaf 3 0xde83e446853fe1c7fc0))))))) (.node 9588151509 (.node 9275323009 (.node 8633395649 (.node 8589409033 (.node 8589393793 (.node 8588861443 (.leaf 2 0x100787ac0) (.leaf 3 0xc17a24c67fff87340)) (.node 8589397629 (.leaf 2 0x51b39004200) (.leaf 3 0x1eca8d5cb05a80))) (.node 8620331233 (.node 8620310527 (.leaf 2 0x1764a79ec5a00) (.leaf 3 0xa12a385f546ac0)) (.node 8621909759 (.leaf 3 0x2cbe11335857005e3ca880) (.leaf 3 0x736364cbf6309405e8d40)))) (.node 8657024149 (.node 8656846337 (.node 8655470589 (.leaf 2 0x22a6a0cc84c800) (.leaf 3 0x2393fc91ebe489040)) (.node 8656977279 (.leaf 3 0xe5849d98f6c24735c0) (.leaf 3 0x44288827c1f544e80))) (.node 8997984577 (.node 8657042431 (.leaf 2 0x2943180) (.leaf 3 0x248f75b9e0df44e46de79380bb664fc0)) (.node 9215009281 (.leaf 3 0xd929f13e3934501e24c0) (.leaf 3 0x3658ffad2829bf1c0ad01dc0))))) (.node 9417492913 (.node 9288493107 (.node 9287116849 (.node 9286418689 (.leaf 2 0x6afc6980) (.leaf 3 0x546812227d008100)) (.node 9288039421 (.leaf 3 0xbae399322dd079c0) (.leaf 3 0x7448da50969939f17e24814249d80))) (.node 9361649663 (.node 9359589247 (.leaf 2 0x1eaa88ec7f44c0) (.leaf 3 0x437ce26ea90a1109940)) (.node 9415323751 (.leaf 3 0x42c9a32b8e1c2c47a00) (.leaf 3 0x130851aad49770a840)))) (.node 9526385503 (.node 9490617419 (.node 9488909631 (.leaf 2 0x494ec60834500) (.leaf 3 0xad0c04c4066f0a840)) (.node 9491496961 (.leaf 3 0xf554b00a4da2a572c8800) (.leaf 3 0x2c222b8c114e4c9180))) (.node 9586953647 (.node 9565520641 (.leaf 2 0x1093b540d34540) (.leaf 3 0x447025066497c05900)) (.node 9587654653 (.leaf 3 0x14011c359448040) (.leaf 3 0x1b020406cb5c4809940)))))) (.node 9872882603 (.node 9720307711 (.node 9662441471 (.node 9588303713 (.node 9588166751 (.leaf 2 0x1d1419e1d2480) (.leaf 3 0xeab1b8a43498e75640)) (.node 9662029833 (.leaf 2 0x6cc468c0) (.leaf 3 0xce00a4dd571ff6473500))) (.node 9663600087 (.node 9662459647 (.leaf 2 0x8800602e6e40) (.leaf 3 0x1b3fc7c2f474004980)) (.node 9719121151 (.leaf 3 0xb565008d45939c44c8140) (.leaf 3 0x85a68280c19e93854c0)))) (.node 9796905857 (.node 9796099801 (.node 9721320283 (.leaf 2 0x6aaf2f289b80) (.leaf 3 0x10bb6663d5285299a031b1ce36b6600)) (.node 9796632583 (.leaf 3 0x16cdf902c576230668f40) (.leaf 3 0x1abb22110754813f09180))) (.node 9797294603 (.node 9797221303 (.leaf 2 0x213d48040) (.leaf 3 0x2300901bfa07800)) (.node 9836166511 (.leaf 3 0x36543380a4d3aab408f5600) (.leaf 3 0x4272bc268b204880))))) (.node 10122740811 (.node 10043292703 (.node 9874427593 (.node 9873971643 (.leaf 2 0x2953d8874a080) (.leaf 3 0x6688780920dd3ff7c888b4540)) (.node 9965799093 (.leaf 3 0x1a2266fb94688acc1520d900) (.leaf 3 0xe39d2dc69a20fcc817e4d4468dc0))) (.node 10044249763 (.node 10043508099 (.leaf 2 0xb54d2e009080) (.leaf 3 0x48ce90f23244d07c934500)) (.node 10044296701 (.leaf 3 0x598721cec7a40) (.leaf 3 0x8892505f449804734540)))) (.node 10287057281 (.node 10286021973 (.node 10122772287 (.leaf 2 0xabb47840) (.leaf 3 0x3a2ccfe24a22c6a53301c2565cde00)) (.node 10286523521 (.leaf 3 0xd583bf0f031ab9c32b930366dc0) (.leaf 3 0x811a33f89380))) (.node 10314298151 (.node 10287316983 (.leaf 2 0x1786cc9080) (.leaf 3 0x255c66cc1aa574002180d6ce00)) (.node 10328709121 (.leaf 3 0x6d702c3033068f754c0) (.leaf 3 0x94a0925d23140390b5540)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab18 : GoodC 10365995489 := ⟨(.node 12983187447 (.node 12449742103 (.node 11168712703 (.node 10449264191 (.node 10367519873 (.node 10366997791 (.node 10366227939 (.leaf 2 0x80981ff6780) (.leaf 3 0xc19278a11e1d090c0)) (.node 10367014169 (.leaf 2 0x3a2f5cc6a40) (.leaf 3 0xbfe7b879aee149644c0))) (.node 10368237603 (.node 10367686613 (.leaf 2 0x951cb82473640) (.leaf 3 0x31a3f2219ccb13e5540)) (.node 10368298991 (.leaf 3 0xa35063aa4684a80) (.leaf 3 0x62f804b49cc8e373580)))) (.node 10935919853 (.node 10511110963 (.node 10509210757 (.leaf 2 0x8c32c8080) (.leaf 3 0x10f3fd2ad113881252500)) (.node 10594451353 (.leaf 3 0x2d533f8b246a91d58314d8c0) (.leaf 3 0x10858328eaa1c5c1c4d880))) (.node 11021367177 (.node 10936664393 (.leaf 2 0x268d893f5540) (.leaf 3 0x13ea1311b3bc2334c0)) (.node 11022616821 (.leaf 3 0x47370269a5aeca0c0) (.leaf 3 0x84fa18564a06b6de4d880))))) (.node 11786973031 (.node 11456190463 (.node 11182014421 (.node 11180749513 (.leaf 2 0x14bf5b4c140) (.leaf 3 0x67cb6a504d341092b5740)) (.node 11451132673 (.leaf 3 0x568d51fab283fff815ce240) (.leaf 3 0x214b8f2e9f801ca6600))) (.node 11732909549 (.node 11539202179 (.leaf 2 0x68a9e47a10d900) (.leaf 3 0xcd06e629c0e4d929eafc48a980)) (.node 11733812633 (.leaf 3 0x2793712654937ec9100) (.leaf 3 0xd9f832cd1445e49140)))) (.node 12383686561 (.node 11825097213 (.node 11824963979 (.leaf 2 0x10622754d100) (.leaf 3 0x16abbeb24081df888c0)) (.node 11826214693 (.leaf 3 0x334465b11e893f45f4540) (.leaf 3 0x2a346813031e87b35400049000))) (.node 12384681987 (.node 12384472577 (.leaf 2 0x11a8f0280b6af00) (.leaf 3 0xd13cdd60f3725b089080)) (.node 12404713313 (.leaf 3 0x3a269ac1edfc41c0) (.leaf 3 0x50f8cef3451e7b84c080)))))) (.node 12781897347 (.node 12576797231 (.node 12481448829 (.node 12480042217 (.node 12479913993 (.leaf 2 0x19a59129d4c980) (.leaf 3 0x189c084977f6c8545c0)) (.node 12480651273 (.leaf 2 0x264348800) (.leaf 3 0x1719127d13e2b0834480))) (.node 12482197807 (.node 12482052031 (.leaf 2 0x118108a74500) (.leaf 3 0x6e10c5b2f013c8a40)) (.node 12482224149 (.leaf 3 0x121c87311c5240) (.leaf 3 0x99b84215fe03e164d40)))) (.node 12654157003 (.node 12579748943 (.node 12577480301 (.leaf 2 0x2438a4a100) (.leaf 3 0x6b048c43d20b000)) (.node 12579765971 (.leaf 3 0x98287b847040) (.leaf 3 0x9109c280ad1b8c9c56cd800))) (.node 12753673171 (.node 12654712813 (.leaf 2 0x27a9689b44c0) (.leaf 3 0x699dc886eebb925b8d940)) (.node 12753977281 (.leaf 3 0xd115ced247881c80c0) (.leaf 3 0xeff5121b2b4c10dcc8c0))))) (.node 12882796543 (.node 12834316927 (.node 12784137627 (.node 12782629121 (.leaf 2 0x13f1fc9040) (.leaf 3 0xcd6a3ad5b1eb88280)) (.node 12784238589 (.leaf 3 0x8263044ef84d4640) (.leaf 3 0x7d6142609fd0288cfaa4fc0))) (.node 12851118337 (.node 12835389817 (.leaf 2 0x26fbc0a100) (.leaf 3 0x752f52cc1e3e7e4b140)) (.node 12882444303 (.leaf 3 0x6d91f0664dfffc8800) (.leaf 3 0x27fa03d20b080a8874480)))) (.node 12884862973 (.node 12884017149 (.node 12883279741 (.leaf 2 0x6ac7c01aa66c0) (.leaf 3 0x35ff0d25cdb410c7a4680)) (.node 12884099073 (.leaf 3 0x20fa22276681080) (.leaf 3 0x7469e85179fc7140))) (.node 12901449601 (.node 12886010689 (.leaf 2 0x6dff8edb25bc0) (.leaf 3 0x92a044d1183104579609260fc0)) (.node 12983184127 (.leaf 3 0xcd036f2589bcd45f5e46d6a49dc0) (.leaf 3 0x23f1432006140))))))) (.node 13932429051 (.node 13495563463 (.node 13164511189 (.node 12985548671 (.node 12985165603 (.node 12983927743 (.leaf 2 0x4751900f109840) (.leaf 3 0x116f0455d554806080)) (.node 12985539513 (.leaf 2 0x2a0a0668e80) (.leaf 3 0x103b0e3549605000))) (.node 13062931201 (.node 13059965203 (.leaf 2 0x240703f3600) (.leaf 3 0x688ad40050a2471354d8a880)) (.node 13063061461 (.leaf 3 0x25651f24ec6d9135500) (.leaf 3 0xe8d1aa4f72207ff5099b680cc0)))) (.node 13372682569 (.node 13285400641 (.node 13165370857 (.leaf 2 0x930014a300) (.leaf 3 0x4f3bc44e6cdc27366c0)) (.node 13287198061 (.leaf 3 0x14a9b8230c9de7ca940) (.leaf 3 0x2a82c9fa61e4e77f2c9980))) (.node 13391562117 (.node 13376104603 (.leaf 2 0xe0721135480) (.leaf 3 0xd132b3af2c50c6008c0c0)) (.node 13439819143 (.leaf 3 0x128cc90d9a194f8a04e8c80) (.leaf 3 0x12101c64d0b6a3f0b000))))) (.node 13823305729 (.node 13714735207 (.node 13495700591 (.node 13495616921 (.leaf 2 0x45fb08080) (.leaf 3 0x34d0b080b274c264802e6c80)) (.node 13497038573 (.leaf 3 0x86817281584f4a000) (.leaf 3 0xd1289c0249189d43a24e080))) (.node 13805955073 (.node 13715872207 (.leaf 2 0x93b6f661435600) (.leaf 3 0x34a68e3799cc9940)) (.node 13822480963 (.leaf 3 0x58509279cfacee30c02a72dbd0a9c0) (.leaf 3 0x498783924193948180)))) (.node 13930648811 (.node 13823564449 (.node 13823476633 (.leaf 2 0x1b3dec11e124c40) (.leaf 3 0xc52640d530e6080c0)) (.node 13861584073 (.leaf 3 0x127a868a30c70c0) (.leaf 3 0x1204113081bac54d8c0))) (.node 13932000007 (.node 13931018911 (.leaf 2 0xe2f068c0) (.leaf 3 0x2c3d68995652c4c0d2657c0)) (.node 13932403711 (.leaf 3 0x14330d3427bc99c0) (.leaf 3 0xc4323d7d446a40)))))) (.node 14696728869 (.node 14581235703 (.node 14237056993 (.node 14159840963 (.node 14125572003 (.leaf 2 0x9c184d339366c0) (.leaf 3 0x39316616138a040)) (.node 14235957129 (.leaf 2 0x224988f462c0de44c0) (.leaf 3 0x19ad7bc22724c443b288b2aec0))) (.node 14578856321 (.node 14237504191 (.leaf 2 0x18a7ac9a4680) (.leaf 3 0xd116d14351c60c0)) (.node 14581217171 (.leaf 3 0x354c4f504c07bea0a9c0) (.leaf 3 0x95e060aff3b0e75580)))) (.node 14693390409 (.node 14582021763 (.node 14581825509 (.leaf 2 0x145ffb292c5099be00) (.leaf 3 0x8d0d9165520a711e5500)) (.node 14658320641 (.leaf 3 0x4b2085634d16607b54c0) (.leaf 3 0x126711a1f1601205440))) (.node 14694514753 (.node 14694370281 (.leaf 2 0x395fe52164e00) (.leaf 3 0x344103184c2f34c0)) (.node 14696288897 (.leaf 3 0x72f244515ffc6ac0) (.leaf 3 0x1d531870d4fa09a40))))) (.node 15429756161 (.node 14811204549 (.node 14698118581 (.node 14696813181 (.leaf 2 0x42a86da48900) (.leaf 3 0x494807355484470c0)) (.node 14810073981 (.leaf 3 0x7549d60928124c6a038bc6c242c9d40) (.leaf 3 0x23ab77a4c1301f0565237349ec0))) (.node 15066413137 (.node 15062989107 (.leaf 2 0x2d57e008d80e100) (.leaf 3 0x1d1464d64545b8d98a800)) (.node 15274561273 (.leaf 3 0xd66eba13615409d11b35440) (.leaf 3 0xd10a1444a120c534400)))) (.node 15548948741 (.node 15430901701 (.node 15430090173 (.leaf 2 0x254757d74fc8040) (.leaf 3 0x3aaee1204a9572a688a080)) (.node 15430975423 (.leaf 3 0x2050a6b07b4480) (.leaf 3 0xcd1c451d24703280))) (.node 15552194561 (.node 15550507017 (.leaf 2 0xf15e8a880) (.leaf 3 0xb9b47f0b1c23e89f44c0)) (.node 15552444109 (.leaf 3 0x766c1366ff89100) (.leaf 3 0x6a3c3883686840)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab19 : GoodC 15552478943 := ⟨(.node 19327297533 (.node 17311440961 (.node 16642871017 (.node 15889972019 (.node 15766723591 (.node 15765365137 (.node 15644450713 (.leaf 2 0xacaf50f70d940) (.leaf 3 0x17f38d98247e09ccdb44c0)) (.node 15765598489 (.leaf 2 0x18d5cd3fc9235580) (.leaf 3 0x6d92926d10398f1335500))) (.node 15829117279 (.node 15824246719 (.leaf 2 0xadb3d44d300) (.leaf 3 0x333234a820fed0b000)) (.node 15889911823 (.leaf 3 0xdd1ce7e2e11a1103b4480) (.leaf 3 0x137e1a41de880c0)))) (.node 16638673057 (.node 16512844927 (.node 15891082241 (.leaf 2 0x1e6d10a140) (.leaf 3 0x3278f5703d24caba3f3400)) (.node 16633644163 (.leaf 3 0x17d4f91515054f38d8c0) (.leaf 3 0x5aa76d638a91ec104b080))) (.node 16640901127 (.node 16640226307 (.leaf 2 0x6cd050a880) (.leaf 3 0xbdff9014a83c9900)) (.node 16641916931 (.leaf 3 0x4e06381bfdf94e86ae00) (.leaf 3 0x17781a940a0124334c0))))) (.node 17175341761 (.node 16770948881 (.node 16769305569 (.node 16695530011 (.leaf 2 0x16fd1a88280) (.leaf 3 0xd655208188db71b35580)) (.node 16769949733 (.leaf 3 0x113b6922708789940) (.leaf 3 0x1a91f4506600c8800))) (.node 16772701697 (.node 16772414723 (.leaf 2 0x24c940cc9800) (.leaf 3 0x6ca286c0388940)) (.node 17042530303 (.leaf 3 0x1d1600fc80dbd009180) (.leaf 3 0x7da6ae66e6c94ff0140a180)))) (.node 17178689531 (.node 17176674313 (.node 17176625243 (.leaf 2 0x2a29a49940) (.leaf 3 0x2ab030cb006880)) (.node 17176715393 (.leaf 3 0x128b1ffe34303d1eb66c0) (.leaf 3 0x1d56fc43aa7d046880))) (.node 17266824193 (.node 17178818303 (.leaf 2 0x2b5592276680) (.leaf 3 0x262a264b5ab1cdf7126a14ecf00)) (.node 17310678041 (.leaf 3 0x309606fcd040d600b080) (.leaf 3 0x4b4ef130db5b9275540)))))) (.node 18723299263 (.node 18427363663 (.node 17314034623 (.node 17313529601 (.node 17311874287 (.leaf 2 0x3477812355c0) (.leaf 3 0x909591cd70144fc0)) (.node 17313954557 (.leaf 2 0xa7cd9b49a00) (.leaf 3 0xb24786f8089d9ab04180))) (.node 17854102087 (.node 17737568301 (.leaf 2 0x48d187a00) (.leaf 3 0x92566e6f037248df29175480)) (.node 17994070729 (.leaf 3 0x9265b16a4586000) (.leaf 3 0xb9d89cadaa899a088c0)))) (.node 18577021257 (.node 18576078841 (.node 18573193207 (.leaf 2 0xb5511c84cb040) (.leaf 3 0x14d8d8a02b2952824c0)) (.node 18576430687 (.leaf 3 0x468d41031150921c9b4540) (.leaf 3 0xc90524063566bc53309200))) (.node 18723014657 (.node 18577079431 (.leaf 2 0x4e4cc52c7140) (.leaf 3 0x25018ca0844e15e39524c80)) (.node 18723262449 (.leaf 3 0x249527b92170007840) (.leaf 3 0x1528d04d0209a7049253c0))))) (.node 19173108497 (.node 18962244481 (.node 18833799463 (.node 18723316511 (.leaf 2 0x1803980) (.leaf 3 0xf50a1b2f63f9065500)) (.node 18834815137 (.leaf 3 0x6ab3a1430b0749900) (.leaf 3 0xa7f0a34e808000))) (.node 18981225507 (.node 18978486199 (.leaf 2 0x4ebc940c34440) (.leaf 3 0x249865fe2a01da44a0c0)) (.node 19048330883 (.leaf 3 0x34056c5a4089409ce8b54400) (.leaf 3 0xa0285b9acdd5a1d9d240d800)))) (.node 19324657697 (.node 19176320169 (.node 19173995679 (.leaf 2 0x88608ca080) (.leaf 3 0x12c1cc50666a28a840)) (.node 19324059663 (.leaf 3 0x646db24119006bce0c0) (.leaf 3 0x3449ffc73aaecff48840))) (.node 19324919807 (.node 19324880383 (.leaf 2 0x9bfd09080) (.leaf 3 0x2fab9e7c64981400824640)) (.node 19327294461 (.leaf 3 0x92cff71eaaa400442a66c80) (.leaf 3 0xb9b2fc14400460c0))))))) (.node 20735026563 (.node 20033864737 (.node 19595507713 (.node 19592467203 (.node 19439986537 (.node 19327351807 (.leaf 2 0x18ff878c0) (.leaf 3 0x5570238dabf05200)) (.node 19591271299 (.leaf 2 0xc3fa82b2500) (.leaf 3 0x6ef8c4ad57c57f8a5aa53c0))) (.node 19593527189 (.node 19592485889 (.leaf 2 0x1da85040) (.leaf 3 0x455434bca8ce56c0)) (.node 19593889057 (.leaf 3 0x5d66a483fd46880) (.leaf 3 0x436091e8c565bc9840)))) (.node 19746742271 (.node 19744837279 (.node 19669914167 (.leaf 2 0x280ac510db00) (.leaf 3 0x33504a9d706c44e85e5b3440)) (.node 19745264183 (.leaf 3 0x4820d14e2b09880) (.leaf 3 0x113b3ca153ee44f3400))) (.node 19748880187 (.node 19748093951 (.leaf 2 0xeac3f4078c0) (.leaf 3 0x8535700ac6a0be011754c0)) (.node 19930530911 (.leaf 3 0x15906d1eccb802711a3259c5b90e140) (.leaf 3 0x11af87e6a956f5f80a180))))) (.node 20574373507 (.node 20245557861 (.node 20088312833 (.node 20086587361 (.leaf 2 0x61636c4d080) (.leaf 3 0xc0c1850587e814b5500)) (.node 20088615551 (.leaf 3 0x62ec40adc18480fc0) (.leaf 3 0x2edd4801f95995ec733500))) (.node 20572004703 (.node 20365282879 (.leaf 2 0x2044840) (.leaf 3 0x518591059312fae354e040)) (.node 20573454333 (.leaf 3 0xcd41d01c75eea0573540) (.leaf 3 0x60041943b33a49940)))) (.node 20681055361 (.node 20628576629 (.node 20574607513 (.leaf 2 0xd58b01924365c0) (.leaf 3 0x4b1e6f4210c2bacc78c0)) (.node 20657310847 (.leaf 3 0x9744048563e008c840) (.leaf 3 0x49b140b8252524c0))) (.node 20732416329 (.node 20707115927 (.leaf 2 0xc1241a4c880) (.leaf 3 0x213f449daaaed93d4c940)) (.node 20733995551 (.leaf 3 0x17ffbc4dd54ffef4a140) (.leaf 3 0x66961249a0f82206640)))))) (.node 22358854633 (.node 21186635263 (.node 20736598187 (.node 20736376447 (.node 20735274971 (.leaf 2 0x1c542246625cdf40) (.leaf 3 0x8cb4014928114c8800)) (.node 20736480459 (.leaf 2 0x702c08940) (.leaf 3 0xb552d56913b2c684f4640))) (.node 20898643581 (.node 20894978347 (.leaf 2 0x214d5ce138ef5540) (.leaf 3 0x15eb8812c54fcb0c0)) (.node 21022156093 (.leaf 3 0xb55f560ce86c8f44d448c80) (.leaf 3 0x1016d5f4e66840385dfb88080)))) (.node 22041673509 (.node 21356346881 (.node 21187294669 (.leaf 2 0x516834a240) (.leaf 3 0x1baa25e702ea73140480)) (.node 21871839707 (.leaf 3 0x3447a9f7021d3743840) (.leaf 3 0xfc00d20440fbd9ce080))) (.node 22045220863 (.node 22042877951 (.leaf 2 0x1b2a4a6bca800) (.leaf 3 0x1aa4f2504aa20003f3600)) (.node 22186968961 (.leaf 3 0x5c62040d73f9ce0c0) (.leaf 3 0x28aa92000919a2d2540))))) (.node 23650197491 (.node 23081073313 (.node 22361669503 (.node 22360946731 (.leaf 2 0x9a04498c0) (.leaf 3 0x344d105022fc984580)) (.node 22733324051 (.leaf 3 0x1af773263b24c6a958b240) (.leaf 3 0xd544351a2c4423ad88e040))) (.node 23466160713 (.node 23085272701 (.leaf 2 0x16cdabca900) (.leaf 3 0x2daa44582d0c6dbceac0)) (.node 23649706121 (.leaf 3 0x67035ea6ccaafa0a800) (.leaf 3 0x8f675a94691ac384f3440)))) (.node 24924746113 (.node 24769072001 (.node 23652698683 (.leaf 2 0xb54cc5454b100) (.leaf 3 0x4bca65a83c25e35df0e344c0)) (.node 24769362577 (.leaf 3 0x916334817710090c0) (.leaf 3 0xfde9a3766c906e48a40))) (.node 24960335887 (.node 24959925247 (.leaf 2 0xb5543190f8d040) (.leaf 3 0x21b144996fc5340)) (.node 24961343501 (.leaf 3 0x492c1e024471824a100) (.leaf 3 0x3796d93354ce6fecb080)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab20 : GoodC 24964306541 := ⟨(.node 29388602703 (.node 26777737249 (.node 25766584329 (.node 25567904129 (.node 25156588101 (.node 24964396927 (.node 24964349947 (.leaf 2 0x892273580) (.leaf 3 0xcda1e24eca1108301a4e6bc0)) (.node 24964449761 (.leaf 2 0x39700841a4ec0) (.leaf 3 0x4b60441142880))) (.node 25504335847 (.node 25159432689 (.leaf 2 0x2492aa2e9635440) (.leaf 3 0x10c8867a704f4dc8b4480)) (.node 25508970217 (.leaf 3 0x3444a308951259d734a9c0) (.leaf 3 0x603f7ca02a882b0d080)))) (.node 25685590657 (.node 25568282109 (.node 25568275127 (.leaf 2 0x757b89009180) (.leaf 3 0xab2c9ea540db55bc1f3500)) (.node 25632420031 (.leaf 3 0x5f831c6acee1f22e6a8f40) (.leaf 3 0x19d887430d13369d1c35366c0))) (.node 25764034069 (.node 25699532863 (.leaf 2 0x147ebb2724c0) (.leaf 3 0x182a20468266cda8084b080)) (.node 25765036041 (.leaf 3 0x1e2d8933dd3f49b4480) (.leaf 3 0x66cdff99219e0082a1e6c40))))) (.node 25971079241 (.node 25769752831 (.node 25768181379 (.node 25766633469 (.leaf 2 0x4fff8e89eadc0) (.leaf 3 0x1d5b88a52e052846e8f40)) (.node 25768576291 (.leaf 3 0x628bc8059e87040) (.leaf 3 0x6c8189f8cd6c2a6a0d00))) (.node 25967811431 (.node 25802899201 (.leaf 2 0x354f2cda89905780) (.leaf 3 0xda303d06854173666a78281cb5640)) (.node 25970331263 (.leaf 3 0x10c0748b0bfd8d754c0) (.leaf 3 0x6a8ba123253fca100)))) (.node 26325808429 (.node 26124697429 (.node 25971127293 (.leaf 2 0x413c5900) (.leaf 3 0xa9c17f2c01bdbd0ce000)) (.node 26125770709 (.leaf 3 0x1d9fac4c40401e366c0) (.leaf 3 0x164d1559090d6a189080))) (.node 26573888221 (.node 26327552617 (.leaf 2 0xc9e3495d568f80) (.leaf 3 0x4f3bd098d152d4b040)) (.node 26575464247 (.leaf 3 0x1239308139f942b2500) (.leaf 3 0xb399c2c0511f424e200)))))) (.node 27861306523 (.node 27615079441 (.node 26994070153 (.node 26784825241 (.node 26777864089 (.leaf 2 0x74e8d63387080) (.leaf 3 0x8838c4511e40b900)) (.node 26991349141 (.leaf 2 0x513cc721c35500) (.leaf 3 0x1d647b4411f01cb100))) (.node 27429457333 (.node 27426233251 (.leaf 2 0x1da85840) (.leaf 3 0x1f79505183d8b8a900)) (.node 27431271421 (.leaf 3 0x5bbe04095cbd4a880) (.leaf 3 0xb566cd6e4c6cc0045980)))) (.node 27647058841 (.node 27645059137 (.node 27643340419 (.leaf 2 0x2532b61985500) (.leaf 3 0xc88cf9802a5668e66fc7280)) (.node 27646644097 (.leaf 3 0x1a06c0aa89148c3f1789880) (.leaf 3 0xdf011096e949800))) (.node 27755164543 (.node 27648509953 (.leaf 2 0x738788840) (.leaf 3 0x15a356db2e29b5b35fffc8ac0)) (.node 27859685449 (.leaf 3 0xfe1bc1a86c3389b8aa80) (.leaf 3 0x2219b5950aa807840))))) (.node 29158229143 (.node 27864774473 (.node 27862040533 (.node 27861448961 (.leaf 2 0x4afe10b54c0) (.leaf 3 0xb56890f8932b3c04f3400)) (.node 27864001663 (.leaf 3 0x20711a3d43f18353f54a080) (.leaf 3 0x19d1c2213a9cca100))) (.node 28471960973 (.node 27864848383 (.leaf 2 0x5716878c0) (.leaf 3 0x2a272e1c3bfcea4bf87240)) (.node 28475012399 (.leaf 3 0xaf85f9400f1e49840) (.leaf 3 0x9354cb3371c10c3840)))) (.node 29164006903 (.node 29160923133 (.node 29159886281 (.leaf 2 0x19bc512d0a800) (.leaf 3 0x1200e0d27209840)) (.node 29163251203 (.leaf 3 0x3554262428876fc254204cde80) (.leaf 3 0x1fad0880ed194f23e28a140))) (.node 29386780817 (.node 29240394751 (.leaf 2 0x5c40c0) (.leaf 3 0x225d36c4ca0763640d140)) (.node 29386908037 (.leaf 3 0x411f8e086ad89007180) (.leaf 3 0x29afc7e4524fc7100))))))) (.node 33281218627 (.node 31101812733 (.node 29622257661 (.node 29392549763 (.node 29389926143 (.node 29388740553 (.leaf 2 0x23879175480) (.leaf 3 0x164a30a66c076709a80)) (.node 29390471303 (.leaf 2 0x701114a180) (.leaf 3 0x1eabadfe925ff18433580))) (.node 29396237161 (.node 29393485567 (.leaf 2 0x7770d140806cdec0) (.leaf 3 0x3c9064094bf08a00)) (.node 29620150229 (.leaf 3 0x6721fe5380479391735500) (.leaf 3 0x60ffc0502abfb4a880)))) (.node 30860180349 (.node 30310050391 (.node 29895245063 (.leaf 2 0x102a0a546ceaf00) (.leaf 3 0x8e252c6c0fad90e644c0)) (.node 30854587389 (.leaf 3 0xf40756f382bd07bd4e34440) (.leaf 3 0x1913f896e542b1528a840))) (.node 31097523713 (.node 30861950949 (.leaf 2 0x560808a800) (.leaf 3 0x668367489d4cda5f3c7880)) (.node 31100989461 (.leaf 3 0xeaa072c9219e5e09800) (.leaf 3 0x5aa68591e2e906140))))) (.node 31610381771 (.node 31498638673 (.node 31283172463 (.node 31104712809 (.leaf 2 0xda306cb0ca4468d80) (.leaf 3 0x4edc3c164c5aba89040)) (.node 31288213399 (.leaf 3 0x31541a9706ff4c9b4400) (.leaf 3 0x53819ca853f9a2925c0))) (.node 31533596671 (.node 31531432547 (.leaf 2 0x2cef08040) (.leaf 3 0x5abde88c583d651608eadc0)) (.node 31536723649 (.leaf 3 0x8919c4896071dc09980) (.leaf 3 0x10d594f9a6424a227c8040)))) (.node 33021495583 (.node 31779943553 (.node 31658224921 (.leaf 2 0x35a11d8c040) (.leaf 3 0x1c25b199b24c3840)) (.node 31781856991 (.leaf 3 0x1d11bcc0f05e8d4830774500) (.leaf 3 0x12a6df6c49a26a34b26124cc0))) (.node 33273156673 (.node 33025949569 (.leaf 2 0xb783d504b800) (.leaf 3 0x16ac3d82f8323a780550e140)) (.node 33279377503 (.leaf 3 0x1b9eed0b19e7ac9040) (.leaf 3 0x1d49a48d57fde813a5640)))))) (.node 34357575557 (.node 33542801697 (.node 33285865471 (.node 33283960991 (.node 33283768289 (.leaf 2 0x383ee2636680) (.leaf 3 0x1d1e2404e83c8f4500)) (.node 33285611521 (.leaf 2 0xb61762573400) (.leaf 3 0x1a25ffc3f91b5577401135680))) (.node 33538401713 (.node 33337682977 (.leaf 2 0x459bc61a4324fc0) (.leaf 3 0x9e254fa366a905a83e0d840)) (.node 33542117467 (.leaf 3 0xff17c544d8260af4480) (.leaf 3 0x63579bf488a4000090c0)))) (.node 34353053993 (.node 33545978881 (.node 33545845247 (.leaf 2 0x437702c2540) (.leaf 3 0x466adb902c7a741005e8e40)) (.node 33546043263 (.leaf 3 0x29a81dd158bfc8080) (.leaf 3 0x3548d641103ffab0c9e75480))) (.node 34353408941 (.node 34353315723 (.leaf 2 0x1e541c9100) (.leaf 3 0x34026458a44f4400)) (.node 34355273761 (.leaf 3 0x1374d7d010f2b91424ac8000) (.leaf 3 0x43550260e1ff0545fc0))))) (.node 34628107733 (.node 34622865281 (.node 34474912027 (.node 34357589983 (.leaf 2 0x4a8382e6e80) (.leaf 3 0x94158f26f407980)) (.node 34533648089 (.leaf 3 0x93838a5d4c8bff870c0) (.leaf 3 0xd5203b32564b262b3d4df4500))) (.node 34627583489 (.node 34623946751 (.leaf 2 0x496ba0a8a040) (.leaf 3 0x1af600995dfa08b1c0)) (.node 34627900343 (.leaf 3 0x6b0811a9c09ac0) (.leaf 3 0x1a82bd830724710d1d0b6b11f80)))) (.node 35991962899 (.node 35475136583 (.node 34628173823 (.leaf 2 0x17fe454874680) (.leaf 3 0x1081fe1c7421f9137a784fc0)) (.node 35708204143 (.leaf 3 0xa24c162e6a8d9e0b667335c0) (.leaf 3 0xd80c8b5aabbc46840))) (.node 36854069761 (.node 35992095871 (.leaf 2 0x82a273c5848040) (.leaf 3 0xcd7f6329e09267bac6a00)) (.node 36862820737 (.leaf 3 0x147ff605a4937b700b800) (.leaf 3 0x4d9da7d84421b80800e940)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab21 : GoodC 37146386413 := ⟨(.node 43741384703 (.node 39496545391 (.node 38647578633 (.node 37960343977 (.node 37439889213 (.node 37154043929 (.node 37150318591 (.leaf 2 0x3763a8b140) (.leaf 3 0x17fb18045086e0058164e40)) (.node 37154046977 (.leaf 2 0x17e05f4480) (.leaf 3 0x3b2c9c4888e7787040))) (.node 37446746109 (.node 37446524897 (.leaf 2 0xc888ccb840) (.leaf 3 0x127059438791c5540)) (.node 37947854551 (.leaf 3 0xa0c6e2ad15a658404e040) (.leaf 3 0x20df370c0c5b94292440)))) (.node 38344077857 (.node 38259120127 (.node 37964010621 (.leaf 2 0x4165ecb200) (.leaf 3 0x17bffc91ca0708b34440)) (.node 38261931843 (.leaf 3 0x4b36bd3e90aa542e2036580) (.leaf 3 0x8a14584cf10964440))) (.node 38348032341 (.node 38347642393 (.leaf 2 0x3548918c4b2c0) (.leaf 3 0xf3655c2888f79d49080)) (.node 38352641989 (.leaf 3 0x3a7c842c1aa8bb5500) (.leaf 3 0x126fbd90142787b4400))))) (.node 39184990337 (.node 38654656511 (.node 38649931773 (.node 38648389631 (.leaf 2 0x659358bfe8a34440) (.leaf 3 0x2b467cf469aa6bfffcaac0)) (.node 38654588919 (.leaf 3 0x8d20600817257e44056ad80) (.leaf 3 0xea94008e26ff07f4480))) (.node 38883294847 (.node 38879973073 (.leaf 2 0x8a67b908e280) (.leaf 3 0x3578e38a2812d338a1c0)) (.node 39180465581 (.leaf 3 0x10ed409a1b7f29535600) (.leaf 3 0x3756872c6659ba40d4a840)))) (.node 39489734377 (.node 39187623301 (.node 39186380833 (.leaf 2 0xc13379e173500) (.leaf 3 0x2b4726ed126a6d7793b55c0)) (.node 39191276911 (.leaf 3 0x130f6d2876ca11335500) (.leaf 3 0x1a2055bac2e10868de4e180))) (.node 39493484543 (.node 39491522221 (.leaf 2 0xf09230a8c0) (.leaf 3 0x48b88b2a08ff38a140)) (.node 39496112571 (.leaf 3 0x16400f2a97f008200) (.leaf 3 0x8dbe8061059111482d00)))))) (.node 41149267967 (.node 40490883479 (.node 40062506881 (.node 39863117577 (.node 39860326659 (.leaf 2 0x4b3ef060ea40) (.leaf 3 0x24ab54904fd3a4b040)) (.node 39964946017 (.leaf 2 0x1cc89355c0) (.leaf 3 0xb662a4d06cd0c5eeecb040))) (.node 40174703281 (.node 40169864963 (.leaf 2 0x11a349250419b35440) (.leaf 3 0xdeec9858311644835c0)) (.node 40487027681 (.leaf 3 0x1aa37f6088484be0b0c0) (.leaf 3 0x103b4d9692382840)))) (.node 41146134527 (.node 41144009279 (.node 40491115719 (.leaf 2 0x445646c89040) (.leaf 3 0x4468d8a65c90cd780810f74400)) (.node 41144087891 (.leaf 3 0x133803ba2b028c0) (.leaf 3 0x34e3265084aedca9c0))) (.node 41149176401 (.node 41146892263 (.leaf 2 0x160740a240) (.leaf 3 0x1226131502eb9c9940)) (.node 41149215517 (.leaf 3 0xa9648f0cd594670e754c0) (.leaf 3 0x153828f25a90255c0))))) (.node 41470746521 (.node 41467807769 (.node 41318019871 (.node 41314621693 (.leaf 2 0x285e3461b690b11e40) (.leaf 3 0x2d5481c8f1cf9d89980)) (.node 41464021471 (.leaf 3 0x27580169240a02c4c9c0) (.leaf 3 0x11f8fc511d94914355c0))) (.node 41470013577 (.node 41468175741 (.leaf 2 0x1b3a009840) (.leaf 3 0x7134c29ead0e0045030cd5cc0)) (.node 41470548761 (.leaf 3 0xf6ace79a7c43d569bf8f35580) (.leaf 3 0x4d3948102bd090c0)))) (.node 41797208171 (.node 41473195963 (.node 41472753151 (.leaf 2 0xcd34d0ea573440) (.leaf 3 0x24ebab01295c8ea5b349100)) (.node 41791946459 (.leaf 3 0x6a895c79433a638860c0) (.leaf 3 0xa199aca8e89c7040))) (.node 42373195783 (.node 42042223891 (.leaf 2 0x2690c8800) (.leaf 3 0x31c50d6c3b6aaa771b2500)) (.node 42707871387 (.leaf 3 0x92486a88a9aa21c9c8a00) (.leaf 3 0xa255bf97755baa15bd0f040))))))) (.node 51126526147 (.node 47305383067 (.node 44727969877 (.node 44378150251 (.node 44080171227 (.node 43743698301 (.leaf 2 0x344852d74b0c0) (.leaf 3 0x2b9804a1aa7eb748a840)) (.node 44085720969 (.leaf 2 0x20c39a2d124c40) (.leaf 3 0x44a61ba9d1003e1cbf4440))) (.node 44719851523 (.node 44378439691 (.leaf 2 0x491ffe0440fc0) (.leaf 3 0xefbccadaaa86f1520eb4400)) (.node 44723253961 (.leaf 3 0x22c59759070c0) (.leaf 3 0x34d0b087d2b4b8c0)))) (.node 46931361353 (.node 45823686113 (.node 45466666643 (.leaf 2 0x12f7a97d9e35480) (.leaf 3 0x11402d48e8bd98e800)) (.node 46930649471 (.leaf 3 0x395cf4a5c28ad5494e800) (.leaf 3 0x113191008e611275540))) (.node 46934906203 (.node 46933332569 (.leaf 2 0xf5e8ca040) (.leaf 3 0x72b341419b4c7880)) (.node 47300170773 (.leaf 3 0x1a031b5041f3416a88adce080) (.leaf 3 0xd549bfcd2c6b5f52476600))))) (.node 49928601953 (.node 49921923171 (.node 49538720201 (.node 49532633047 (.leaf 2 0x1d11093467c900c0) (.leaf 3 0x18180130a64054ba00)) (.node 49919639591 (.leaf 3 0x6fe192e6d3128c75480) (.leaf 3 0x751420a7dbe0a000))) (.node 49922703381 (.node 49922449433 (.leaf 2 0x7449cff49000) (.leaf 3 0xf85130721205e8e00)) (.node 49928144897 (.leaf 3 0x270a35dc34164cc0) (.leaf 3 0x230092cd7effc8280)))) (.node 49928994811 (.node 49928699893 (.node 49928607727 (.leaf 2 0x1470545600) (.leaf 3 0x9524444a9986940)) (.node 49928793853 (.leaf 3 0x100dd1ea41092d5d33a123b6780) (.leaf 3 0x11d5b8b5012e89e302406bc0))) (.node 50319058981 (.node 50318767571 (.leaf 2 0x5ab0ebc1db5580) (.leaf 3 0x1023548a8975480)) (.node 51011614039 (.leaf 3 0x27955f9c7423271e34eb4480) (.leaf 3 0x130544a48baaa40b800)))))) (.node 52239929473 (.node 51530825767 (.node 51136564097 (.node 51130655167 (.node 51130254881 (.leaf 2 0x5e427cb1c0) (.leaf 3 0x5ab5195e494c25e4a3440)) (.node 51130712063 (.leaf 2 0xfe846a00) (.leaf 3 0x2a22412853412117f5500))) (.node 51371835391 (.node 51136799809 (.leaf 2 0x9b87f5600) (.leaf 3 0x4bec0a04e34b77c91c0)) (.node 51529875731 (.leaf 3 0x1d524779497b5548b10fc3925c0) (.leaf 3 0x1fe8a464900fc7940)))) (.node 51606158203 (.node 51536068593 (.node 51533217803 (.leaf 2 0x473fd8b1c0) (.leaf 3 0x4c9004ac997f90f08eae80)) (.node 51539607551 (.leaf 3 0xd796be09a9f93bcb040) (.leaf 3 0x94082a1a04feee2605bc0))) (.node 51941408257 (.node 51935622861 (.leaf 2 0x1244e1db219db54c0) (.leaf 3 0xb9b20524a03180)) (.node 51942161407 (.leaf 3 0x1a2a882a495e5ec9980) (.leaf 3 0x1b4b220903f88140))))) (.node 53988154293 (.node 53545338367 (.node 52655080123 (.node 52654037629 (.leaf 2 0x189e00c080) (.leaf 3 0x1155879143140)) (.node 52660384633 (.leaf 3 0xb28f88540918d0a8c0) (.leaf 3 0x2fffa899518850b040))) (.node 53569110913 (.node 53562857503 (.leaf 2 0x32f70cc0c0) (.leaf 3 0xa6ae2eb8c0b046d700b0c0)) (.node 53751855319 (.leaf 3 0x15f19935b3849008940) (.leaf 3 0x24424afacb492b70de50e1c0)))) (.node 55288731307 (.node 54862387933 (.node 54855839617 (.leaf 2 0x13b7276a7b3400) (.leaf 3 0x9261e88889dd704b000)) (.node 55230172873 (.leaf 3 0x5d248099579dd4b34480) (.leaf 3 0xb65c547a154d6a7d39ab5500))) (.node 55294040947 (.node 55290480673 (.leaf 2 0xab368a800) (.leaf 3 0xd55b5bbca24f2900b1c0)) (.node 55297597951 (.leaf 3 0x856222590b5aaaf131e2400) (.leaf 3 0x1aa7369c26074ac4c4e240)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab22 : GoodC 55718679557 := ⟨(.node 74305591681 (.node 66043741801 (.node 59794815673 (.node 58326007681 (.node 55729717221 (.node 55729408981 (.node 55722595373 (.leaf 2 0x277cc4b74440) (.leaf 3 0x2b4b48944de3c3400)) (.node 55729618927 (.leaf 2 0x744d489212480) (.leaf 3 0x1c21908daa758b1f24c0))) (.node 56940990433 (.node 56504573921 (.leaf 2 0x1bb49d74f2c0) (.leaf 3 0x36650a63226c3f56b82840)) (.node 58319959611 (.leaf 3 0x32276f1fe927835df1e10e880) (.leaf 3 0x14174a85e48a94f8533440)))) (.node 58786523139 (.node 58773813897 (.node 58481114623 (.leaf 2 0x11c07f80e280) (.leaf 3 0x497056c9c15ae9adcd8c0)) (.node 58780895891 (.leaf 3 0x251d7b2c523f8ff5580) (.leaf 3 0x196ccafdba2716cd0789a0a200))) (.node 59240223487 (.node 58787252663 (.leaf 2 0x334dfc484d202c9d80) (.leaf 3 0x19a0fc616225c75124c90e9c0)) (.node 59244527487 (.leaf 3 0x34308e082f6fcb980) (.leaf 3 0x7449e20a8b101371914f080))))) (.node 62577803161 (.node 61723784223 (.node 61095381223 (.node 60265500747 (.leaf 2 0x375e0cc0e800) (.leaf 3 0x23237bf79ee88a8e649840)) (.node 61573448087 (.leaf 3 0x208dfc4ba0b0570b100) (.leaf 3 0x85561da50b490183328ce280))) (.node 62209441377 (.node 62195034243 (.leaf 2 0x396f48c468c80) (.leaf 3 0xd4eed9505bb754b880)) (.node 62576426797 (.leaf 3 0x4909070ac6789880) (.leaf 3 0x267117e0150cd85a00)))) (.node 63559606573 (.node 62989647313 (.node 62580334489 (.leaf 2 0xd30f2440) (.leaf 3 0xa0bd094980b210a080)) (.node 63065171613 (.leaf 3 0x6a98eff68bb443c45368d000) (.leaf 3 0x34433b8d8d380063028c24440))) (.node 63559897493 (.node 63559819993 (.leaf 2 0x26a87280) (.leaf 3 0x3448d42c213188880)) (.node 63563665133 (.leaf 3 0x5f1bfca2aade6c6800) (.leaf 3 0x16a9f0a4279d49290000)))))) (.node 68715241471 (.node 66917363809 (.node 66565878679 (.node 66560906883 (.node 66504375841 (.leaf 2 0x1f4fc2cb980) (.leaf 3 0x6aafe100985fba400d100)) (.node 66563350561 (.leaf 2 0x2a9863fca800) (.leaf 3 0x1ab3bfe2487c2b00))) (.node 66570754051 (.node 66567413777 (.leaf 2 0x431908ab4400) (.leaf 3 0x1ac7a89c90e004443400)) (.node 66571802593 (.leaf 3 0x1b3a67bd14b54b7a50009a80) (.leaf 3 0x491c71f87ce21d000934600)))) (.node 68705854079 (.node 67091894801 (.node 67084992511 (.leaf 2 0x22ea6738e000) (.leaf 3 0x66ecbeab0b8bcfc7140)) (.node 67092086783 (.leaf 3 0x5fd63ce8dee4a3440) (.leaf 3 0xbc74d1e1d481f01714f840))) (.node 68710170691 (.node 68706353251 (.leaf 2 0x1bfb88800) (.leaf 3 0x1a25820100d82449980)) (.node 68715180031 (.leaf 3 0x1b21c02aa6de232d366c0) (.leaf 3 0x16aa5f20419f00c5b25bc0))))) (.node 69255688193 (.node 69245697539 (.node 68970999313 (.node 68718821377 (.leaf 2 0x3560fe0212500) (.leaf 3 0x666079c705bffff911b257c0)) (.node 69242169301 (.leaf 3 0x276649a4702e727418b5580) (.leaf 3 0xad9fe0a8943080))) (.node 69247628581 (.node 69247497211 (.leaf 2 0x28403f2af6700) (.leaf 3 0x65750f5abb47900)) (.node 69247893461 (.leaf 3 0x11d5b7a0112c5e8e9b05040) (.leaf 3 0x1adfa045f35943180)))) (.node 71976624127 (.node 70402678347 (.node 69255818103 (.leaf 2 0xabf54473540) (.leaf 3 0x1b37000160b3664fe0c884f3540)) (.node 70950592473 (.leaf 3 0x204c71073c0519d0a0c0) (.leaf 3 0x39d9d131e0726c93b1a6c40))) (.node 73725771733 (.node 71984207017 (.leaf 2 0x6abe25f54b900) (.leaf 3 0x9fcef0abe8f8167070c0)) (.node 74300086699 (.leaf 3 0x423d9110828e159eb5600) (.leaf 3 0x1e07fa969b32199494354c0))))))) (.node 80354001407 (.node 77766541183 (.node 76687176451 (.node 75336383737 (.node 74891741193 (.node 74307947523 (.leaf 2 0x50d724a34600) (.leaf 3 0x109a7623d1a6c047609000)) (.node 74893049841 (.leaf 2 0x43ffe8a840) (.leaf 3 0x6082373604d189240))) (.node 75925552903 (.node 75889880419 (.leaf 2 0x164d32afe0b000) (.leaf 3 0x71a4644c0239ec71935500)) (.node 76211084023 (.leaf 3 0x1c78df142dad1f8b880) (.leaf 3 0x644f7536c5da244a9bf54e900)))) (.node 77299556303 (.node 76705280549 (.node 76695775391 (.leaf 2 0x7ffa00b100) (.leaf 3 0x105ed8c63344775e4f3500)) (.node 76705431533 (.leaf 3 0x24b20202259b34874480) (.leaf 3 0xc7f98e03bd1a344d09ce8e080))) (.node 77309190141 (.node 77299900407 (.leaf 2 0x124780b91f5500) (.leaf 3 0x2d56fffdca3aa5ee0062ef6600)) (.node 77752301833 (.leaf 3 0x4540240216008880) (.leaf 3 0x4dbb6a0bad9945ce0a100))))) (.node 78986957311 (.node 78372986953 (.node 78369934213 (.node 77770562137 (.leaf 2 0x19ab6b8b280) (.leaf 3 0xd58f9067444750994cf0c0)) (.node 78369960607 (.leaf 3 0x7d0b2c15079c0) (.leaf 3 0x4209f01631bc87940))) (.node 78382479361 (.node 78375247491 (.leaf 2 0x1aa61bb6cab4480) (.leaf 3 0x1d5f9890fe05495b5500)) (.node 78781371521 (.leaf 3 0x1240000076d56ab2c8200) (.leaf 3 0x6684d9bf2a17cd6b04e0c0)))) (.node 79726102913 (.node 78992225141 (.node 78987058049 (.leaf 2 0x3551a007280) (.leaf 3 0x8dfad26ea98fe4acb8c0)) (.node 78995369623 (.leaf 3 0x6454e4827f48c5b34c0) (.leaf 3 0xb55200071c3ad09344c0))) (.node 79726392743 (.node 79726235669 (.leaf 2 0x91c9040) (.leaf 3 0x8ca64966cbc38c0)) (.node 80347810841 (.leaf 3 0xc695509801165d3e1e455c0) (.leaf 3 0x7bbf05c5dffe4b3440)))))) (.node 82945921733 (.node 82298534411 (.node 82287957313 (.node 82098251593 (.node 80354373763 (.leaf 2 0x125c84589080) (.leaf 3 0x19a34d038ab2f08a4440)) (.node 82278893561 (.leaf 2 0x582d740e040) (.leaf 3 0xac7484c4c08bc5b34c0))) (.node 82293804667 (.node 82288044847 (.leaf 2 0x1d56e0748200) (.leaf 3 0x2f1540547fe248880)) (.node 82297854677 (.leaf 3 0x3551267295b55810c0) (.leaf 3 0x5ca544dd559ff88080)))) (.node 82936351479 (.node 82929561401 (.node 82513257943 (.leaf 2 0xeaab1c5a40) (.leaf 3 0x7088e29d35edb540d880)) (.node 82935955903 (.leaf 3 0xa6f8774476b4e4f3400) (.leaf 3 0x33530963cd5a9bb48100))) (.node 82941493119 (.node 82940002303 (.leaf 2 0x1172a10ab45c0) (.leaf 3 0x3aaad0f0885b2872c0)) (.node 82945529859 (.leaf 3 0x88741858225ad8a800) (.leaf 3 0x2346709688b4e249a00))))) (.node 85411431353 (.node 83594574321 (.node 82946397593 (.node 82946305201 (.leaf 2 0x9249c16765c0) (.leaf 3 0xc640089e89c734540)) (.node 83583919389 (.leaf 3 0x1f95d77c11e39a999275500) (.leaf 3 0x49105b45971364148b8c0))) (.node 84746139307 (.node 84083563891 (.leaf 2 0x1ca231fe763400) (.leaf 3 0x10dd0889607172836540)) (.node 84749178847 (.leaf 3 0x32072b164442549980) (.leaf 3 0x1c252b65c49cdd8a9c0)))) (.node 88171609821 (.node 87487377213 (.node 87482769281 (.leaf 2 0xf57ddd9cf880) (.leaf 3 0xc872970ec3840)) (.node 88160762889 (.leaf 3 0x8fd35d70f3a59e84b080) (.leaf 3 0x9e6c58e2dd564747ecc040))) (.node 88757108833 (.node 88756873921 (.leaf 2 0x2493a0554b940) (.leaf 3 0xd966014440a546b4440)) (.node 89439862753 (.leaf 3 0xb6695d9e8b0508e53e8f100) (.leaf 3 0x1246060c153180094b880)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab23 : GoodC 89455431883 := ⟨(.node 113293376831 (.node 103065911321 (.node 99856655363 (.node 93861712001 (.node 91619546497 (.node 91608668149 (.node 89455751071 (.leaf 2 0x86f5526b6640) (.leaf 3 0x8c08d4203e82c01d2540)) (.node 91608841801 (.leaf 2 0x1d430c0) (.leaf 3 0x69c9d267f87a5580))) (.node 92329820203 (.node 92313397303 (.leaf 2 0x53d514a200) (.leaf 3 0x344cfd10283493094c100)) (.node 92341796863 (.leaf 3 0x52a5bc08004ed58656f54c34400) (.leaf 3 0x8325f25245a8ef0c27c57c0)))) (.node 99077446703 (.node 94600789707 (.node 93864640197 (.leaf 2 0x12246d5bca840) (.leaf 3 0xeaa45c178b896fb60c8f080)) (.node 99061719199 (.leaf 3 0x1b0194619e01912f66c0) (.leaf 3 0xb5694470281cae2c8c040))) (.node 99843655881 (.node 99458311063 (.leaf 2 0x217d5f3f40e45540) (.leaf 3 0x7a780079c03f07368d4e040)) (.node 99845657057 (.leaf 3 0x42bfde50343fbc128103cdd40) (.leaf 3 0x1d531b391173b4efbcb880))))) (.node 102273100889 (.node 101227583713 (.node 99857582589 (.node 99857200899 (.leaf 2 0x744978009200) (.leaf 3 0x17768f2417bc6080)) (.node 100613746657 (.leaf 3 0x3a3118a3883b1636600) (.leaf 3 0x6a926edfc603104081835440))) (.node 102260891713 (.node 102024560299 (.leaf 2 0x53a3ecc24440) (.leaf 3 0x36f64d69c29f807cb9c0)) (.node 102272997377 (.leaf 3 0x1aaff8dc8a1e807280) (.leaf 3 0xfe1c524b88800)))) (.node 102743670751 (.node 102541560137 (.node 102273189377 (.leaf 2 0x34a687900) (.leaf 3 0x1ece3e49228a0bb93096b11f00)) (.node 102693137143 (.leaf 3 0x8576352c00991d70e0c0) (.leaf 3 0xd117a815134b65e29d0934400))) (.node 103059784101 (.node 103057326241 (.leaf 2 0x3447d70648d100) (.leaf 3 0x345b37a49745031c6292480)) (.node 103062235169 (.leaf 3 0x1ed12244079252480) (.leaf 3 0xcd268001309eaee23084b140)))))) (.node 107130344383 (.node 103884389333 (.node 103078920187 (.node 103072900213 (.node 103066238971 (.leaf 2 0x41f79c9840) (.leaf 3 0x5147cfeb97b5577fc49200)) (.node 103072923521 (.leaf 2 0x25495bb6147980) (.leaf 3 0x4ffff22eac240100b840))) (.node 103871245567 (.node 103199686657 (.leaf 2 0x2dd27f573f54cc1a4e40) (.leaf 3 0x7388eabe3c07a7d04c100)) (.node 103883727219 (.leaf 3 0x186528a189b03903e080c0) (.leaf 3 0x227ab7788bcd922454a040)))) (.node 105303225697 (.node 104493298561 (.node 104479457791 (.leaf 2 0x744808509040) (.leaf 3 0x266c9ae304e34e24366c0)) (.node 104503083007 (.leaf 3 0x1a94facba88fc7240) (.leaf 3 0x18fa2a68a7842360949b253c0))) (.node 105323167231 (.node 105310383943 (.leaf 2 0x393ecb8b900) (.leaf 3 0xd6ea6ca85ab1b4b34580)) (.node 106300601089 (.leaf 3 0x166fbc189e2800400ba40) (.leaf 3 0x222f741e6e78c5ed8ca8c0))))) (.node 110588657561 (.node 109717968013 (.node 107964092413 (.node 107138160643 (.leaf 2 0x2c11c49940) (.leaf 3 0x744617fd008f0aff7ff89840)) (.node 107976136673 (.leaf 3 0x4680780c1b87049080) (.leaf 3 0x34ea1228cf85ada49000))) (.node 110574595589 (.node 109725089791 (.leaf 2 0x25936a4bb4540) (.leaf 3 0x26cf49f65161e9285a760aa00)) (.node 110580750403 (.leaf 3 0x66d7d02e810a34a080) (.leaf 3 0x4738f261c98e14cc0b980)))) (.node 111450955773 (.node 111434132651 (.node 110594672641 (.leaf 2 0x6adb35840b8c0) (.leaf 3 0x1d71a759c34b1dbff3b0b6ae40)) (.node 111445190729 (.leaf 3 0xc891ffb098983710b040) (.leaf 3 0x3a86854daaf18b0c0))) (.node 111458904573 (.node 111456355921 (.leaf 2 0x59087040) (.leaf 3 0x435c012a79f35ca080)) (.node 111459237501 (.leaf 3 0x89c0b61a1789900) (.leaf 3 0x688d60240ac04840))))))) (.node 133093126273 (.node 118489051061 (.node 117554971101 (.node 116643660031 (.node 116628477321 (.node 113896455943 (.leaf 2 0x6d7b514f000) (.leaf 3 0xd1320cb8e9bebfc4f100)) (.node 116637775867 (.leaf 2 0xfff47800) (.leaf 3 0x1ad4eb2a205a3c2c26540))) (.node 116655247361 (.node 116643692531 (.leaf 2 0x5f610f35740) (.leaf 3 0xd66e28432dc18c140)) (.node 117547123269 (.leaf 3 0x211a50dd3a3c4daca2c0) (.leaf 3 0xc2680e587c7272636540)))) (.node 117570199051 (.node 117561221859 (.node 117559142499 (.leaf 2 0x24580b150e4cc0) (.leaf 3 0xa81552ad1224aa8a74400)) (.node 117562857457 (.leaf 3 0xbb5f444887ce14354c0) (.leaf 3 0x1936d092e284f1c36600))) (.node 118474566663 (.node 117573804599 (.leaf 2 0x26db3ecb180) (.leaf 3 0x68991b690b86abd6508f140)) (.node 118487195201 (.leaf 3 0x187f49302be548b840) (.leaf 3 0xea93700e0926496378a900))))) (.node 126126175103 (.node 123447803709 (.node 122192671201 (.node 119575416911 (.leaf 2 0xe898ed98533400) (.leaf 3 0x6a8c4b92c1cfb442f3bf3b0f080)) (.node 123432263673 (.leaf 3 0x42e9c618012a81118f840) (.leaf 3 0x9f3f7e5c57064a5b3500))) (.node 124407250943 (.node 123447918091 (.leaf 2 0xf0088568e40) (.leaf 3 0x4d99ffd50a0b0675700f200)) (.node 125152825783 (.leaf 3 0x8b83d93678552630598c100) (.leaf 3 0xcd0c3ba7de3c410be18c1c0)))) (.node 126147122209 (.node 126133424359 (.node 126131242147 (.leaf 2 0x7a5089a00) (.leaf 3 0x1a87f64c11e3a4aa40)) (.node 126135339983 (.leaf 3 0x345ef3fc28090ac4a100) (.leaf 3 0x16a11b0fffb8607d89f4a840))) (.node 127119587349 (.node 126640051679 (.leaf 2 0x9544d31ceb4400) (.leaf 3 0x2fd1d84c590f2844e840)) (.node 132102755479 (.leaf 3 0x1a2e4f02f7f10b4456ae09180) (.leaf 3 0x2a7e01243c5fd694a000)))))) (.node 137430300577 (.node 134183117801 (.node 133127184451 (.node 133119066211 (.node 133094109193 (.leaf 2 0x821c49b4400) (.leaf 3 0x238a4c9c9cc680b4c000)) (.node 133126439011 (.leaf 3 0x4be69e4b80475c934400) (.leaf 3 0x7807890a7ff01bb6780))) (.node 133630394111 (.node 133143444991 (.leaf 2 0xd98e8ff7cc240) (.leaf 3 0x1244add995060291823a0ab6667c0)) (.node 134166376621 (.leaf 3 0x340d87c0be973a53d2e4a140) (.leaf 3 0x387e92c692fec4c000)))) (.node 137413583897 (.node 136347525247 (.node 134183133269 (.leaf 2 0x182940) (.leaf 3 0x7d1ac9c45bdf589140)) (.node 137412478067 (.leaf 3 0x365f6c851309fbf00a01a4dc0) (.leaf 3 0x1006249943b02c9e4fff8589000))) (.node 137422045183 (.node 137420996737 (.leaf 2 0x394e080c0) (.leaf 3 0x15f0002624a7bff409a80)) (.node 137429516253 (.leaf 3 0x23dfb0a0a800465da24fc0) (.leaf 3 0xbfff890b03000))))) (.node 138512678911 (.node 137958973441 (.node 137791268863 (.node 137430482941 (.leaf 2 0x5f81636580) (.leaf 3 0x26c94f5fff1368dd6800cb8c0)) (.node 137925221443 (.leaf 3 0x2d92de419f940fdc1304d980) (.leaf 3 0x103cdd3307e7086cc040))) (.node 138507411233 (.node 137975824351 (.leaf 2 0x1e20decc24440) (.leaf 3 0x27f33c97453bc7c109d9253c0)) (.node 138512276647 (.leaf 3 0x40ec6f453fde7cb180) (.leaf 3 0x19a4fc2b18060b09f4a5b091c0)))) (.node 147450633601 (.node 143953247329 (.node 141900546331 (.leaf 2 0xcd30fa87d81034640) (.leaf 3 0x3f7ad117cd237dc4a100)) (.node 147432981613 (.leaf 3 0x12753ea2a4124b0fa94b140) (.leaf 3 0x1a7175160e0c028b800))) (.node 148608630727 (.node 148584874111 (.leaf 2 0x5bc3fca100) (.leaf 3 0xbee9772e2dd8d1305c0)) (.node 149760182657 (.leaf 3 0x429869d4af08b100) (.leaf 3 0x450c68adaace9ecf8c880)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab24 : GoodC 149786098941 := ⟨(.node 199714938881 (.node 165251287393 (.node 156739961347 (.node 153409690383 (.node 151827880759 (.node 150670332289 (.node 149786376189 (.leaf 2 0xe551c45040) (.leaf 3 0x2133085049f46f4580)) (.node 150680274331 (.leaf 2 0x1045ad0c100) (.leaf 3 0x26cd903887dc7100))) (.node 151866198313 (.node 151849919743 (.leaf 2 0x13494ccb1c0) (.leaf 3 0x90ee26311b88a040)) (.node 153391307133 (.leaf 3 0x831af87a3e11a33088dca34480) (.leaf 3 0x19a67e0002e653cd04c0c0)))) (.node 154618527549 (.node 154597630211 (.node 153409692621 (.leaf 2 0x16ab6e85b4540) (.leaf 3 0x5000083454570c15482c40)) (.node 154599743513 (.leaf 3 0x19fde4cd4bdd8a840) (.leaf 3 0x222944c620faa8c840))) (.node 155533180927 (.node 155521692439 (.leaf 2 0x1aac901809ac0) (.leaf 3 0xa790d802a2bfe63d0a840)) (.node 156736405723 (.leaf 3 0x96a9d4a89fc00000b940) (.leaf 3 0x2e3054a04e0cf8b0c0))))) (.node 160113111409 (.node 157340397553 (.node 156751140523 (.node 156745971841 (.leaf 2 0x2f03900) (.leaf 3 0x42cd995f8c5ac2c1f20b05680)) (.node 156765068191 (.leaf 3 0x4fe26df930476acca080) (.leaf 3 0x127f6c0026981830a100))) (.node 157972929537 (.node 157378224167 (.leaf 2 0x28dd720c980) (.leaf 3 0xb8f09280127aeac3c6a8aec0)) (.node 157985406463 (.leaf 3 0x643f9f8c22b44c7fca8c0) (.leaf 3 0x8b7426c03e57a930a240)))) (.node 164560748047 (.node 160708190177 (.node 160696116401 (.leaf 2 0x50e429cf080) (.leaf 3 0x565cb2665d26a4c040)) (.node 160708818943 (.leaf 3 0x4a856445c2980) (.leaf 3 0x74936cad180ad066981e692b5580))) (.node 164596080641 (.node 164576089567 (.leaf 2 0x1d298d4c1c0) (.leaf 3 0x2612fe0b97fde49100)) (.node 164596862449 (.leaf 3 0x1d0fe4133574770088c0) (.leaf 3 0x6f07756e4b509040)))))) (.node 178911502141 (.node 167167839353 (.node 165882194651 (.node 165865274009 (.node 165299093503 (.leaf 2 0x5c7f40b840) (.leaf 3 0xe6af0d8e52b04c60f24ea00)) (.node 165871964569 (.leaf 2 0xcc2bccb840) (.leaf 3 0xb54cbe730b1aa95d6c89c0))) (.node 165891845887 (.node 165888917503 (.leaf 2 0xbeae60b840) (.leaf 3 0x4cdadf51c505d6010a880)) (.node 165892795391 (.leaf 3 0xe977f1485cdd832049900) (.leaf 3 0x15a332ce80e81f1c59b82633540)))) (.node 174977913569 (.node 168168917281 (.node 167189148519 (.leaf 2 0x1d12ae6590c100) (.leaf 3 0x9a65d6d879d54890674500)) (.node 169493081983 (.leaf 3 0x17923f286aa9dbb586cf800) (.leaf 3 0x8d8b786148c572f010980))) (.node 176355802751 (.node 176353574911 (.leaf 2 0x8e3e8e7574488c0) (.leaf 3 0x108de929373bf28a900)) (.node 177513775147 (.leaf 3 0x2c9a079cfc336aa87e47a14f9c0) (.leaf 3 0x562c3de664923c50258f840))))) (.node 189200728543 (.node 183240753151 (.node 183218114593 (.node 183207262207 (.leaf 2 0x1707c1335480) (.leaf 3 0x6ffef2406935361b44c180)) (.node 183218360323 (.leaf 3 0xd145516445ffc6880) (.leaf 3 0x8614d25507f3600c980))) (.node 187728332489 (.node 184660697131 (.leaf 2 0x12493e9bf8a7d556c0e4fc0) (.leaf 3 0x4a92b75b9af2c06d01caa500c0)) (.node 187733409789 (.leaf 3 0x6684cb7d2a5ced7ca0c0) (.leaf 3 0x4868a1222ee330c8fb4400)))) (.node 199145684609 (.node 190680818219 (.node 189219518471 (.leaf 2 0x193be0a380) (.leaf 3 0x16ea1e627c9d77f0a940)) (.node 198154161983 (.leaf 3 0xaf299885210e94804bf4400) (.leaf 3 0x492654b93755d94424f3440))) (.node 199690836001 (.node 199678214363 (.leaf 2 0x1f3f8784e8c0) (.leaf 3 0x344258018b04cd947f689840)) (.node 199712833531 (.leaf 3 0x1a3dffc8faa88ddfd0c840) (.leaf 3 0x49371ff45515d5bd801c9980))))))) (.node 215936182151 (.node 206156857341 (.node 204546208001 (.node 202475437441 (.node 199715407779 (.node 199715167461 (.leaf 2 0x1b9cf2476740) (.leaf 3 0x6a9c2f89228c68e0e4cc0)) (.node 199715979171 (.leaf 2 0x3150b8a040) (.leaf 3 0xd39703190b73ebfccf8c0))) (.node 204521805857 (.node 204059574241 (.leaf 2 0x2c9cbb8cbd00f800) (.leaf 3 0x36683600932a77140d40e800)) (.node 204542013857 (.leaf 3 0xcfbfc1427ddc1275500) (.leaf 3 0x19a83d61e765bf40c4b040)))) (.node 206123247881 (.node 205367803903 (.node 204546253467 (.leaf 2 0x1537f20765c0) (.leaf 3 0xbf17a011e1b347bac8a866acc0)) (.node 205621428223 (.leaf 3 0xf944222e0c2004e1c0) (.leaf 3 0x9d04a961b2bb040000eb40))) (.node 206133264223 (.node 206131626059 (.leaf 2 0x16cbddaf80b900) (.leaf 3 0x366e0028914ffe689800)) (.node 206145847101 (.leaf 3 0xcb3f305e14d5c698140ba40) (.leaf 3 0x18f93e272ae2200c662266c80))))) (.node 210605402167 (.node 207742491633 (.node 206158430111 (.node 206157807103 (.leaf 2 0x13a3a0476680) (.leaf 3 0xd9a7fe52491c03ec8280)) (.node 206374432273 (.leaf 3 0x363c4068424f044cac0) (.leaf 3 0x2e6cdc76828444b3f4a1fa5580))) (.node 208986307489 (.node 207742557661 (.leaf 2 0xa031c8880) (.leaf 3 0x3779ff9768a9811113324c0)) (.node 209008675639 (.leaf 3 0x267e052c55c07bcc1c0) (.leaf 3 0x6f92ae0b3f6aa13ee898c0)))) (.node 214234968733 (.node 210631777963 (.node 210616450999 (.leaf 2 0x1441253036540) (.leaf 3 0xd8d320b81d3d38b0c0)) (.node 212603295391 (.leaf 3 0x355f424ec087cabc17a8cb46c0) (.leaf 3 0x2a92ec89d10bc8f4b0f8c0))) (.node 214261941151 (.node 214253236501 (.leaf 2 0x2dff04cc040) (.leaf 3 0x4411c45138c1752f24c0)) (.node 214277729209 (.leaf 3 0x383fc85aa7bfff8988568d80) (.leaf 3 0x3442173daaa7ed5e55119385500)))))) (.node 233299623549 (.node 221175884287 (.node 220920563713 (.node 219444442111 (.node 219414174211 (.leaf 2 0xf6b024c040) (.leaf 3 0x1a234a4649a2672e86cc880)) (.node 219450179551 (.leaf 2 0x37ffc4b040) (.leaf 3 0xc4f09a981969df96855c0))) (.node 221160490367 (.node 221148627253 (.leaf 2 0x115f22019cb5540) (.leaf 3 0x402732616176c8c100)) (.node 221163603943 (.leaf 3 0x1137fe493f0604a900) (.leaf 3 0x21abb230b49709fa3d0b980)))) (.node 222896302549 (.node 221190815641 (.node 221177315199 (.leaf 2 0x4f3d89535540) (.leaf 3 0x33ffcb28968b108c180)) (.node 221956054087 (.leaf 3 0x15276363400656b733c1648f00) (.leaf 3 0x6ca82dcb0b8ef6e4fd4f0c0))) (.node 222918585493 (.node 222917812181 (.leaf 2 0x1ab2c44b880) (.leaf 3 0x40e8ccd433620a200)) (.node 227776650113 (.leaf 3 0x6eabfee260e41a589d50a40) (.leaf 3 0x4914991f06408d8935d50900))))) (.node 241005904787 (.node 235111180289 (.node 234536419673 (.node 233310791863 (.leaf 2 0xb46181745e8e00) (.leaf 3 0x15b02f40d8323f7ec0f180)) (.node 235094695007 (.leaf 3 0xe8a04eadb89e37c88c98c0) (.leaf 3 0x86051aa3a294a9875600))) (.node 235147602117 (.node 235123963903 (.leaf 2 0x5aa83f800a880) (.leaf 3 0x3ee088944794b340)) (.node 236960871933 (.leaf 3 0xafc33561f0be39d2b504c40) (.leaf 3 0x105c528c28020dfe30ca00)))) (.node 248837765199 (.node 247192334273 (.node 244384411879 (.leaf 2 0x6b004d4d100) (.leaf 3 0x6d198fd462a52b37a6b10040)) (.node 248820006909 (.leaf 3 0x3c63be193bd7cc288f880) (.leaf 3 0x1ec1ee0c7aa97c4e26965c0))) (.node 250310351671 (.node 250296737023 (.leaf 2 0x1aa3a0f5ca880) (.leaf 3 0x121f46061043504a900)) (.node 251987755009 (.leaf 3 0x9250d340943e3aa40d4c345c0) (.leaf 3 0xb7fc225cd57db6db8ce100)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab25 : GoodC 252247890229 := ⟨(.node 315947662273 (.node 277025390589 (.node 268366761967 (.node 266269684831 (.node 264206520481 (.node 253280078977 (.node 252263751841 (.leaf 2 0xa73fccbb4400) (.leaf 3 0x63948f1b68e930f0769eb5500)) (.node 254238479023 (.leaf 2 0x55b2400c08f140) (.leaf 3 0x227d7717e4421395a8c344c0))) (.node 266239197151 (.node 265983881809 (.leaf 2 0xa1ebc8140) (.leaf 3 0x45e1be13602706d64e34440)) (.node 266254409857 (.leaf 3 0x45afdc2b2524807530365c0) (.leaf 3 0x6c403230687ec0a140)))) (.node 267242418241 (.node 266286161923 (.node 266281682977 (.leaf 2 0xbc218a2c0) (.leaf 3 0x14d5db07c424c806fc4b980)) (.node 266286886903 (.leaf 3 0x16ceedf0099aa4ff3ff89180) (.leaf 3 0x1c10000a9ab20106a46c0))) (.node 268358140223 (.node 268307023323 (.leaf 2 0xfb12e4c3d2440) (.leaf 3 0x1aae848965ba2547754cc9c0)) (.node 268366761769 (.leaf 3 0x4b2c38970f1de2533400) (.leaf 3 0x60440d431aa4fc0))))) (.node 274842779647 (.node 272730423169 (.node 272678404477 (.node 268367266933 (.leaf 2 0x6fce098c0) (.leaf 3 0x215403fcc56204cdcf5d07040)) (.node 272696870911 (.leaf 3 0x7c01ad13fbbf04c040) (.leaf 3 0x1364cffc3dab5e81f04ca40))) (.node 274827034723 (.node 274826004447 (.leaf 2 0xde7000de3f03a6bc0) (.leaf 3 0xfff7098fe1ea46c40)) (.node 274842255427 (.leaf 3 0x1aae7003267c48140c200) (.leaf 3 0x9fff2248e0c365c0)))) (.node 276991533061 (.node 275816000737 (.node 274852660351 (.leaf 2 0x5043b40) (.leaf 3 0x5f00815e88c27704bb00)) (.node 276974657429 (.leaf 3 0x5e3be32f3c802ba5b8e000) (.leaf 3 0x16aa002692a5c3e15cc040))) (.node 277024553941 (.node 276991574011 (.leaf 2 0x13e488200) (.leaf 3 0xf5600fde05c6c3808ccb4600)) (.node 277024857853 (.leaf 3 0x161dd5357548140) (.leaf 3 0x23347603e114407f1a5ba4fc0)))))) (.node 306821725823 (.node 297224067457 (.node 294880630783 (.node 287913331969 (.node 283801015313 (.leaf 2 0x21f9982cd0a00) (.leaf 3 0x117b20fac3ed12fcd860c080)) (.node 287914969057 (.leaf 2 0x704710a880) (.leaf 3 0x468e277f7007a11164251332400))) (.node 294903086977 (.node 294901684897 (.leaf 2 0x1137b0881c0) (.leaf 3 0xb5583fef28d169a058a000)) (.node 297202047403 (.leaf 3 0x42aa2071b312068afc3900) (.leaf 3 0x4a5698a1aa27bf610cb4540)))) (.node 303677907163 (.node 301329529729 (.node 299569248767 (.leaf 2 0x27c7618b940) (.leaf 3 0x345e8a3c5087da29605f85b3500)) (.node 303619320283 (.leaf 3 0x5d1d36153e6e4a8ecc000) (.leaf 3 0x8cbcd60bb440a1a728d080))) (.node 306782675139 (.node 303701343709 (.leaf 2 0x928c0f64cc800) (.leaf 3 0x137a08b3011acdfc4900c0)) (.node 306819380391 (.leaf 3 0x335b3fe26991d03709840) (.leaf 3 0x3553defc4cd64d2b6f71535440))))) (.node 313477531903 (.node 311010690271 (.node 309198713781 (.node 309186705507 (.leaf 2 0x4be29444784fc0) (.leaf 3 0x744e90824cd565c6f38c080)) (.node 309235286013 (.leaf 3 0x334e0119ac2df80a68164c80) (.leaf 3 0x921fffb9415000c9880))) (.node 311076497257 (.node 311063857537 (.leaf 2 0x1a263120a0680c6ae80) (.leaf 3 0x106b06282ce07254164d80)) (.node 313439082967 (.leaf 3 0x2ab03188191a024ab09cb8c0) (.leaf 3 0x180011f9ab558e3354b0c0)))) (.node 313502263937 (.node 313479923709 (.node 313479533541 (.leaf 2 0x7cbb58a8c0) (.leaf 3 0x688ba541209e5c40164d80)) (.node 313496582281 (.leaf 3 0x23586d2fc5c8d484198f5540) (.leaf 3 0x4bf9ac2a423f1d36680))) (.node 314678402431 (.node 313509249021 (.leaf 2 0x3552adcb840) (.leaf 3 0x207cd6e71f930c8fee0cb4400)) (.node 315931037963 (.leaf 3 0x1b2aead0c987835496414e800) (.leaf 3 0xd139f535172e8a44cba00))))))) (.node 399429623811 (.node 352685991981 (.node 329140563841 (.node 318888493103 (.node 315972363493 (.node 315948222853 (.leaf 2 0x744645d490c0) (.leaf 3 0xb7e44501736a8960f0c840)) (.node 315978237287 (.leaf 2 0x52d6b497b54c0) (.leaf 3 0x2924be50d535a1c82f50080))) (.node 321393518591 (.node 321384122849 (.leaf 2 0xea91460e0b900) (.leaf 3 0x5aac604094cd73e9fca000)) (.node 321416708993 (.leaf 3 0x20bbfb2a1ac8b5010c8c0) (.leaf 3 0x9d1d1bf2e0094202794b8a90080)))) (.node 331783602987 (.node 329193724771 (.node 329175256989 (.leaf 2 0x4a6bfcc000) (.leaf 3 0x3666499329d12f3ba78c080)) (.node 330597241159 (.leaf 3 0x4366e40c0d2c79389b4480) (.leaf 3 0x1910481474346aa044c9674fb4540))) (.node 334344486909 (.node 331784017923 (.leaf 2 0x6498446266c40) (.leaf 3 0x7386648afff2ca980)) (.node 336337808551 (.leaf 3 0x18d40d7b33f4605cc880) (.leaf 3 0xd54969dd0074406aae76a035500))))) (.node 366480965503 (.node 357821601793 (.node 355027517401 (.node 354984262471 (.leaf 2 0x27eed2df0c980) (.leaf 3 0x9016920a001389a05440)) (.node 357757992841 (.leaf 3 0x880d00a082497ffc7800) (.leaf 3 0x2d5be9ba44d102494354c0))) (.node 366434148547 (.node 357823053823 (.leaf 2 0xaaece8a980) (.leaf 3 0x593355304a0c0025ac011100)) (.node 366478704811 (.leaf 3 0x54de54d344554fca000) (.leaf 3 0x47ffac54aa546844c0)))) (.node 396308323841 (.node 369366460927 (.node 369300078463 (.leaf 2 0x2495f080fca380) (.leaf 3 0x22bf545047fc204c8c0)) (.node 378400273077 (.leaf 3 0x39546ca0fbab2d4a368f50ac0) (.leaf 3 0x82aefa1208c22c3bb98a800))) (.node 399379317033 (.node 396309055487 (.leaf 2 0xad40490c0) (.leaf 3 0x66886bd823236b8ef0090140)) (.node 399424460819 (.leaf 3 0x2490e3d696254d9bf407b4680) (.leaf 3 0x7dffd9318d4fe0b840)))))) (.node 412312797191 (.node 409092416129 (.node 408076852819 (.node 399431956991 (.node 399430334921 (.leaf 2 0x279b658ff8a140) (.leaf 3 0x2d5697699305e8e2830c0)) (.node 402550935509 (.leaf 2 0x6b3375c50180) (.leaf 3 0x1244fea1b774011bf3c8ad00c0))) (.node 409043014403 (.node 408097437697 (.leaf 2 0x64b364cb4400) (.leaf 3 0x570e4c42784968800c940)) (.node 409045696509 (.leaf 3 0x19d00a07ff9f9575580) (.leaf 3 0x8028d1302243022352440)))) (.node 412241362943 (.node 409094830271 (.node 409094330369 (.leaf 2 0x202e6f2fa9c8840) (.leaf 3 0x13f000902e6d017fc9000)) (.node 410738229247 (.leaf 3 0x1002f9f01f3bd847940) (.leaf 3 0x13769ed04f26c501001d354c0))) (.node 412265717859 (.node 412262990211 (.leaf 2 0x3ffbf817f5500) (.leaf 3 0x2468e400102843fd80a180)) (.node 412266528767 (.leaf 3 0x33864cbed89840) (.leaf 3 0x3460014640efffecc9c0))))) (.node 421291842313 (.node 415534915391 (.node 412846387231 (.node 412313713663 (.leaf 2 0x568ffeca100) (.leaf 3 0x238ffe4cb80804ab00)) (.node 415484983253 (.leaf 3 0x37ddb4cc04e436b1d4124c0) (.leaf 3 0xd54402d0a0c08009040))) (.node 417972711391 (.node 415537286771 (.leaf 2 0x58a184aa00) (.leaf 3 0x3755848d57422c0)) (.node 421212533803 (.leaf 3 0x92d03b4b7c2037dfec9940) (.leaf 3 0xa7010fe686cabf9ac9900)))) (.node 428529743129 (.node 427551684607 (.node 425175176191 (.leaf 2 0x7342170c24400) (.leaf 3 0x366dac64f990e87fc4b8c0)) (.node 428522999041 (.leaf 3 0x141c9e14d0adb53640f1c0) (.leaf 3 0x18238932e7bb89940))) (.node 438871526623 (.node 438819977731 (.leaf 2 0x49217b0910744c0) (.leaf 3 0x5078c4d352480de7719854c0)) (.node 438892101631 (.leaf 3 0x12433201192a0db640c940) (.leaf 3 0xf2d3b05c9f00002e36600)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab26 : GoodC 438922058527 := ⟨(.node 607469434591 (.node 504537480703 (.node 466618417151 (.node 445834216929 (.node 444000411109 (.node 442350213259 (.node 442307651321 (.leaf 2 0x365e9c8f4b180) (.leaf 3 0xa660b16219985356e0e6414c82e6c80)) (.node 442353850241 (.leaf 2 0x137ff0a800) (.leaf 3 0x7da12098f049327cdf8a0c0))) (.node 445780905013 (.node 444082632703 (.leaf 2 0x21635ed4d900) (.leaf 3 0x2432189a1454fe198f980)) (.node 445803064513 (.leaf 3 0x41bafa2a13f7b58c000) (.leaf 3 0x3803e632782388a34480)))) (.node 466565224729 (.node 455550120227 (.node 445837170943 (.leaf 2 0x64534f2d2c8d00) (.leaf 3 0x346fc4d7203549bff46e121b54c0)) (.node 455583946691 (.leaf 3 0x1f6b3fc32142726573480) (.leaf 3 0x1dd41b053422a73447bd01c0))) (.node 466574770127 (.node 466574172223 (.leaf 2 0x1d146d579170500) (.leaf 3 0x76bc1226c8f013a5740)) (.node 466615140223 (.leaf 3 0x8d86111a538675540) (.leaf 3 0x2407fe5453f7e2015b5500))))) (.node 482122672137 (.node 470247662307 (.node 470222678113 (.node 470187968867 (.leaf 2 0x3e4dedb70f900) (.leaf 3 0x8a890281ddacee663440)) (.node 470244868481 (.leaf 3 0x1246218025ed56d10244c24440) (.leaf 3 0x810ee258bfffc8940))) (.node 473921498081 (.node 470251438337 (.leaf 2 0x583a389940) (.leaf 3 0x10e1c846418cc340c800)) (.node 473958524471 (.leaf 3 0xd11e030c5638e4e5e79620c900) (.leaf 3 0xd120d1fc8c3aaa086554550940)))) (.node 497677647871 (.node 493788484227 (.node 488767861429 (.leaf 2 0x1e6ffd1635500) (.leaf 3 0x3bfe465044f539dd10880)) (.node 497615893707 (.leaf 3 0x18b13bada00a6212160c14d5dc0) (.leaf 3 0x493d3de2524b34c670d100))) (.node 504488797339 (.node 500595846787 (.leaf 2 0x4955bde6305034580) (.leaf 3 0x65aef27e80b2b2090ca00)) (.node 504509426209 (.leaf 3 0x454bc38bb45d75b50b040) (.leaf 3 0x7c54219792e5a2c80c8c0)))))) (.node 549722259453 (.node 532541336363 (.node 528412073983 (.node 504587563243 (.node 504537546367 (.leaf 2 0x8693bbb048140) (.leaf 3 0x267bb852d53c2a494c140)) (.node 508478284007 (.leaf 2 0xcfc011ed00c0) (.leaf 3 0x4a23621aa8c3bf19a0c9c0))) (.node 532476330367 (.node 532373602687 (.leaf 2 0x1d7e30e090240) (.leaf 3 0x2157251a0568db1f2584d080)) (.node 532508074243 (.leaf 3 0x1b2c6bff2591630024c9c0) (.leaf 3 0x71fd644d535000ca1c0)))) (.node 549652795553 (.node 534256952419 (.node 532571783173 (.leaf 2 0xd91a9bcc800) (.leaf 3 0x538e10a1ab1ceff4aa40)) (.node 536733523951 (.leaf 3 0x117cabe6024ad06382025480) (.leaf 3 0xafb8b4539008085101211100))) (.node 549687132289 (.node 549683986633 (.leaf 2 0x3353ffb89180) (.leaf 3 0x26c93f00eff2d0ac7c2709ac0)) (.node 549720774017 (.leaf 3 0x7cc1885848cc7f80332780) (.leaf 3 0xea92a00e928cfefca900))))) (.node 575746157869 (.node 553980151807 (.node 551903264767 (.node 551631738403 (.leaf 2 0x200ffe88fa00) (.leaf 3 0x6fffbff340a882f36bcd880)) (.node 553963997281 (.leaf 3 0x1ea7fad59f4fe007940) (.leaf 3 0x7ffc68c03f80b1c0))) (.node 554046405487 (.node 553982355413 (.leaf 2 0xeaa2d4412b2580) (.leaf 3 0x52140bcc1a06ee98d100)) (.node 554049723727 (.leaf 3 0x7a9df14e8b54a4a2b2580) (.leaf 3 0x180a1dbcb119aa9b449c0)))) (.node 599138500593 (.node 594400562521 (.node 589772335573 (.leaf 2 0x5cd85fcd8c0) (.leaf 3 0x41b88b4a9098085604d100)) (.node 594461511181 (.leaf 3 0x2d3e4b8b219a7e54d100) (.leaf 3 0x790e0b1a0896a30ea43366c0))) (.node 607400837503 (.node 599147937513 (.leaf 2 0x88d1940c024b800) (.leaf 3 0x10c26a0b2436a93fa222e029014400)) (.node 607424084629 (.leaf 3 0x27f78412261ee14adaa5fc0) (.leaf 3 0x146855b359a29a988840))))))) (.node 672682281961 (.node 631894949207 (.node 622020193981 (.node 613642672063 (.node 613609766911 (.node 612189836033 (.leaf 2 0x20b608e9243524c80) (.leaf 3 0x7651828ea9a3f5a304f840)) (.node 613641885697 (.leaf 2 0x1ae240099b5640) (.leaf 3 0x8e97d26eaa412089800))) (.node 618399792669 (.node 618395271343 (.leaf 2 0x43382c6b90a40) (.leaf 3 0x101e648a3fb9ca900)) (.node 618474110781 (.leaf 3 0x3d5543d1d6aa06fb2c0d900) (.leaf 3 0xa3ff3ca941040)))) (.node 626986885339 (.node 626949210331 (.node 622132717567 (.leaf 2 0x4955ec84db4540) (.leaf 3 0x23263db2909aa76f5400c980)) (.node 626958660863 (.leaf 3 0x7825545c63fe50ab4440) (.leaf 3 0xeaa0d39920ff7912f5500))) (.node 629282668471 (.node 626993323393 (.leaf 2 0x92c47db8a900) (.leaf 3 0xc6b06d43e364b789242b0da40)) (.node 631815787587 (.leaf 3 0x2d53b5f0029b01690000d840) (.leaf 3 0xb09a9c1a371a0e29b98b800))))) (.node 658388287471 (.node 642834990631 (.node 637809886101 (.node 631940422571 (.leaf 2 0xddeaa4f3400) (.leaf 3 0x25d67bd0284c0c8a8a900)) (.node 642832549889 (.leaf 3 0x59352b578a2084440f2480) (.leaf 3 0xebd1be7c123511290f8a0c0))) (.node 658338335873 (.node 658304150187 (.leaf 2 0x344b2b5e8c351040) (.leaf 3 0x12f2dfdf981056b6b332400)) (.node 658386992469 (.leaf 3 0x22b609335598bcafcd080) (.leaf 3 0x131512673294834440)))) (.node 663567511559 (.node 663490811829 (.node 663450923609 (.leaf 2 0x270b2bb8280164e00) (.leaf 3 0xb847ae5817367f0bef8c880)) (.node 663530677127 (.leaf 3 0x1c9bde464650f2480) (.leaf 3 0x4cdf8f75585fe208d744c0))) (.node 663570548633 (.node 663568457731 (.leaf 2 0x6a190009a00) (.leaf 3 0x22851113722c22a36540)) (.node 663572446923 (.leaf 3 0x2b4713792263350c4a74480) (.leaf 3 0x6d1800d352a22feb335e873600)))))) (.node 798783466541 (.node 732959867011 (.node 705412954177 (.node 699893958913 (.node 677969114413 (.leaf 2 0x18ec7a13c21355c0) (.leaf 3 0x1b83904c0e079a4b140)) (.node 705337076739 (.leaf 2 0x24692a4d000) (.leaf 3 0x49052f38a2c1148bcd040))) (.node 715573428223 (.node 715558574113 (.leaf 2 0x6aa243df2b2480) (.leaf 3 0x1a22ad6888952189040)) (.node 732829843201 (.leaf 3 0x344d073015387f0000dac0) (.leaf 3 0xd5496ca98e02dfcd140)))) (.node 792619671549 (.node 750972397697 (.node 732962914303 (.leaf 2 0xad1d7bfbe2b2480) (.leaf 3 0x24fefaa06852fff489c0)) (.node 792618110341 (.leaf 3 0xa02744644b6e782090980) (.leaf 3 0x26c22057a23f84a40))) (.node 798758936977 (.node 798699028513 (.leaf 2 0x6f58942720f5500) (.leaf 3 0x25b02be69a22367ef8c980)) (.node 798762492291 (.leaf 3 0x57003ca13bffc9000) (.leaf 3 0x2216249d5323d3ca040))))) (.node 818188928897 (.node 818088263617 (.node 798860771327 (.node 798858993671 (.leaf 2 0x6890d8a7b8d840) (.leaf 3 0x6c9fd0aa23fec9140)) (.node 805089615409 (.leaf 3 0x41704c2c2a3ecca200) (.leaf 3 0x63c09e4b50959a459e94c040))) (.node 818180638241 (.node 818090612733 (.leaf 2 0x47b180a880) (.leaf 3 0x11b6e838dc947cb10a040)) (.node 818187880451 (.leaf 3 0x2fe8001538533bcb900) (.leaf 3 0x68a5c203ffa01475640)))) (.node 824482725887 (.node 821474108233 (.node 818191268863 (.leaf 2 0x494f07f5500) (.leaf 3 0x4ea235df20c58c5dd0855aa4fc0)) (.node 822486236801 (.leaf 3 0xdf804609e18a7b66cd800) (.leaf 3 0xc88aca261626d783420f840))) (.node 824528077031 (.node 824525587209 (.leaf 2 0xf550ba0674d140) (.leaf 3 0xd52bfb84a0ffffc9000)) (.node 824528863363 (.leaf 3 0x3544d63101e6d7fe2c9100) (.leaf 3 0xdffefca74487fffcb340)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab27 : GoodC 824581815383 := ⟨(.node 1214653607113 (.node 995233784221 (.node 891524666371 (.node 877656736207 (.node 831074573559 (.node 824632090591 (.node 824627232761 (.leaf 2 0x9203bc6b3480) (.leaf 3 0x1586008b02fab2fed0064b3580)) (.node 824633720831 (.leaf 2 0xa80a11d5e5bf010212580) (.leaf 3 0xc6663231d924d8653b2785fc0))) (.node 842464602709 (.node 842422647769 (.leaf 2 0xd14521ebf494524c0) (.leaf 3 0xe13f02645d9650a8c0)) (.node 855208798789 (.leaf 3 0x1253862647ac063b550840) (.leaf 3 0x68a78094c1a2db000e88f800)))) (.node 883687311361 (.node 877798519777 (.node 877777506301 (.leaf 2 0x1c05cc20c880) (.leaf 3 0x266300157214804b900)) (.node 877844339431 (.leaf 3 0x2ffff483226f86ccc000) (.leaf 3 0x2ab4615550a65647040))) (.node 884707573863 (.node 884601241603 (.leaf 2 0x12cbff268f100) (.leaf 3 0x14f0ad77434866656bf2cd080)) (.node 884709261309 (.leaf 3 0x5f983832ff34a880) (.leaf 3 0x49889885e1d00d1b9048d344c0))))) (.node 933244557823 (.node 911101780357 (.node 891673766803 (.node 891580408993 (.leaf 2 0x20dafcc9ab5540) (.leaf 3 0x34405e19c9900e99b8cda00)) (.node 904031181631 (.leaf 3 0x4ddb6eb648870f00ca940) (.leaf 3 0x3a04a60e485a289cc7c0cb4440))) (.node 911200487653 (.node 911102796161 (.leaf 2 0x1a4efbffc9040) (.leaf 3 0x733760668368c6e5049000)) (.node 933102182371 (.leaf 3 0xa88dc0025d6229214a85dcc10940) (.leaf 3 0x66c99b13635f640e352440)))) (.node 940556855177 (.node 940443562243 (.node 940324117951 (.leaf 2 0xccf1f34190280) (.leaf 3 0xfb6c090e7c27c4d000)) (.node 940495315271 (.leaf 3 0x3154467f8573479628199b54c0) (.leaf 3 0x1000000aad9c8bd70a040))) (.node 947912301701 (.node 940597837383 (.leaf 2 0x1bf170b8c0) (.leaf 3 0x9a081a35d11afe3e18e8734c0)) (.node 977541369577 (.leaf 3 0x1cd31c71a8824863b2e66580) (.leaf 3 0x19a398cc05c50b4a40ca1ad10c0)))))) (.node 1099364566081 (.node 1064952513307 (.node 1009072206517 (.node 995357299609 (.node 995352053769 (.leaf 2 0x5ec5724c0c0) (.leaf 3 0x926060825861eee8a940)) (.node 1008950953063 (.leaf 2 0xd7ae1687a135480) (.leaf 3 0x8393bd4db441a449d0d340))) (.node 1009179160963 (.node 1009075074817 (.leaf 2 0x3d1534a180) (.leaf 3 0x124c3691ac6c36876b4c9aa4fc0)) (.node 1056813744127 (.leaf 3 0xb1c84c6921355374eb8b080) (.leaf 3 0x47020c22f42578e744c240)))) (.node 1073276763519 (.node 1065139314721 (.node 1064968971529 (.leaf 2 0x2827988b880) (.leaf 3 0x249ae2e8a30d895fbc00d080)) (.node 1065147564031 (.leaf 3 0x4fffe459c0008800) (.leaf 3 0xb3f7fb7c406ab840000bb80))) (.node 1073469161469 (.node 1073355882463 (.leaf 2 0x12596563c368c00) (.leaf 3 0x2301f17295101c8d880)) (.node 1090785403261 (.leaf 3 0x287e8883d1fc8b0c0) (.leaf 3 0x4fb7fa682851f7c08a940))))) (.node 1108099371733 (.node 1103538159487 (.node 1099435835793 (.node 1099373740291 (.leaf 2 0x49707fa84c280) (.leaf 3 0x3b4653fffbd955ffffc98c0)) (.node 1099500093463 (.leaf 3 0x5b340001c9835447df44f3400) (.leaf 3 0x688dc2ce3648057dfffd0b380))) (.node 1107962068949 (.node 1107865081601 (.leaf 2 0x3f6e08a6c164c80) (.leaf 3 0xad04c2657e56a80c8c0)) (.node 1108065370177 (.leaf 3 0x4b353114d860bf54b080) (.leaf 3 0x304000032801fdf2dd24c80)))) (.node 1179544715221 (.node 1135201936039 (.node 1108099431391 (.leaf 2 0x244d6507100) (.leaf 3 0x111cf24032327420c2b2580)) (.node 1151636191597 (.leaf 3 0x859ed2844ef40a080) (.leaf 3 0xa17d3960cb5af4cd880))) (.node 1188891563989 (.node 1188660790489 (.leaf 2 0x155d94de634124c00) (.leaf 3 0x4cd5a5f1c971a1ad69154d800)) (.node 1198288871433 (.leaf 3 0x85171034e1049bd90191080) (.leaf 3 0x3d17e66cd451b32e508c0))))))) (.node 1513611279361 (.node 1316675023871 (.node 1254008907649 (.node 1236798406647 (.node 1227132145697 (.node 1214933935333 (.leaf 2 0x207316b0e840) (.leaf 3 0x2695d77e833445b9b063d124500)) (.node 1227254033491 (.leaf 2 0x25cc338cd880) (.leaf 3 0x4635003c1117c64e519b54c0))) (.node 1236948877183 (.node 1236941140989 (.leaf 2 0x20b0003ce080) (.leaf 3 0xcd16affa542a06032f24c0)) (.node 1244199383071 (.leaf 3 0x7c15fbd360b2634e14ca010a4500) (.leaf 3 0x842f9f5ec889c3d9626a156cf40)))) (.node 1275368466311 (.node 1263727767851 (.node 1254128058367 (.leaf 2 0xafd7d30fcddaa63c0) (.leaf 3 0x22c7f395e85213b9dfe50900)) (.node 1263793072063 (.leaf 3 0x776447994f49549840) (.leaf 3 0x493e3b9481b0fec59c0))) (.node 1285650063683 (.node 1275619762463 (.leaf 2 0x1df3a6ace0c0) (.leaf 3 0x14921532cd120c7c70c0)) (.node 1316608553849 (.leaf 3 0xe33ed0bc961e3db0c000) (.leaf 3 0x5d337249a137e3e4b840))))) (.node 1355944652467 (.node 1326848687071 (.node 1316774900227 (.node 1316758009153 (.leaf 2 0x1a24717fca800) (.leaf 3 0x614490981793838b900)) (.node 1316776574941 (.leaf 3 0x1251e103c925d70a800) (.leaf 3 0x5aae11fd9ce90b4413884f8c21b5580))) (.node 1327008641251 (.node 1326974700297 (.leaf 2 0xc7b21333b6780) (.leaf 3 0x1bc7e01322ef9eca040)) (.node 1327144894463 (.leaf 3 0x9319012c1fe1b469b35540) (.leaf 3 0x2c9a8a54d9dfd1b444c3dfff0111c0)))) (.node 1431292017109 (.node 1410742575829 (.node 1399823309441 (.leaf 2 0xfc5749611100) (.leaf 3 0x1d524564af504419f000a000)) (.node 1431114418243 (.leaf 3 0x127674a8e144a3a9dc510c0) (.leaf 3 0x9a69b8064e90b878c880))) (.node 1477271487883 (.node 1431294597121 (.leaf 2 0xb6ae60c00934540) (.leaf 3 0x9144495ccbf44504cb42d01234440)) (.node 1501866975001 (.leaf 3 0x2da4677ec4644280017b55c0) (.leaf 3 0xd1269f7c48e056139aaf11040)))))) (.node 1649053008341 (.node 1597727834081 (.node 1597421642053 (.node 1584916571383 (.node 1513612612227 (.leaf 2 0x10defe2b24c0) (.leaf 3 0x1d125bd05e1744320557e0e200)) (.node 1585236221949 (.leaf 2 0x443e7594e840) (.leaf 3 0x288e488187ca8b100))) (.node 1597521839241 (.node 1597467781121 (.leaf 2 0xd11c08ce17b5580) (.leaf 3 0xac6c9ffce0b7445893964d040)) (.node 1597715349519 (.leaf 3 0x34d1d1270245e805b3440) (.leaf 3 0x5dff91233dfe0b940)))) (.node 1636361666623 (.node 1636139348227 (.node 1619637909943 (.leaf 2 0x2e7fd04a08b34c0) (.leaf 3 0x7f8cd00d07a4643f951140)) (.node 1636182784777 (.leaf 3 0x1666012754ce62cfcd040) (.leaf 3 0x86c8dc301245a700e180))) (.node 1636379417989 (.node 1636371030031 (.leaf 2 0x2fffdf8b900) (.leaf 3 0xbf97848721b3a2f2540)) (.node 1648919292421 (.leaf 3 0xab9b900e832ccf04f4a180) (.leaf 3 0x19a2a5e1df360474c28352440))))) (.node 1685217700801 (.node 1649262722983 (.node 1649056678277 (.node 1649054056849 (.leaf 2 0xf485c9900) (.leaf 3 0x97fb18a9d99801c4a1c0)) (.node 1649061658883 (.leaf 3 0x1a006195b565ffcf0b140) (.leaf 3 0x97982000e0d7ddf8b0c0))) (.node 1672060538881 (.node 1662099914743 (.leaf 2 0xac802ca9c0) (.leaf 3 0x12725b20d0888f87a4910c0)) (.node 1685054223703 (.leaf 3 0x95381f3f08e01f3ae4bb91080) (.leaf 3 0x16ab583c000db459e1550b140)))) (.node 1755563908093 (.node 1714221853963 (.node 1700712039937 (.leaf 2 0x2164cf35513175134480) (.leaf 3 0x52393d8a08805f5300c980)) (.node 1755344058301 (.leaf 3 0x112010e6c0e0a178950ed11c0) (.leaf 3 0x4905f044b1e9c9b257c3dde13124c0))) (.node 1767379041481 (.node 1755702098431 (.leaf 2 0xc31804a900) (.leaf 3 0x79711890e0d55f49d0511c0)) (.node 1769416267231 (.leaf 3 0xc1d9c81a0ddc5b030fa00) (.leaf 3 0x6d207903d14cb34440)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab28 : GoodC 1769526525127 := ⟨(.node 2633533057227 (.node 2198889037803 (.node 2023044486103 (.node 1866432217087 (.node 1822199973007 (.node 1783345561843 (.node 1783052234081 (.leaf 2 0x345220cfc65a135680) (.leaf 3 0x10ee3e6b396a98712d90d800)) (.node 1783347550463 (.leaf 2 0x3c2ec4a940) (.leaf 3 0x237668a0b518e7c73cb100))) (.node 1866060581943 (.node 1822202512509 (.leaf 2 0x134db92d24c0) (.leaf 3 0x792718a91efa215354c0)) (.node 1866299080511 (.leaf 3 0x6898d6c22a0c01c58ce040) (.leaf 3 0x1d1000f23f348a936f9484da40)))) (.node 1881195674763 (.node 1880990154049 (.node 1880751351247 (.leaf 2 0x35f8304c940) (.leaf 3 0x1a8ed9ee3820658a8c040)) (.node 1881113035273 (.leaf 3 0x2679c7e6428880884480) (.leaf 3 0x5406bde68a324f0a8c0))) (.node 1990705373193 (.node 1955075041081 (.leaf 2 0x32cfe405691040) (.leaf 3 0x2c7e914e645aab95ae4b1291840)) (.node 2002432268281 (.leaf 3 0x5b9813be446aa1ebfe8b840) (.leaf 3 0x1eaa685d05fba23548290090c0))))) (.node 2130287132671 (.node 2130015291421 (.node 2113652188867 (.node 2034070008001 (.leaf 2 0x559dde8500c0) (.leaf 3 0x6a9ee9621e702224f035a5712800)) (.node 2129749479433 (.leaf 3 0xb7d0c1d0514948d9e2436540) (.leaf 3 0x124cd83647190f921ff0d8c0))) (.node 2130170705953 (.node 2130031150591 (.leaf 2 0x49b63f848c040) (.leaf 3 0x107f7c0c0f7bc44b100)) (.node 2130274435171 (.leaf 3 0xb031ce1819dba1d0d880) (.leaf 3 0x23ffee2f6a9837fc0b840)))) (.node 2146943260673 (.node 2146873014281 (.node 2130295095223 (.leaf 2 0x4937ff8930600) (.leaf 3 0x6e619ae733438544fb391180)) (.node 2146934095869 (.leaf 3 0x18085b8be442c78684d100) (.leaf 3 0xceb172d25900249040))) (.node 2198745383689 (.node 2198608735573 (.leaf 2 0x8693880eebc521244440) (.leaf 3 0x725f401365426698c080)) (.node 2198885793789 (.leaf 3 0x77ffe206cd55ffff8a080) (.leaf 3 0x7fd8bb5522efc4b040)))))) (.node 2448724762117 (.node 2303489340703 (.node 2216117928457 (.node 2207341600511 (.node 2199002152993 (.leaf 2 0xd95ae000d9b754c0) (.leaf 3 0x3bffdfef5089f82ffbcbb00)) (.node 2215797259773 (.leaf 2 0x5ef6f48110840) (.leaf 3 0x813fed980f180448d800))) (.node 2216198894869 (.node 2216128626883 (.leaf 2 0x1a42fdf0a9c0) (.leaf 3 0x52847e1825969409ab5540)) (.node 2216203124693 (.leaf 3 0x498500005421abc15d48140) (.leaf 3 0x3d4ef618a46193d5ef9752240)))) (.node 2377854331023 (.node 2359224695689 (.node 2359213301761 (.leaf 2 0x21549de6cdfd121c0) (.leaf 3 0x50ffb1970d26cccb8c0)) (.node 2377499731297 (.leaf 3 0x1102f27652328dc58c0) (.leaf 3 0xd63d43e381baf9fe1b35500))) (.node 2429607825313 (.node 2410626820087 (.leaf 2 0x12485c46576e8f34c0) (.leaf 3 0x42a88c02a4611a31b31311ce140)) (.node 2429867842999 (.leaf 3 0x169b96403842d17c0c180) (.leaf 3 0x2170e0f68230a44009840))))) (.node 2507934984553 (.node 2473896443901 (.node 2473584231093 (.node 2454248916569 (.leaf 2 0x124dd8c3f4d000) (.leaf 3 0xc89834bf66045b4435ce880)) (.node 2473882281977 (.leaf 3 0xdfd042817fa84a000) (.leaf 3 0x177e7f0b219a3c38301cc180))) (.node 2488522726531 (.node 2473901162493 (.leaf 2 0x81080) (.leaf 3 0xef9bf4c0699adc00d10c0)) (.node 2507686305793 (.leaf 3 0xd1bea5e40232cb9d7f8db4400) (.leaf 3 0x1938bb99b47f6f504d940)))) (.node 2527813594697 (.node 2527457938177 (.node 2508253724671 (.leaf 2 0x284439d70e880) (.leaf 3 0x3164069718d9b9a5391a40)) (.node 2527581326213 (.leaf 3 0x45654151e3d44c0d880) (.leaf 3 0x136bca9f59c924b68f4a82e6cc0))) (.node 2571328044541 (.node 2527851827863 (.leaf 2 0x71e76c0cf4440) (.leaf 3 0x1d021be0ee4821e4c8000)) (.node 2633348373501 (.leaf 3 0xb33ff80e4483cc4b38c1c0) (.leaf 3 0x1bab59d93e2c38f184573580))))))) (.node 3287797463557 (.node 2931829288963 (.node 2711884520833 (.node 2654083400063 (.node 2653947303701 (.node 2644777929271 (.leaf 2 0x8652994c980) (.leaf 3 0x2dac8664e08260af3d510c0)) (.node 2653963247307 (.leaf 2 0xcbdc0a5f3480) (.leaf 3 0x2485b42be60720865c3676580))) (.node 2654491932431 (.node 2654284541593 (.leaf 2 0x24ab331e9c733540) (.leaf 3 0x344d66766a38eaa201924b840)) (.node 2711865846913 (.leaf 3 0x470fb2b2a4640ed7c08492000) (.leaf 3 0xa2700901973d61c0c080)))) (.node 2862556954753 (.node 2821484003717 (.node 2799448620929 (.leaf 2 0x311ddfcb8c0) (.leaf 3 0x3f7617168e244d8a195fcf051840)) (.node 2839874099737 (.leaf 3 0x3441f88fbe2cb1185ffff8b040) (.leaf 3 0x6a9096dc003a2b9f2f4342480))) (.node 2862595702753 (.node 2862584066941 (.leaf 2 0x1dfff10c140) (.leaf 3 0x319e590c049290cb34440)) (.node 2931482712097 (.leaf 3 0x22f7995a62911c28c0) (.leaf 3 0x28bf5c40eb443fec09040))))) (.node 3195053375737 (.node 3027221421853 (.node 2954909319211 (.node 2954396346367 (.leaf 2 0x280009840) (.leaf 3 0x52cfa5f3430cec684e0c0)) (.node 3026842124543 (.leaf 3 0x4d6796bf8a442bff54bac0) (.leaf 3 0x3c79f32e06b507c6050308773500))) (.node 3027315802843 (.node 3027225224451 (.leaf 2 0x73c2d4b080) (.leaf 3 0x4e57219b1b3f6433540)) (.node 3194894490881 (.leaf 3 0x23614f8b982a999f5553280) (.leaf 3 0x1d55ffef2450a9d8d0e080)))) (.node 3272347885567 (.node 3220358457517 (.node 3195430524991 (.leaf 2 0xc8e7e80e800) (.leaf 3 0x167ff203655c6be0312500)) (.node 3265018184191 (.leaf 3 0xeeb93ac0464a88f53e2e691900) (.leaf 3 0x12428046db4a132df5d40d9c0))) (.node 3272755715461 (.node 3272735135777 (.leaf 2 0x69ebbc0ba00) (.leaf 3 0x19b370944ae6d1652bcb840)) (.node 3272765078783 (.leaf 3 0x15159c52e3655851f8b200) (.leaf 3 0xe2a9d311900dd443b8f51180)))))) (.node 3510559412323 (.node 3298509717487 (.node 3298119648393 (.node 3298108965689 (.node 3297972719617 (.leaf 2 0x17cfe0bf8fac0) (.leaf 3 0x17e708583e4fa7c372440)) (.node 3298113356567 (.leaf 2 0x285f974b880) (.leaf 3 0x2e6d4000005d3ff9d0a880))) (.node 3298164439457 (.node 3298122269447 (.leaf 2 0xcfc070b000) (.leaf 3 0x57ff38971ffff89840)) (.node 3298504736801 (.leaf 3 0x3448f80833382428ec7ce000) (.leaf 3 0xb7fe446353cffbcb000)))) (.node 3401414549503 (.node 3343961270869 (.node 3298528395263 (.leaf 2 0x1956c2180) (.leaf 3 0x1ff9e799e8d317d002e0aead80)) (.node 3401394686197 (.leaf 3 0xacdd50a1e1bfb25ae591880) (.leaf 3 0x503001980456e08b8c0))) (.node 3428197584001 (.node 3426480063907 (.leaf 2 0x1d23cb90e1c0) (.leaf 3 0xa55deeff6c380ad1a3359b84cf880)) (.node 3428444143513 (.leaf 3 0x491d558334e126fc7040) (.leaf 3 0xd5226d3848764844d8590011840))))) (.node 3616312668191 (.node 3538385920801 (.node 3510974976511 (.node 3510695599897 (.leaf 2 0x6a9757be2cd840) (.leaf 3 0x177c512c03a8eccc200)) (.node 3511259936383 (.leaf 3 0xaee860469a2243097f9c04c0) (.leaf 3 0x923f7fc0981c050400db44c0))) (.node 3552650258413 (.node 3538836979673 (.leaf 2 0xab1f4770eb4400) (.leaf 3 0xe0b7be55510946ed9090e74500)) (.node 3566695044793 (.leaf 3 0x7b307af2044e9e600b6d2510c0) (.leaf 3 0x2dd9a0b36243d151c0b980)))) (.node 3761954905217 (.node 3732598149213 (.node 3644448581167 (.leaf 2 0x2d1443b1fd1880) (.leaf 3 0x1a3cd2af314a28f496a0e080)) (.node 3761759075201 (.leaf 3 0x1a218abb42364e7a7340e34440) (.leaf 3 0x1fedcd8604a20f50c800))) (.node 3762228298753 (.node 3761972692111 (.leaf 2 0x19b1600b800) (.leaf 3 0x24abc6d909a18d7764b800)) (.node 3762366185471 (.leaf 3 0x1d1215cfd97e887e5100cd900) (.leaf 3 0xad92405c224daf0c8c0)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab29 : GoodC 3791373950933 := ⟨(.node 6856855570561 (.node 5015946577801 (.node 4397230053767 (.node 4260037922911 (.node 4067833957401 (.node 4005133774687 (.node 3949428615631 (.leaf 2 0x975847d4dd2800) (.leaf 3 0x16ab5a4d44c3ad1298e3ef5012000)) (.node 4036300360831 (.leaf 2 0x3cc757b3da335440) (.leaf 3 0x69f1d4d0d19aaef21dc036b6640))) (.node 4259499997183 (.node 4227304329601 (.leaf 2 0x89e031c6113000) (.leaf 3 0x1af8210904621dc00a34480)) (.node 4259810102371 (.leaf 3 0xd545fe15d343f086f00e100) (.leaf 3 0x44655226860fe740c840)))) (.node 4260607557631 (.node 4260507879937 (.node 4260083400673 (.leaf 2 0x1e7f044c040) (.leaf 3 0xffff2a2e1c7c0b40e080)) (.node 4260575051713 (.leaf 3 0x92dd7fdf183551fded00d100) (.leaf 3 0x124b7dfde5d6cbe040c0b900))) (.node 4363147845631 (.node 4293867991073 (.leaf 2 0x1746185afd1b00) (.leaf 3 0xc07b2f022a50bf6878c0)) (.node 4397217908537 (.leaf 3 0x1812e90302fb875e00a305580) (.leaf 3 0x27558e971d47649880))))) (.node 4718449393663 (.node 4431728812297 (.node 4397769618337 (.node 4397476016137 (.leaf 2 0x1cb46e34e040) (.leaf 3 0x9dc80e21c37a2870b900)) (.node 4397999325283 (.leaf 3 0x7fc001317237c0b980) (.leaf 3 0x47607b1c222280296f77d1900))) (.node 4432397791231 (.node 4432269934591 (.leaf 2 0x163c5d88d940) (.leaf 3 0x88901ff9460d516680109bb55c0)) (.node 4718090092543 (.leaf 3 0x182621cff2a9ed53587ff2c86700) (.leaf 3 0x2b80cb86446666694e980)))) (.node 4897547616253 (.node 4821723643873 (.node 4754723358211 (.leaf 2 0xdc22f3b520c0) (.leaf 3 0xf6264759d07c2064b8c0)) (.node 4859735741551 (.leaf 3 0x27b4159c3c2151675a892080) (.leaf 3 0x226461f1bcd218fe7eaf52080))) (.node 5015654851969 (.node 4947786072077 (.leaf 2 0x171d6c0615234540) (.leaf 3 0x64b6892212425392a6edd1800)) (.node 5015842460443 (.leaf 3 0x10fc0963244dbf32124f00) (.leaf 3 0x41bb0181b92f69fa08c880)))))) (.node 5863695450103 (.node 5267106202367 (.node 5055512027133 (.node 5016483528631 (.node 5016473960521 (.leaf 2 0xdbd96300ea4500) (.leaf 3 0xc8fc05e4986dff0b880)) (.node 5055171919869 (.leaf 2 0x12034bd59d2100) (.leaf 3 0x8ead0de6c19918f7bb043b24c0))) (.node 5254272680161 (.node 5102191862381 (.leaf 2 0x16818447334c0) (.leaf 3 0x125f191983002d5efebed2040)) (.node 5266532186879 (.leaf 3 0x4cd32138e857d05b3391080) (.leaf 3 0x3b3cd0513ab40428fce0c0)))) (.node 5348850696337 (.node 5308508451047 (.node 5308149706553 (.leaf 2 0x4e20088c0) (.leaf 3 0xd531ba07cc492550410c040)) (.node 5308579479551 (.leaf 3 0x8b1f1f0c8cfa9e30d040) (.leaf 3 0x8a21924dd959175540))) (.node 5724436877473 (.node 5467013386957 (.leaf 2 0x5eb0661425354c0) (.leaf 3 0x617fe4173920119de3c32d3080)) (.node 5819909908217 (.leaf 3 0x509c685a3c14ba9100e0c0) (.leaf 3 0x15e851e03c140ba61a912080))))) (.node 6573428636683 (.node 6340956819331 (.node 5909828501461 (.node 5909119763851 (.leaf 2 0xd10525a42b1521c0) (.leaf 3 0x46d6929709266a54000c9c0)) (.node 6340874401919 (.leaf 3 0x32fde0f122908d594937152840) (.leaf 3 0x35d0b18670418d800))) (.node 6478923964801 (.node 6390873587711 (.leaf 2 0x273d06e18d20c0) (.leaf 3 0xb9b27236b2865249364ffe0c200)) (.node 6545517666241 (.leaf 3 0x130f8adcc111de50aaf4f492540) (.leaf 3 0x3355b7183665f4a293126c0)))) (.node 6597011046463 (.node 6596226711527 (.node 6574340742631 (.leaf 2 0x23df000c800) (.leaf 3 0x9405f039d2a057cbc311a4540)) (.node 6596251870721 (.leaf 3 0x2c0245983b3d02940) (.leaf 3 0x68932680191e24033fcb880))) (.node 6739360013383 (.node 6597019336701 (.leaf 2 0x1c9cf80b900) (.leaf 3 0x854a0000794a2aaeffb12b4580)) (.node 6802788917227 (.leaf 3 0x36f552324a615f234f100) (.leaf 3 0x1446561c68909d9361e8e940))))))) (.node 8794951649443 (.node 7523972967809 (.node 7077673959303 (.node 7022754702367 (.node 7021377805867 (.node 6856863164509 (.leaf 2 0xbdef10b940) (.leaf 3 0x1c60c996a290ce41a08c800)) (.node 7021949953021 (.leaf 2 0x17fe7c9840) (.leaf 3 0xed8e6419d014b3dfe3b2500))) (.node 7076776304641 (.node 7069456353313 (.leaf 2 0xcbf2c4d040) (.leaf 3 0x734fa0064b5ceb7fbd0840)) (.node 7077555311647 (.leaf 3 0x14098aecd0d812c110f000) (.leaf 3 0x181e2ac1a0a1597c8d900)))) (.node 7133390201813 (.node 7078052102041 (.node 7078016649481 (.leaf 2 0x400bc9040) (.leaf 3 0x124e0fc71c35edf0d140)) (.node 7131989926657 (.leaf 3 0x249819bef9a6472150b940) (.leaf 3 0x2884c583c25a364e880))) (.node 7465182074741 (.node 7289344238593 (.leaf 2 0x489f1705993000) (.leaf 3 0x445578f0594cd10d48976ce100)) (.node 7485533884417 (.leaf 3 0x3381a5403a5b28818c040) (.leaf 3 0x2991b56e0b830518877111ffd1040))))) (.node 8521148022883 (.node 8454528680317 (.node 8009953741849 (.node 7524495196681 (.leaf 2 0x98f875c0e800) (.leaf 3 0x10aeae185edd5a4e9c76be962ea24b54c0)) (.node 8072070034771 (.leaf 3 0x2ff8903a3cb2f6598d2000) (.leaf 3 0x73e99d7ad48335548359f086acc0))) (.node 8520660707331 (.node 8454643118239 (.leaf 2 0x33176c31b356c0) (.leaf 3 0xbf72c341e7a0041d52040)) (.node 8521114263817 (.leaf 3 0x143f80f0d1aa9017b208e800) (.leaf 3 0xd16ef1ef66441c000a980)))) (.node 8587736784961 (.node 8521180512223 (.node 8521156132963 (.leaf 2 0x2f7f2c9800) (.leaf 3 0xdffe714167ffc0b900)) (.node 8521198352383 (.leaf 3 0x3800012a2e1453c0) (.leaf 3 0x249f54d342e85ea008d2140))) (.node 8794434937003 (.node 8727304620031 (.leaf 2 0x180fc13c07d3000) (.leaf 3 0x2f3febe13520d951dbc12c36540)) (.node 8794937500003 (.leaf 3 0x95563b48e840ac7b4d080) (.leaf 3 0x27ff1a377bf7cc040)))))) (.node 10248016435717 (.node 9586328961023 (.node 8864744865749 (.node 8830435393537 (.node 8796067856383 (.leaf 2 0xb56b0fee28d300) (.leaf 3 0x18038d0f02ffdfe51ac0)) (.node 8863682456149 (.leaf 2 0x3547ad3b885a8c0fc0) (.leaf 3 0x66880ff7f326f288b163c124c80))) (.node 9436180921987 (.node 8864812494773 (.leaf 2 0x5fbe098c800) (.leaf 3 0x5d2d0620e13004539e6ac93000)) (.node 9511205072563 (.leaf 3 0x80e1e3d87da2225fc53dfd2840) (.leaf 3 0x14a6a2a27021cc68c0)))) (.node 10031742197821 (.node 9817683333121 (.node 9719406360841 (.leaf 2 0x1a23d1e1feb052880) (.leaf 3 0x64bf77d53e133642abd32e992840)) (.node 9952342088671 (.leaf 3 0x15344c448490644651dffd2840) (.leaf 3 0xd5c98103a6ab955ec840f980))) (.node 10032964665271 (.node 10031890623649 (.leaf 2 0x108bbfc8d300) (.leaf 3 0x16ca4d00d0384d9ac0f080)) (.node 10110344626111 (.leaf 3 0x10e085736c48d190863b32d52040) (.leaf 3 0x55aa2c59d0568d53d980c4f01a4d80))))) (.node 11360858066953 (.node 10616001562241 (.node 10532255690471 (.node 10284550988259 (.leaf 2 0x11033e09d12280) (.leaf 3 0x42b26a1194c95abdaa84f0c0)) (.node 10534212396607 (.leaf 3 0x66b99389234f809999c00f040) (.leaf 3 0x597a007a5441fa0060cf12140))) (.node 10617158959103 (.node 10616053992451 (.leaf 2 0x21f4fc9940) (.leaf 3 0xb2650667a04786154f3f0e880)) (.node 11284557589973 (.leaf 3 0xf5a3b2f01a62138d964af93900) (.leaf 3 0x4ade619640212d379f62973400)))) (.node 11727384260611 (.node 11450293338241 (.node 11360909930593 (.leaf 2 0xd107ed91f98c800) (.leaf 3 0x95b0381880287361df512800)) (.node 11450356252681 (.leaf 3 0xcff3b499b55934fd519b54c0) (.leaf 3 0x2222bde8d30d29872a7f98c800))) (.node 11818283911957 (.node 11727408201601 (.leaf 2 0x1aa6da7550c840) (.leaf 3 0x1b1630ca4bf000a92a80)) (.node 12107368498171 (.leaf 3 0x26a5f3be0d4c6a93f5d8a7da9f354c0) (.leaf 3 0xbfd3c0c3455d6fce19fb5500)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab30 : GoodC 12108900897803 := ⟨(.node 24029224620691 (.node 16144142212691 (.node 13712023218133 (.node 13191652411537 (.node 12781753729091 (.node 12780173665481 (.node 12203394880753 (.leaf 2 0x3355a2e490c0) (.leaf 3 0x1eaaf88e9d9a0decc0dc4313840)) (.node 12781709557979 (.leaf 2 0xb2e7b974f840) (.leaf 3 0x54c87907bea48d040))) (.node 13059125054917 (.node 12781770571741 (.leaf 2 0x35bffbc633400) (.leaf 3 0x35491fe0a060531880449100)) (.node 13090960441217 (.leaf 3 0xf8f26aefe4652ce468e9f35480) (.leaf 3 0x402e9bf9b2d63204b840)))) (.node 13194038869951 (.node 13192478588923 (.node 13192353821617 (.leaf 2 0x4ada1dc1d35440) (.leaf 3 0x981e1b86c0dbfba0c880)) (.node 13192860651041 (.leaf 3 0x554ff5005cb001608c980) (.leaf 3 0x1aa69ca40a678b873e268e840))) (.node 13373459681653 (.node 13195002508783 (.leaf 2 0x7556e800c4d5468d40) (.leaf 3 0x11736b005e486f9613b3612880)) (.node 13480458452983 (.leaf 3 0x1bfc4bedf14a41c5cb1150080) (.leaf 3 0xe3de9e81e923a4c9bffd528c0))))) (.node 14156185206781 (.node 14153844809249 (.node 13819499124313 (.node 13712682090391 (.leaf 2 0x39a640a040) (.leaf 3 0x11ab9a1508243e404f800)) (.node 14044547244031 (.leaf 3 0x924bb57109c04ffee71ea26b5580) (.leaf 3 0xc0ffa7e78387d7809cb5540))) (.node 14156036884993 (.node 14154396803167 (.leaf 2 0x10b52940e900) (.leaf 3 0x1aa46dff7868ff1bf84c940)) (.node 14156103966973 (.leaf 3 0x24d4fd94c80ca6d9cd000) (.leaf 3 0x499f98fc0343af3f04c34500)))) (.node 15047167706761 (.node 14266764494641 (.node 14244019432631 (.leaf 2 0x4665166125b5500) (.leaf 3 0x23b16321e11c6723e451840)) (.node 14578679064673 (.leaf 3 0x19a242fc051b44e6dea9d0c000) (.leaf 3 0x6007259a434debd3840))) (.node 15166553266999 (.node 15047832203681 (.leaf 2 0x669d4794ea3b2400) (.leaf 3 0x140398f0e84cd900e589d0f800)) (.node 15801231495263 (.leaf 3 0x1d5309315179f859332706f1c1914280) (.leaf 3 0x74527656dea8d33aa58486ed6052880)))))) (.node 19438942743919 (.node 17452466585599 (.node 17039983937023 (.node 16909217513857 (.node 16269448780867 (.leaf 2 0xb69a8e9cf840) (.leaf 3 0x1f700fa13e028e90949f54000)) (.node 17035939031299 (.leaf 2 0x3984d7b6ed2b80) (.leaf 3 0xd53adb03df5005cf7000d040))) (.node 17042232844801 (.node 17040280387873 (.leaf 2 0x27ef3788e080) (.leaf 3 0x5c7690ce9f087fd80b900)) (.node 17042330091649 (.leaf 3 0x34477ffe98d0b5efbe30b6640) (.leaf 3 0x1e9123452494fadfebcc940)))) (.node 17590038552577 (.node 17588930746369 (.node 17452582056031 (.leaf 2 0x23e74181acc249c80) (.leaf 3 0x1be740003f248373c89935480)) (.node 17589836988961 (.leaf 3 0x52576052784d19a10cb4480) (.leaf 3 0xbf3b02821e79d00e280))) (.node 17729489687509 (.node 17591109942271 (.leaf 2 0x3443bf7e000f080) (.leaf 3 0x27f35902894a3656bb80a14f140)) (.node 18873648516661 (.leaf 3 0x105092f20eb532a91c410d454d940) (.leaf 3 0x7ceca9b13e4064452bcd94000))))) (.node 21066757257197 (.node 20062715117439 (.node 19905816944641 (.node 19636552998723 (.leaf 2 0x1924909840) (.leaf 3 0x2f4ffd347003eecbe3c098368c40)) (.node 19909263939511 (.leaf 3 0x1c4bfe703a2b7653ff3c124c40) (.leaf 3 0x473e0ad5a0cd418df353c44d2600))) (.node 20064244205623 (.node 20063503785019 (.leaf 2 0x102f5540) (.leaf 3 0x346ed7d000d02a2d1fae8ce8c0)) (.node 20218080040149 (.leaf 3 0x24548ffffcd490ae27df29fb54c0) (.leaf 3 0xd1acb619b39ea702423af895d3b4440)))) (.node 21695114108587 (.node 21232168730623 (.node 21197811079537 (.leaf 2 0x249b8f11124f800) (.leaf 3 0x1f76a89a0f81ff0157a6411840)) (.node 21234254131609 (.leaf 3 0x355765226a27c7fb2c4a8c0) (.leaf 3 0x1d8f41e60a6207c6e9970d3900))) (.node 22898618127961 (.node 22397186949377 (.leaf 2 0xbf9ac9940) (.leaf 3 0xcd1ca4b0603a1260971f41bda93800)) (.node 23454746152969 (.leaf 3 0x14789bf9b68a6aab54fcfc1a4e40) (.leaf 3 0x2174d401540852967f7e64d2480))))))) (.node 35184036545023 (.node 28421283381247 (.node 26386617987073 (.node 25914187293823 (.node 25363829489407 (.node 25361790076927 (.leaf 2 0x57cc27ea0d3080) (.leaf 3 0x38cdcf99c0561878f0f880)) (.node 25563299316861 (.leaf 2 0xdc35493a613140) (.leaf 3 0xd14fcf1ca73f7704e080))) (.node 26182070697983 (.node 26181880305929 (.leaf 2 0x5f0480b7ad3000) (.leaf 3 0x63d24b01c2991cfe1af5500)) (.node 26384755876607 (.leaf 3 0x2164d680000c07a51be73f89a75540) (.leaf 3 0x2dff9999bcd71ff6b80e445c0)))) (.node 28091153216743 (.node 26750235801301 (.node 26388027408767 (.leaf 2 0xeaaa3c424e4f840) (.leaf 3 0x179affbd9c393ff8a633600)) (.node 27213221808127 (.leaf 3 0x64824fd0026445b5b6a4b260440) (.leaf 3 0x23bf964cb1e3e4f80498164d40))) (.node 28310195922049 (.node 28277992278049 (.leaf 2 0x1994b000d8c0) (.leaf 3 0x20d4a8829f05d29c2c311a00)) (.node 28312368726013 (.leaf 3 0x572100d1d0349e9a7d000db44c0) (.leaf 3 0x1b37fffe68a38008a980))))) (.node 34084627677571 (.node 32038134190723 (.node 30095226593463 (.node 28533560700929 (.leaf 2 0x1444b81b5d2980) (.leaf 3 0x1a2960761fa7a9886abe34340d4800)) (.node 30333068607487 (.leaf 3 0xa43abcf360485c8f550040) (.leaf 3 0xe890f036d1c8084e1268effd48c0))) (.node 33818372734849 (.node 32290398789631 (.leaf 2 0x355a6259393000) (.leaf 3 0x296023fc1012e0040b100)) (.node 34080667205353 (.leaf 3 0x8f3fdd3380e800022ed4d24c0) (.leaf 3 0x202dcff385bcd08e350000)))) (.node 34909394288767 (.node 34084860461023 (.node 34084721913343 (.leaf 2 0x16fff0cc880) (.leaf 3 0x14200005dc4006a4500)) (.node 34905033015169 (.leaf 3 0x11210c081013a5000004130c0) (.leaf 3 0xdf3dfe138105f1c36540))) (.node 35179606869571 (.node 35177827944451 (.leaf 2 0x2bcebe9bf0130c0) (.leaf 3 0x8ffdc00360f8000a000)) (.node 35182224604803 (.leaf 3 0x3251d9c9902d972effe8ce200) (.leaf 3 0x1a87fee66a49d2e00930f800)))))) (.node 48056940570103 (.node 40441375358949 (.node 38345241518589 (.node 35458969951231 (.node 35313221107711 (.leaf 2 0x2dbdf801ab5580) (.leaf 3 0xec1be3ffd0141bc01c0053200)) (.node 35459249995733 (.leaf 2 0x295247ace100) (.leaf 3 0x8dec2866493b460260aebe5415080))) (.node 39814380388351 (.node 39180380930023 (.leaf 2 0x3f1769d5c493840) (.leaf 3 0xfe06779cfe9c2b2db07d392900)) (.node 40122981023743 (.leaf 3 0x2346636f214a894e5ee6b5edd0200) (.leaf 3 0x456f40253a1edafff710240)))) (.node 42468581834753 (.node 42132588976481 (.node 41137007308097 (.leaf 2 0xe882e62d1e1793840) (.leaf 3 0x67f6bd2888501eb983ba10080)) (.node 42463289671779 (.leaf 3 0x46328300900bf004d3cf0c0) (.leaf 3 0x1a2b8a3e6367823ab48406599b35480))) (.node 43390228217131 (.node 43052579164471 (.leaf 2 0x77bffca240) (.leaf 3 0x10e5eb59c6889d227419953880)) (.node 47272676341483 (.leaf 3 0x85ef1904501514856a28b6640) (.leaf 3 0x94a9fbf528451971330e800))))) (.node 53915255662591 (.node 52364090408963 (.node 51126972023213 (.node 48435549589601 (.leaf 2 0x7ef855e0e0c0) (.leaf 3 0x4e51590e6ed522868b24d100)) (.node 52357798166657 (.leaf 3 0xd97025861747ea7a222cffacc940) (.leaf 3 0x3ae3fd3e706d070060109c0))) (.node 52776457469951 (.node 52769964697601 (.leaf 2 0xeb65e5de693000) (.leaf 3 0x1433137f1a11c85df040f840)) (.node 53500165338793 (.leaf 3 0x3aab017d9413fffce73fd38c0) (.leaf 3 0xa080b6c0ec9c30a73d18e880)))) (.node 57064435692547 (.node 56178188976127 (.node 54854893159021 (.leaf 2 0x15583159e00280500) (.leaf 3 0x80c424f7495481bbfa844c53100)) (.node 56624848804063 (.leaf 3 0x2a6fdffcc809c0009904c9c0) (.leaf 3 0x9777bd32a10c86ef4003539c0))) (.node 60191683998113 (.node 58310480353669 (.leaf 2 0x14d2997a50000) (.leaf 3 0x12d774c04029c8910df08bf54a40)) (.node 63050804268971 (.leaf 3 0x7fffffff40301c41c4e140) (.leaf 3 0x498a8bf432485b25ac0a93000)))))))), by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tab31 : GoodC 64075203096607 := ⟨(.node 375274098661333 (.node 128159284709761 (.node 84267047903099 (.node 70368052118593 (.node 68169182543863 (.node 67636615938811 (.node 64580312309479 (.leaf 2 0xbedb69c0f000) (.leaf 3 0xc8d4d72cf4c01472efc50000)) (.node 67636745469697 (.leaf 2 0x1ffc0272400) (.leaf 3 0x25ab8a06bc5008648742e98ca4138c0))) (.node 69810265800703 (.node 68694236002081 (.leaf 2 0xb26e02df010e880) (.leaf 3 0x47eee1027000789504ebd4940)) (.node 70359751589887 (.leaf 3 0x4d9c87fb33342ff832330727b55c0) (.leaf 3 0x5ab61fff9cc8fab8018da135500)))) (.node 77139906362881 (.node 70909572415359 (.node 70368542818303 (.leaf 2 0x525bf77ce000) (.leaf 3 0x6a887280dea7d38468d73dbcb46c931c0)) (.node 70918363610623 (.leaf 3 0x1e27669e7050bf031c908c0) (.leaf 3 0x16391b91885590203c0b100))) (.node 80240523916801 (.node 78542050164607 (.leaf 2 0xc6ba8291005124c0) (.leaf 3 0x8007f6da8851f8020002028354c0)) (.node 80263736459191 (.leaf 3 0xd58b66f6c0e14c77f2882135540) (.leaf 3 0x14497a1fdc4a4245bf98054288568d80))))) (.node 105539023244321 (.node 102254165753853 (.node 84937271672829 (.node 84930830755203 (.leaf 2 0x5059ce11508c0) (.leaf 3 0x54f8f7c686ec8135010840)) (.node 94557277159381 (.leaf 3 0x22ce492fff0559c1100) (.leaf 3 0x896f5c41e0dffc923585958c0))) (.node 104727745922047 (.node 104715598430081 (.leaf 2 0x79aeab11d95000) (.leaf 3 0xeba100af46da07860011180)) (.node 104728482414463 (.leaf 3 0x23c000fcd7ab7ffff704e900) (.leaf 3 0x17958a33f3142c000490c0)))) (.node 112355552686591 (.node 106377378005293 (.node 105552109635069 (.leaf 2 0xa1800f3c11040) (.leaf 3 0xe748002844ab7ffeff4e0c0)) (.node 107843469792769 (.leaf 3 0x164c899a9b74f0d985230b18116a40fc0) (.leaf 3 0x4d1d4275e85a2361636d15414840))) (.node 120383274756739 (.node 113235709133059 (.leaf 2 0xe95e1a35c014240) (.leaf 3 0x1b3d5fddf4c158e1c8ffd2d1040)) (.node 127404936136399 (.leaf 3 0x113ae273ff8ab2055af35f22354c0) (.leaf 3 0x1ee97d2ad115c20ab8561434400)))))) (.node 183188420915911 (.node 147423621961729 (.node 139620797905801 (.node 136338627626017 (.node 130170074248321 (.leaf 2 0x5d437ba6cbd404440) (.leaf 3 0x277e29efe7ea0e52251c658056b608e40)) (.node 137399801889577 (.leaf 2 0xe10fd7b8e980) (.leaf 3 0x43574f8d8201c10143738f15aa35440))) (.node 140727623288321 (.node 139636911374209 (.leaf 2 0x1f51401fc1134580) (.leaf 3 0x8126862a3c2f3fa8631414200)) (.node 141806734671871 (.leaf 3 0x1229b7f78747841028314e800) (.leaf 3 0x4067e9affe2acf45f9c0004636600)))) (.node 164565261844493 (.node 160511211110401 (.node 155494613893123 (.leaf 2 0x1c78a9a148015840) (.leaf 3 0x36f1b3018548edfae8c7efd50c0)) (.node 160528693460983 (.leaf 3 0x35620b4e4787ca48cb80ce880) (.leaf 3 0x19898973e8803674d884d949c0))) (.node 169873247174681 (.node 168547397955457 (.leaf 2 0x172d2f9f7fb550c0) (.leaf 3 0x516666c0336a0d533c33931a914000)) (.node 174931441061007 (.leaf 3 0xad31b7aca754765ad73ffdcf000) (.leaf 3 0x1d47c7e6d042914604f3ae4555880))))) (.node 272677775310847 (.node 217705774464511 (.node 210378903762661 (.node 204506394027011 (.leaf 2 0x303e7d1a1d1940) (.leaf 3 0x36041f9c02305cda0f502c7383d5880)) (.node 211105628454909 (.leaf 3 0x9b34e7e800404624650588f354140) (.leaf 3 0x8aa1fa460d2345a00bf81392400))) (.node 228268489834393 (.node 224711038264831 (.leaf 2 0x52a6a23efb7d954940) (.leaf 3 0x166e63386382910c4c301751980)) (.node 240769710268481 (.leaf 3 0x334587b291b0850455a224494b16140) (.leaf 3 0xfc02d7df68cd9fad968a3816940)))) (.node 304357153768963 (.node 281437320267073 (.node 273675047139071 (.leaf 2 0x5f00078c0) (.leaf 3 0x5ef3df765b548d1790c88882ae3400)) (.node 281474439839743 (.leaf 3 0x57fff4003c0028fba581234400) (.leaf 3 0x23e7bd82082cb6d55cfaf7ff00142c0))) (.node 321057395159551 (.node 321022116069379 (.leaf 2 0x3e3cb2835cb96100) (.leaf 3 0x68a5affa001e3f00189ffd1840)) (.node 339706317112121 (.leaf 3 0xd11b07cfb8dc61600205b82fdaa9b54c0) (.leaf 3 0x6a9578e9dd381559aa9eb47f97d0940))))))) (.node 1926136065052769 (.node 756362990525323 (.node 545355619639297 (.node 452968811332139 (.node 420697326580747 (.node 378231999778783 (.leaf 2 0x6acb0a7e02a800fc0) (.leaf 3 0xffffff00ff4449feffff6c457140)) (.node 427950709812853 (.leaf 2 0x24b29d2a85df25324c0) (.leaf 3 0x15a88427805561916eba2c12000))) (.node 481534553348993 (.node 466484241565183 (.leaf 2 0x14c554d50000) (.leaf 3 0x3446d88b0a8f495b5feb6a6b856100)) (.node 541093964804191 (.leaf 3 0xbe543d2642a8d316aff4487d6800) (.leaf 3 0x345a0f0df4ebd30b5f82f8c0855000)))) (.node 567346800099493 (.node 562879086460927 (.node 549616030318549 (.leaf 2 0x7bf000070655100) (.leaf 3 0xbdf7ef800455493040988000556000)) (.node 564938777631511 (.leaf 3 0x1e35bc486a30724023c051a80) (.leaf 3 0x20dfb39cc29540fcfbea9b520c0))) (.node 642041172712321 (.node 621973712285053 (.leaf 2 0x2507beb4d880) (.leaf 3 0x845e53345bd16b44c37d07246a5a5540)) (.node 679493131312129 (.leaf 3 0x255f927efedc484b5f448fd0140) (.leaf 3 0x85deeb586a68bc97cff9062035540))))) (.node 1117101683113981 (.node 1001029633360129 (.node 904891165834441 (.node 841394653161493 (.leaf 2 0x13029e12ee8f57100) (.leaf 3 0x689c69f0e86c80b086d81529e6d968c0)) (.node 905994989207449 (.leaf 3 0x4900af0fd3c12033d3fff2ec512440) (.leaf 3 0x1ac4f7e78afc17b441e900110f0c0))) (.node 1090709007900961 (.node 1019233097236481 (.leaf 2 0x12a4a5bead016000) (.leaf 3 0x23381511b860ae93283feb2ac80d6880)) (.node 1099230256381909 (.leaf 3 0x7e01efff1f22003dc4d900) (.leaf 3 0x4be83ffde8020418a0d80996940)))) (.node 1635857681256613 (.node 1179172265781889 (.node 1125756024913987 (.leaf 2 0x689fbc7e1c40095940) (.leaf 3 0x1004f7bde0881df61083bd2940)) (.node 1294216185380863 (.leaf 3 0x240119bad872c2ac8c293427857840) (.leaf 3 0x4ca7a0ea02203092a8933603ef016a00))) (.node 1688846639036407 (.node 1682315728929313 (.leaf 2 0xc85e7108ced5724440) (.leaf 3 0x3a26f7ffb17fe98ecbb8071197bc55800)) (.node 1755230035316353 (.leaf 3 0xa896b05edc05a3ffa04053c265c0) (.leaf 3 0x469fea0d93e59780cda95fbe00171c0)))))) (.node 7246525464965887 (.node 3450990827673121 (.node 2415662125973461 (.node 2234203365703681 (.node 2164375854530563 (.leaf 2 0x51cd3a141ef598000) (.leaf 3 0x302bca66f8002e92dda4a6d77ff968c0)) (.node 2251793370185731 (.leaf 3 0x2d577ff3e800845efbf8106202c354c0) (.leaf 3 0x12a299e1a88951fda23a0d44d6040))) (.node 3025460619078571 (.node 2548120336529407 (.leaf 2 0x1036cd25ab7597840) (.leaf 3 0x26f9fc43d503d884959dcbe0f717180)) (.node 3377673900388351 (.leaf 3 0x2fd1da11c43e5e3c0ac34ba48b58040) (.leaf 3 0x16a9a899affe4a12e18860020011900)))) (.node 4468372574633599 (.node 3652302681931733 (.node 3595405168636927 (.leaf 2 0x6bfff2140130c0) (.leaf 3 0x33731980050168bef84317053180)) (.node 4362844405465087 (.leaf 3 0xaae5204f413050b761c70e1199040) (.leaf 3 0x281c19f67ffc5797a8b4f21fffad35600))) (.node 5176854867437569 (.node 4503185987207041 (.leaf 2 0xdf0bdfedc3016980) (.leaf 3 0x4920917768b4d4087e9385ffb8019080)) (.node 6543086189232641 (.leaf 3 0x495367a01e4d0b5c188e6111997cd8180) (.leaf 3 0x46080026b39f62182140ee87c818080))))) (.node 20547516533552863 (.node 10871146341715073 (.node 9662574645387733 (.node 8723508079231009 (.leaf 2 0x341259f9bd1058840) (.leaf 3 0x2a2040e140c6115e581e8389c7bbd8000)) (.node 10785909470513053 (.leaf 3 0x20b648b41d907b220bbe8f6ec51d7800) (.leaf 3 0x8ba0185bb92921887cf898c017840))) (.node 14494861782221311 (.node 12103400913108949 (.leaf 2 0xc154fffc67019f4480) (.leaf 3 0x13e1ce059adb9bf7eb3435440)) (.node 18155099221659649 (.leaf 3 0x6ca9852e34bde7019c92cf19bbfe028033b5500) (.leaf 3 0xaea057b65607cccb27bcfec623098800)))) (.node 108086184898330621 (.node 35747253859647361 (.node 23264723287585207 (.leaf 2 0x842f918e12457940) (.leaf 3 0x1de40778ee43806a39315791a99d95a000)) (.node 54043092449165311 (.leaf 3 0x354b3ff7921b265d1b490fffebe00014180c0) (.leaf 3 0x5bf3d1a45100dadc31ffc2fed980946f24c0))) (.node 164365455543369601 (.node 142989015372005503 (.leaf 2 0x1bfc033906d0a13785500) (.leaf 3 0x2480fdc5cfec8480db8ffe7dfff003059040)) (.node 285943393980268543 (.leaf 3 0xdf3ab49ca2e76d40c83877c3e81023835440) (.leaf 3 0x3034fa1f309d501c87713be651607f05d000)))))))), by decide +kernel⟩
private def tabRoot : GoodC 0 := (GoodC.join 4680839167 (GoodC.join 153467927 (GoodC.join 14349463 (GoodC.join 2113471 (GoodC.join 393187 tab0 tab1) (GoodC.join 6291617 tab2 tab3)) (GoodC.join 54195313 (GoodC.join 29827873 tab4 tab5) (GoodC.join 92393031 tab6 tab7))) (GoodC.join 971807621 (GoodC.join 402650111 (GoodC.join 244444441 tab8 tab9) (GoodC.join 627721663 tab10 tab11)) (GoodC.join 2096619069 (GoodC.join 1431990191 tab12 tab13) (GoodC.join 3196050503 tab14 tab15)))) (GoodC.join 149786098941 (GoodC.join 24964306541 (GoodC.join 10365995489 (GoodC.join 6911526143 tab16 tab17) (GoodC.join 15552478943 tab18 tab19)) (GoodC.join 55718679557 (GoodC.join 37146386413 tab20 tab21) (GoodC.join 89455431883 tab22 tab23))) (GoodC.join 1769526525127 (GoodC.join 438922058527 (GoodC.join 252247890229 tab24 tab25) (GoodC.join 824581815383 tab26 tab27)) (GoodC.join 12108900897803 (GoodC.join 3791373950933 tab28 tab29) (GoodC.join 64075203096607 tab30 tab31)))))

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
private def done0 : PLift (Dead 9344 70 [9343,8191,3967,103,1531,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal0 := pack done0.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done1 : PLift (Dead 149504 93 [149503,16381,1531,103,7933,8221,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal1 := pack done1.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done2 : PLift (Dead 16382 65 [16381,1531,103,73,7933,8221]) := ⟨replay [seal1] (by decide +kernel)⟩
private def seal2 := pack done2.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done3 : PLift (Dead 8192 63 [8191,4111,1531,103,73,7933]) := ⟨replay [seal2] (by decide +kernel)⟩
private def seal3 := pack done3.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done4 : PLift (Dead 16448 68 [16447,12241,103,31,9343,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal4 := pack done4.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done5 : PLift (Dead 13184 68 [13183,9343,257,31,8191,12241]) := ⟨replay [] (by decide +kernel)⟩
private def seal5 := pack done5.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done6 : PLift (Dead 13184 52 [13183,6121,73,31,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal6 := pack done6.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done7 : PLift (Dead 12242 46 [12241,73,103,31,8221]) := ⟨replay [] (by decide +kernel)⟩
private def seal7 := pack done7.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done8 : PLift (Dead 13184 64 [13183,6121,73,31,4111,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal8 := pack done8.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done9 : PLift (Dead 12242 58 [12241,73,103,31,4111,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal9 := pack done9.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done10 : PLift (Dead 4112 43 [4111,31,103,73,3061]) := ⟨replay [seal6,seal7,seal8,seal9] (by decide +kernel)⟩
private def seal10 := pack done10.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done11 : PLift (Dead 1048574 113 [1048573,262111,126943,103,73,6121,16447,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal11 := pack done11.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done12 : PLift (Dead 126944 71 [126943,8191,103,73,6121,16447]) := ⟨replay [seal11] (by decide +kernel)⟩
private def seal12 := pack done12.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done13 : PLift (Dead 131072 83 [131071,16381,6121,73,103,257,126943]) := ⟨replay [] (by decide +kernel)⟩
private def seal13 := pack done13.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done14 : PLift (Dead 8192 60 [8191,3967,257,103,73,6121]) := ⟨replay [seal12,seal13] (by decide +kernel)⟩
private def seal14 := pack done14.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done15 : PLift (Dead 6122 47 [6121,73,103,257,3967]) := ⟨replay [seal14] (by decide +kernel)⟩
private def seal15 := pack done15.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done16 : PLift (Dead 3968 46 [3967,257,103,73,3061]) := ⟨replay [seal15] (by decide +kernel)⟩
private def seal16 := pack done16.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done17 : PLift (Dead 4112 45 [4111,383,73,103,991]) := ⟨replay [] (by decide +kernel)⟩
private def seal17 := pack done17.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done18 : PLift (Dead 149504 72 [149503,8221,823,31,383,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal18 := pack done18.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done19 : PLift (Dead 8222 44 [8221,823,31,73,383]) := ⟨replay [seal18] (by decide +kernel)⟩
private def seal19 := pack done19.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done20 : PLift (Dead 131072 73 [131071,4111,383,73,31,823,8191]) := ⟨replay [] (by decide +kernel)⟩
private def seal20 := pack done20.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done21 : PLift (Dead 1568768 114 [1568767,524287,823,257,73,3967,131071,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal21 := pack done21.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done22 : PLift (Dead 1048574 103 [1048573,823,257,73,383,3967,131071,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal22 := pack done22.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done23 : PLift (Dead 524288 95 [524287,8191,823,257,73,383,3967,131071]) := ⟨replay [seal21,seal22] (by decide +kernel)⟩
private def seal23 := pack done23.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done24 : PLift (Dead 8192 59 [8191,823,257,73,383,3967]) := ⟨replay [seal23] (by decide +kernel)⟩
private def seal24 := pack done24.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done25 : PLift (Dead 824 39 [823,257,31,73,383]) := ⟨replay [seal19,seal20,seal24] (by decide +kernel)⟩
private def seal25 := pack done25.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done26 : PLift (Dead 992 42 [991,191,3,43,73,823]) := ⟨replay [] (by decide +kernel)⟩
private def seal26 := pack done26.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done27 : PLift (Dead 131072 74 [131071,8191,73,43,191,991,9871]) := ⟨replay [] (by decide +kernel)⟩
private def seal27 := pack done27.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done28 : PLift (Dead 992 40 [991,191,43,73,617]) := ⟨replay [seal27] (by decide +kernel)⟩
private def seal28 := pack done28.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done29 : PLift (Dead 524288 81 [524287,13183,383,73,43,31,191,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal29 := pack done29.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done30 : PLift (Dead 262112 98 [262111,131071,9343,383,43,78691,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal30 := pack done30.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done31 : PLift (Dead 63488 72 [63487,8191,191,43,103,383,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal31 := pack done31.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done32 : PLift (Dead 9344 61 [9343,383,103,43,31,191,8191]) := ⟨replay [seal30,seal31] (by decide +kernel)⟩
private def seal32 := pack done32.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done33 : PLift (Dead 8192 54 [8191,191,31,43,103,73,383]) := ⟨replay [seal29,seal32] (by decide +kernel)⟩
private def seal33 := pack done33.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done34 : PLift (Dead 4194272 89 [4194271,383,73,103,43,191,3967,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal34 := pack done34.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done35 : PLift (Dead 3968 48 [3967,191,43,103,73,383]) := ⟨replay [seal34] (by decide +kernel)⟩
private def seal35 := pack done35.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done36 : PLift (Dead 192 34 [191,3,31,43,103,73]) := ⟨replay [seal26,seal28,seal33,seal35] (by decide +kernel)⟩
private def seal36 := pack done36.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done37 : PLift (Dead 9344 42 [9343,103,43,31,3,3,127]) := ⟨replay [] (by decide +kernel)⟩
private def seal37 := pack done37.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done38 : PLift (Dead 52322 57 [52321,3,31,43,8191,28031]) := ⟨replay [] (by decide +kernel)⟩
private def seal38 := pack done38.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done39 : PLift (Dead 26162 49 [26161,3,3,31,43,73,8191]) := ⟨replay [seal38] (by decide +kernel)⟩
private def seal39 := pack done39.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done40 : PLift (Dead 131072 83 [131071,52321,25111,31,8191,73727]) := ⟨replay [] (by decide +kernel)⟩
private def seal40 := pack done40.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done41 : PLift (Dead 131072 81 [131071,52321,25111,3,3,8191,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal41 := pack done41.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done42 : PLift (Dead 253952 67 [253951,50221,3,3,8191,52321]) := ⟨replay [] (by decide +kernel)⟩
private def seal42 := pack done42.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done43 : PLift (Dead 1048448 78 [1048447,52321,31,3,3,50221,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal43 := pack done43.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done44 : PLift (Dead 52322 54 [52321,8191,31,3,3,50221]) := ⟨replay [seal42,seal43] (by decide +kernel)⟩
private def seal44 := pack done44.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done45 : PLift (Dead 50222 53 [50221,3,3,31,8191,26161]) := ⟨replay [seal44] (by decide +kernel)⟩
private def seal45 := pack done45.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done46 : PLift (Dead 33024 57 [33023,8191,103,31,3,18541]) := ⟨replay [] (by decide +kernel)⟩
private def seal46 := pack done46.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done47 : PLift (Dead 63488 61 [63487,18541,3,8191,26573]) := ⟨replay [] (by decide +kernel)⟩
private def seal47 := pack done47.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done48 : PLift (Dead 18542 49 [18541,3,3,31,43,103,8191]) := ⟨replay [seal46,seal47] (by decide +kernel)⟩
private def seal48 := pack done48.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done49 : PLift (Dead 25112 55 [25111,8191,103,31,18287]) := ⟨replay [] (by decide +kernel)⟩
private def seal49 := pack done49.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done50 : PLift (Dead 74168 60 [74167,16381,3,31,103,33023]) := ⟨replay [] (by decide +kernel)⟩
private def seal50 := pack done50.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done51 : PLift (Dead 149504 96 [149503,63487,16381,127,3,103,33023,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal51 := pack done51.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done52 : PLift (Dead 8126432 130 [8126431,2113471,16381,103,73,131071,524287,3121087]) := ⟨replay [] (by decide +kernel)⟩
private def seal52 := pack done52.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done53 : PLift (Dead 524288 113 [524287,131071,33023,73,103,16381,48767,253951]) := ⟨replay [seal52] (by decide +kernel)⟩
private def seal53 := pack done53.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done54 : PLift (Dead 33024 57 [33023,73,103,31,3,127,16381]) := ⟨replay [seal50,seal51,seal53] (by decide +kernel)⟩
private def seal54 := pack done54.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done55 : PLift (Dead 131072 84 [131071,28031,103,43,3,127,16381,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal55 := pack done55.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done56 : PLift (Dead 53148 58 [53147,16381,127,31,28031]) := ⟨replay [] (by decide +kernel)⟩
private def seal56 := pack done56.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done57 : PLift (Dead 28032 56 [28031,103,43,31,3,127,16381]) := ⟨replay [seal55,seal56] (by decide +kernel)⟩
private def seal57 := pack done57.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done58 : PLift (Dead 26574 50 [26573,73,31,3,127,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal58 := pack done58.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done59 : PLift (Dead 253952 85 [253951,100447,16381,3,3,26161,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal59 := pack done59.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done60 : PLift (Dead 4194272 120 [4194271,524287,63487,16381,3,43,73,26161,786431]) := ⟨replay [] (by decide +kernel)⟩
private def seal60 := pack done60.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done61 : PLift (Dead 63488 61 [63487,16381,3,3,43,73,26161]) := ⟨replay [seal60] (by decide +kernel)⟩
private def seal61 := pack done61.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done62 : PLift (Dead 786432 101 [786431,253951,73,43,3,16381,52321,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal62 := pack done62.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done63 : PLift (Dead 528384 95 [528383,253951,73,3,16381,52321,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal63 := pack done63.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done64 : PLift (Dead 524288 83 [524287,52321,16381,3,3,43,73,253951]) := ⟨replay [seal62,seal63] (by decide +kernel)⟩
private def seal64 := pack done64.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done65 : PLift (Dead 524288 84 [524287,73,43,3,3,16381,52321,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal65 := pack done65.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done66 : PLift (Dead 6697088 75 [6697087,16381,3,3,31,43,73,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal66 := pack done66.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done67 : PLift (Dead 4194272 73 [4194271,52321,16381,3,3,31,43,73]) := ⟨replay [] (by decide +kernel)⟩
private def seal67 := pack done67.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done68 : PLift (Dead 131072 68 [131071,73,43,31,3,3,16381,52321]) := ⟨replay [seal66,seal67] (by decide +kernel)⟩
private def seal68 := pack done68.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done69 : PLift (Dead 52322 51 [52321,16381,3,3,31,43,73]) := ⟨replay [seal64,seal65,seal68] (by decide +kernel)⟩
private def seal69 := pack done69.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done70 : PLift (Dead 26162 50 [26161,73,43,31,3,3,16381]) := ⟨replay [seal59,seal61,seal69] (by decide +kernel)⟩
private def seal70 := pack done70.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done71 : PLift (Dead 16777184 104 [16777183,131071,25111,103,3,3,127,16381,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal71 := pack done71.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done72 : PLift (Dead 9642624 106 [9642623,131071,103,3,127,16381,63487,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal72 := pack done72.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done73 : PLift (Dead 524288 99 [524287,63487,16381,127,3,3,103,25111,131071]) := ⟨replay [seal71,seal72] (by decide +kernel)⟩
private def seal73 := pack done73.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done74 : PLift (Dead 25112 52 [25111,103,31,3,3,127,16381]) := ⟨replay [seal73] (by decide +kernel)⟩
private def seal74 := pack done74.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done75 : PLift (Dead 306512 71 [306511,73,43,3,127,16381,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal75 := pack done75.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done76 : PLift (Dead 19158 50 [19157,73,43,3,127,16381]) := ⟨replay [seal75] (by decide +kernel)⟩
private def seal76 := pack done76.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done77 : PLift (Dead 253952 63 [253951,16381,3,3,43,103,18541]) := ⟨replay [] (by decide +kernel)⟩
private def seal77 := pack done77.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done78 : PLift (Dead 524288 93 [524287,210943,16381,3,3,43,18541,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal78 := pack done78.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done79 : PLift (Dead 4194272 103 [4194271,1048573,16381,3,3,103,18541,2729983]) := ⟨replay [] (by decide +kernel)⟩
private def seal79 := pack done79.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done80 : PLift (Dead 6291438 96 [6291437,103,43,31,3,16381,131071,4746493]) := ⟨replay [] (by decide +kernel)⟩
private def seal80 := pack done80.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done81 : PLift (Dead 4746494 95 [4746493,1048573,131071,16381,3,3,31,43,103]) := ⟨replay [seal80] (by decide +kernel)⟩
private def seal81 := pack done81.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done82 : PLift (Dead 2373248 94 [2373247,103,43,31,3,3,16381,131071,1048573]) := ⟨replay [seal81] (by decide +kernel)⟩
private def seal82 := pack done82.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done83 : PLift (Dead 1048574 87 [1048573,131071,16381,3,3,31,43,103,18541]) := ⟨replay [seal79,seal82] (by decide +kernel)⟩
private def seal83 := pack done83.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done84 : PLift (Dead 4194272 109 [4194271,524287,18541,103,43,31,3,16381,786431]) := ⟨replay [] (by decide +kernel)⟩
private def seal84 := pack done84.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done85 : PLift (Dead 2729984 115 [2729983,524287,18541,103,3,16381,131071,786431]) := ⟨replay [] (by decide +kernel)⟩
private def seal85 := pack done85.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done86 : PLift (Dead 2373248 111 [2373247,524287,103,43,31,3,16381,131071,786431]) := ⟨replay [] (by decide +kernel)⟩
private def seal86 := pack done86.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done87 : PLift (Dead 786432 104 [786431,131071,16381,3,31,43,103,18541,524287]) := ⟨replay [seal84,seal85,seal86] (by decide +kernel)⟩
private def seal87 := pack done87.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done88 : PLift (Dead 67108352 102 [67108351,524287,18541,31,3,3,16381,566911]) := ⟨replay [] (by decide +kernel)⟩
private def seal88 := pack done88.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done89 : PLift (Dead 524288 86 [524287,18541,103,43,31,3,3,16381,131071]) := ⟨replay [seal83,seal87,seal88] (by decide +kernel)⟩
private def seal89 := pack done89.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done90 : PLift (Dead 131072 67 [131071,16381,3,3,31,43,103,18541]) := ⟨replay [seal89] (by decide +kernel)⟩
private def seal90 := pack done90.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done91 : PLift (Dead 18542 50 [18541,103,43,31,3,3,16381]) := ⟨replay [seal77,seal78,seal90] (by decide +kernel)⟩
private def seal91 := pack done91.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done92 : PLift (Dead 18288 53 [18287,73,103,43,31,16381]) := ⟨replay [] (by decide +kernel)⟩
private def seal92 := pack done92.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done93 : PLift (Dead 16382 49 [16381,127,3,3,31,43,103,73]) := ⟨replay [seal54,seal57,seal58,seal70,seal74,seal76,seal91,seal92] (by decide +kernel)⟩
private def seal93 := pack done93.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done94 : PLift (Dead 63488 66 [63487,8191,73,43,3,3,127,13183]) := ⟨replay [] (by decide +kernel)⟩
private def seal94 := pack done94.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done95 : PLift (Dead 131072 84 [131071,48767,8191,31,3,13183,100447]) := ⟨replay [] (by decide +kernel)⟩
private def seal95 := pack done95.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done96 : PLift (Dead 524288 120 [524287,131071,48767,8191,73,13183,66047,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal96 := pack done96.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done97 : PLift (Dead 131072 90 [131071,48767,8191,73,43,3,13183,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal97 := pack done97.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done98 : PLift (Dead 48768 62 [48767,8191,73,43,31,3,13183]) := ⟨replay [seal95,seal96,seal97] (by decide +kernel)⟩
private def seal98 := pack done98.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done99 : PLift (Dead 149504 74 [149503,13183,127,3,31,8191,33023]) := ⟨replay [] (by decide +kernel)⟩
private def seal99 := pack done99.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done100 : PLift (Dead 8126432 147 [8126431,1048573,73,127,13183,131071,262111,786431,2113471]) := ⟨replay [] (by decide +kernel)⟩
private def seal100 := pack done100.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done101 : PLift (Dead 16777184 139 [16777183,4194271,13183,127,3,73,524221,2113471,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal101 := pack done101.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done102 : PLift (Dead 67631072 148 [67631071,33554167,524221,73,3,524287,13393927,65011447]) := ⟨replay [] (by decide +kernel)⟩
private def seal102 := pack done102.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done103 : PLift (Dead 8126432 134 [8126431,2113471,524221,73,3,127,13183,524287,4194271]) := ⟨replay [seal101,seal102] (by decide +kernel)⟩
private def seal103 := pack done103.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done104 : PLift (Dead 8126432 130 [8126431,2113471,524221,73,3,131071,524287,3348481]) := ⟨replay [] (by decide +kernel)⟩
private def seal104 := pack done104.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done105 : PLift (Dead 2113472 124 [2113471,524221,253951,73,3,127,13183,131071,524287]) := ⟨replay [seal103,seal104] (by decide +kernel)⟩
private def seal105 := pack done105.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done106 : PLift (Dead 2113472 124 [2113471,507901,73,3,127,13183,131071,262111,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal106 := pack done106.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done107 : PLift (Dead 262112 98 [262111,131071,13183,127,3,73,33023,253951]) := ⟨replay [seal100,seal105,seal106] (by decide +kernel)⟩
private def seal107 := pack done107.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done108 : PLift (Dead 1048574 116 [1048573,253951,131071,13183,127,73,33023,196583]) := ⟨replay [] (by decide +kernel)⟩
private def seal108 := pack done108.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done109 : PLift (Dead 2113472 134 [2113471,524287,195071,73,13183,131071,253951,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal109 := pack done109.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done110 : PLift (Dead 524288 121 [524287,195071,33023,8191,73,13183,131071,253951]) := ⟨replay [seal109] (by decide +kernel)⟩
private def seal110 := pack done110.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done111 : PLift (Dead 524288 110 [524287,131071,13183,127,3,31,8191,33023,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal111 := pack done111.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done112 : PLift (Dead 2113472 117 [2113471,253951,131071,13183,127,3,149503,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal112 := pack done112.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done113 : PLift (Dead 253952 104 [253951,131071,13183,127,3,8191,33023,149503]) := ⟨replay [seal112] (by decide +kernel)⟩
private def seal113 := pack done113.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done114 : PLift (Dead 149504 91 [149503,33023,8191,31,3,127,13183,131071]) := ⟨replay [seal111,seal113] (by decide +kernel)⟩
private def seal114 := pack done114.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done115 : PLift (Dead 131072 80 [131071,13183,127,3,31,73,8191,33023]) := ⟨replay [seal107,seal108,seal110,seal114] (by decide +kernel)⟩
private def seal115 := pack done115.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done116 : PLift (Dead 33024 63 [33023,8191,73,31,3,127,13183]) := ⟨replay [seal99,seal115] (by decide +kernel)⟩
private def seal116 := pack done116.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done117 : PLift (Dead 262112 80 [262111,28031,43,3,127,13183,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal117 := pack done117.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done118 : PLift (Dead 4194272 109 [4194271,13183,127,3,31,43,28031,262111,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal118 := pack done118.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done119 : PLift (Dead 1048574 104 [1048573,262111,28031,43,31,3,127,13183,131071]) := ⟨replay [seal118] (by decide +kernel)⟩
private def seal119 := pack done119.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done120 : PLift (Dead 524288 103 [524287,131071,13183,127,3,31,43,28031,262111]) := ⟨replay [seal119] (by decide +kernel)⟩
private def seal120 := pack done120.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done121 : PLift (Dead 262112 84 [262111,28031,43,31,3,127,13183,131071]) := ⟨replay [seal120] (by decide +kernel)⟩
private def seal121 := pack done121.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done122 : PLift (Dead 4194272 122 [4194271,524287,13183,127,3,43,8191,253951,1793983]) := ⟨replay [] (by decide +kernel)⟩
private def seal122 := pack done122.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done123 : PLift (Dead 3348482 118 [3348481,524287,131071,3,43,8191,253951,1793983]) := ⟨replay [] (by decide +kernel)⟩
private def seal123 := pack done123.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done124 : PLift (Dead 1793984 117 [1793983,253951,8191,43,3,127,13183,131071,524287]) := ⟨replay [seal122,seal123] (by decide +kernel)⟩
private def seal124 := pack done124.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done125 : PLift (Dead 8126432 120 [8126431,1048573,28031,8191,3,127,131071,4534951]) := ⟨replay [] (by decide +kernel)⟩
private def seal125 := pack done125.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done126 : PLift (Dead 4194272 117 [4194271,13183,127,3,43,8191,28031,253951,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal126 := pack done126.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done127 : PLift (Dead 1048574 112 [1048573,253951,28031,8191,43,3,127,13183,131071]) := ⟨replay [seal125,seal126] (by decide +kernel)⟩
private def seal127 := pack done127.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done128 : PLift (Dead 8126432 123 [8126431,524287,131071,13183,127,3,43,28031,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal128 := pack done128.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done129 : PLift (Dead 9874085888 181 [9874085887,260045791,1048447,3,127,13183,524287,67108351,2147483647]) := ⟨replay [] (by decide +kernel)⟩
private def seal129 := pack done129.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done130 : PLift (Dead 4534952 121 [4534951,524287,131071,127,3,28031,253951,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal130 := pack done130.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done131 : PLift (Dead 4194272 123 [4194271,524287,13183,127,3,43,28031,253951,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal131 := pack done131.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done132 : PLift (Dead 1048448 118 [1048447,253951,28031,43,3,127,13183,131071,524287]) := ⟨replay [seal128,seal129,seal130,seal131] (by decide +kernel)⟩
private def seal132 := pack done132.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done133 : PLift (Dead 253952 92 [253951,28031,8191,43,3,127,13183,131071]) := ⟨replay [seal124,seal127,seal132] (by decide +kernel)⟩
private def seal133 := pack done133.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done134 : PLift (Dead 131072 79 [131071,13183,127,3,31,43,8191,28031]) := ⟨replay [seal121,seal133] (by decide +kernel)⟩
private def seal134 := pack done134.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done135 : PLift (Dead 28032 62 [28031,8191,43,31,3,127,13183]) := ⟨replay [seal117,seal134] (by decide +kernel)⟩
private def seal135 := pack done135.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done136 : PLift (Dead 253952 71 [253951,13183,127,3,3,8191,25111]) := ⟨replay [] (by decide +kernel)⟩
private def seal136 := pack done136.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done137 : PLift (Dead 1048574 95 [1048573,131071,13183,127,3,3,31,8191,25111]) := ⟨replay [] (by decide +kernel)⟩
private def seal137 := pack done137.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done138 : PLift (Dead 13393928 104 [13393927,524287,25111,31,3,3,131071,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal138 := pack done138.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done139 : PLift (Dead 1048448 101 [1048447,131071,13183,127,3,3,31,25111,524287]) := ⟨replay [seal138] (by decide +kernel)⟩
private def seal139 := pack done139.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done140 : PLift (Dead 131072 75 [131071,13183,127,3,3,31,8191,25111]) := ⟨replay [seal137,seal139] (by decide +kernel)⟩
private def seal140 := pack done140.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done141 : PLift (Dead 25112 58 [25111,8191,31,3,3,127,13183]) := ⟨replay [seal136,seal140] (by decide +kernel)⟩
private def seal141 := pack done141.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done142 : PLift (Dead 13184 55 [13183,127,3,3,31,43,73,8191]) := ⟨replay [seal94,seal98,seal116,seal135,seal141] (by decide +kernel)⟩
private def seal142 := pack done142.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done143 : PLift (Dead 131072 80 [131071,11903,127,103,73,8191,33023]) := ⟨replay [] (by decide +kernel)⟩
private def seal143 := pack done143.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done144 : PLift (Dead 11904 55 [11903,127,3,43,103,73,8191]) := ⟨replay [seal143] (by decide +kernel)⟩
private def seal144 := pack done144.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done145 : PLift (Dead 524288 101 [524287,131071,127,3,3,85303,240607,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal145 := pack done145.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done146 : PLift (Dead 196584 74 [196583,85303,73,103,3,127,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal146 := pack done146.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done147 : PLift (Dead 524288 105 [524287,131071,3,103,73,85303,195071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal147 := pack done147.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done148 : PLift (Dead 195072 80 [195071,85303,8191,73,103,3,131071]) := ⟨replay [seal147] (by decide +kernel)⟩
private def seal148 := pack done148.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done149 : PLift (Dead 149504 82 [149503,85303,8191,103,3,3,127,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal149 := pack done149.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done150 : PLift (Dead 131072 71 [131071,127,3,3,103,73,8191,85303]) := ⟨replay [seal145,seal146,seal148,seal149] (by decide +kernel)⟩
private def seal150 := pack done150.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done151 : PLift (Dead 85304 54 [85303,8191,73,103,3,3,127]) := ⟨replay [seal150] (by decide +kernel)⟩
private def seal151 := pack done151.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done152 : PLift (Dead 79104 59 [79103,8191,73,3,127,10663]) := ⟨replay [] (by decide +kernel)⟩
private def seal152 := pack done152.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done153 : PLift (Dead 131072 71 [131071,10663,3,3,103,8191,74167]) := ⟨replay [] (by decide +kernel)⟩
private def seal153 := pack done153.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done154 : PLift (Dead 85304 57 [85303,3,3,103,8191,74167]) := ⟨replay [] (by decide +kernel)⟩
private def seal154 := pack done154.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done155 : PLift (Dead 524288 94 [524287,63977,73,103,3,127,131071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal155 := pack done155.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done156 : PLift (Dead 524288 90 [524287,131071,127,3,103,73,8191,255907]) := ⟨replay [] (by decide +kernel)⟩
private def seal156 := pack done156.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done157 : PLift (Dead 131072 69 [131071,127,3,103,73,8191,63977]) := ⟨replay [seal155,seal156] (by decide +kernel)⟩
private def seal157 := pack done157.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done158 : PLift (Dead 63978 52 [63977,8191,73,103,3,127]) := ⟨replay [seal157] (by decide +kernel)⟩
private def seal158 := pack done158.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done159 : PLift (Dead 131072 75 [131071,10663,3,103,73,8191,48767]) := ⟨replay [] (by decide +kernel)⟩
private def seal159 := pack done159.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done160 : PLift (Dead 10664 51 [10663,127,3,3,103,73,8191]) := ⟨replay [seal151,seal152,seal153,seal154,seal158,seal159] (by decide +kernel)⟩
private def seal160 := pack done160.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done161 : PLift (Dead 262112 86 [262111,131071,43,31,3,127,9887,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal161 := pack done161.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done162 : PLift (Dead 524288 114 [524287,131071,8191,43,3,127,9887,149503,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal162 := pack done162.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done163 : PLift (Dead 10124288 134 [10124287,1048573,262111,149503,127,3,43,131071,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal163 := pack done163.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done164 : PLift (Dead 1048574 119 [1048573,262111,149503,9887,127,3,43,131071,253951]) := ⟨replay [seal163] (by decide +kernel)⟩
private def seal164 := pack done164.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done165 : PLift (Dead 253952 94 [253951,131071,8191,43,3,127,9887,149503]) := ⟨replay [seal162,seal164] (by decide +kernel)⟩
private def seal165 := pack done165.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done166 : PLift (Dead 131072 70 [131071,8191,73,43,31,3,127,9887]) := ⟨replay [seal161,seal165] (by decide +kernel)⟩
private def seal166 := pack done166.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done167 : PLift (Dead 8126432 120 [8126431,100447,3,127,9887,131071,524287,2096893]) := ⟨replay [] (by decide +kernel)⟩
private def seal167 := pack done167.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done168 : PLift (Dead 524288 107 [524287,131071,9887,127,3,8191,100447,253951]) := ⟨replay [seal167] (by decide +kernel)⟩
private def seal168 := pack done168.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done169 : PLift (Dead 131072 75 [131071,9887,127,3,31,8191,100447]) := ⟨replay [seal168] (by decide +kernel)⟩
private def seal169 := pack done169.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done170 : PLift (Dead 4194272 105 [4194271,1048447,9887,3,31,43,74167,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal170 := pack done170.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done171 : PLift (Dead 524288 92 [524287,74167,8191,43,31,3,9887,131071]) := ⟨replay [seal170] (by decide +kernel)⟩
private def seal171 := pack done171.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done172 : PLift (Dead 131072 73 [131071,9887,3,31,43,8191,74167]) := ⟨replay [seal171] (by decide +kernel)⟩
private def seal172 := pack done172.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done173 : PLift (Dead 74168 56 [74167,8191,43,31,3,9887]) := ⟨replay [seal172] (by decide +kernel)⟩
private def seal173 := pack done173.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done174 : PLift (Dead 1048448 88 [1048447,63487,73,43,3,127,9887,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal174 := pack done174.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done175 : PLift (Dead 63488 64 [63487,8191,73,43,3,127,9887]) := ⟨replay [seal174] (by decide +kernel)⟩
private def seal175 := pack done175.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done176 : PLift (Dead 9888 53 [9887,127,3,31,43,73,8191]) := ⟨replay [seal166,seal169,seal173,seal175] (by decide +kernel)⟩
private def seal176 := pack done176.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done177 : PLift (Dead 524288 104 [524287,210943,43,3,3,127,9343,253951,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal177 := pack done177.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done178 : PLift (Dead 507902 85 [507901,9343,127,3,3,43,210943,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal178 := pack done178.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done179 : PLift (Dead 253952 79 [253951,9343,127,3,3,43,8191,210943]) := ⟨replay [seal177,seal178] (by decide +kernel)⟩
private def seal179 := pack done179.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done180 : PLift (Dead 210944 75 [210943,9343,3,31,43,8191,195071]) := ⟨replay [] (by decide +kernel)⟩
private def seal180 := pack done180.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done181 : PLift (Dead 195072 64 [195071,8191,103,43,31,3,9343]) := ⟨replay [seal180] (by decide +kernel)⟩
private def seal181 := pack done181.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done182 : PLift (Dead 699008 104 [699007,524221,131071,103,31,3,3,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal182 := pack done182.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done183 : PLift (Dead 566912 104 [566911,524221,131071,31,3,3,127,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal183 := pack done183.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done184 : PLift (Dead 524288 97 [524287,9343,127,3,3,31,43,103,131071,524221]) := ⟨replay [seal182,seal183] (by decide +kernel)⟩
private def seal184 := pack done184.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done185 : PLift (Dead 524288 104 [524287,408703,131071,43,3,3,127,9343,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal185 := pack done185.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done186 : PLift (Dead 338582 78 [338581,131071,103,3,3,9343,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal186 := pack done186.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done187 : PLift (Dead 262128 81 [262127,131071,103,31,3,9343,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal187 := pack done187.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done188 : PLift (Dead 262112 77 [262111,9343,127,3,3,31,43,103,131071]) := ⟨replay [seal184,seal185,seal186,seal187] (by decide +kernel)⟩
private def seal188 := pack done188.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done189 : PLift (Dead 699008 111 [699007,253951,9343,3,3,103,8191,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal189 := pack done189.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done190 : PLift (Dead 786432 129 [786431,524287,131071,8191,3,127,9343,253951,566911]) := ⟨replay [] (by decide +kernel)⟩
private def seal190 := pack done190.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done191 : PLift (Dead 780288 122 [780287,524287,131071,8191,3,9343,253951,566911]) := ⟨replay [] (by decide +kernel)⟩
private def seal191 := pack done191.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done192 : PLift (Dead 524288 104 [524287,131071,8191,103,43,3,3,127,9343,253951]) := ⟨replay [seal189,seal190,seal191] (by decide +kernel)⟩
private def seal192 := pack done192.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done193 : PLift (Dead 1048574 118 [1048573,896927,507901,131071,103,43,3,127,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal193 := pack done193.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done194 : PLift (Dead 67108352 142 [67108351,2096893,9343,127,43,103,507901,786431,6291437]) := ⟨replay [] (by decide +kernel)⟩
private def seal194 := pack done194.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done195 : PLift (Dead 2096894 132 [2096893,9343,127,3,43,103,131071,507901,786431,1048573]) := ⟨replay [seal194] (by decide +kernel)⟩
private def seal195 := pack done195.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done196 : PLift (Dead 786432 123 [786431,507901,131071,8191,103,43,3,127,9343,524287]) := ⟨replay [seal195] (by decide +kernel)⟩
private def seal196 := pack done196.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done197 : PLift (Dead 780288 116 [780287,507901,131071,8191,103,43,3,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal197 := pack done197.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done198 : PLift (Dead 4194272 125 [4194271,1048447,9343,3,3,103,507901,699007,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal198 := pack done198.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done199 : PLift (Dead 2096894 121 [2096893,9343,3,3,103,131071,507901,699007,1048573]) := ⟨replay [] (by decide +kernel)⟩
private def seal199 := pack done199.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done200 : PLift (Dead 786432 130 [786431,524287,9343,3,103,8191,131071,507901,699007]) := ⟨replay [] (by decide +kernel)⟩
private def seal200 := pack done200.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done201 : PLift (Dead 699008 112 [699007,507901,131071,8191,103,3,3,9343,524287]) := ⟨replay [seal198,seal199,seal200] (by decide +kernel)⟩
private def seal201 := pack done201.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done202 : PLift (Dead 1048574 120 [1048573,566911,507901,131071,3,3,127,9343,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal202 := pack done202.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done203 : PLift (Dead 2147483648 193 [2147483647,1082128351,1048447,127,3,103,131071,507901,306151423,2147477503]) := ⟨replay [] (by decide +kernel)⟩
private def seal203 := pack done203.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done204 : PLift (Dead 306151424 146 [306151423,1048573,507901,131071,103,3,127,1048447,33816511]) := ⟨replay [seal203] (by decide +kernel)⟩
private def seal204 := pack done204.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done205 : PLift (Dead 1048574 125 [1048573,528383,507901,131071,103,3,127,9343,1048447]) := ⟨replay [seal204] (by decide +kernel)⟩
private def seal205 := pack done205.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done206 : PLift (Dead 524288 105 [524287,9343,127,3,3,43,103,8191,131071,507901]) := ⟨replay [seal193,seal196,seal197,seal201,seal202,seal205] (by decide +kernel)⟩
private def seal206 := pack done206.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done207 : PLift (Dead 524288 119 [524287,253951,9343,127,43,103,8191,131071,294911]) := ⟨replay [] (by decide +kernel)⟩
private def seal207 := pack done207.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done208 : PLift (Dead 1048448 115 [1048447,262127,131071,103,3,9343,253951,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal208 := pack done208.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done209 : PLift (Dead 524288 108 [524287,253951,9343,3,103,8191,131071,262127]) := ⟨replay [seal208] (by decide +kernel)⟩
private def seal209 := pack done209.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done210 : PLift (Dead 262128 89 [262127,131071,8191,103,3,9343,253951]) := ⟨replay [seal209] (by decide +kernel)⟩
private def seal210 := pack done210.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done211 : PLift (Dead 4194272 122 [4194271,1048573,262111,103,3,9343,253951,2097023]) := ⟨replay [] (by decide +kernel)⟩
private def seal211 := pack done211.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done212 : PLift (Dead 1048574 110 [1048573,262111,131071,103,43,3,3,127,9343,253951]) := ⟨replay [seal211] (by decide +kernel)⟩
private def seal212 := pack done212.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done213 : PLift (Dead 8126432 126 [8126431,3587707,524287,127,3,43,103,262111,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal213 := pack done213.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done214 : PLift (Dead 896928 114 [896927,262111,131071,103,43,3,127,253951,524287]) := ⟨replay [seal213] (by decide +kernel)⟩
private def seal214 := pack done214.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done215 : PLift (Dead 8126432 121 [8126431,3145721,127,3,103,262111,803497,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal215 := pack done215.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done216 : PLift (Dead 4194272 132 [4194271,524287,253951,9343,127,3,43,103,262111,786431]) := ⟨replay [] (by decide +kernel)⟩
private def seal216 := pack done216.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done217 : PLift (Dead 33554168 141 [33554167,786431,262111,103,43,127,9343,3145721,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal217 := pack done217.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done218 : PLift (Dead 786432 127 [786431,262111,131071,103,43,3,127,9343,253951,524287]) := ⟨replay [seal216,seal217] (by decide +kernel)⟩
private def seal218 := pack done218.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done219 : PLift (Dead 780288 120 [780287,262111,131071,103,43,3,9343,253951,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal219 := pack done219.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done220 : PLift (Dead 8126432 126 [8126431,699007,262111,103,3,3,9343,524287,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal220 := pack done220.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done221 : PLift (Dead 7698632 124 [7698631,699007,262111,3,3,253951,524287,4194271]) := ⟨replay [] (by decide +kernel)⟩
private def seal221 := pack done221.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done222 : PLift (Dead 699008 116 [699007,262111,131071,103,3,3,9343,253951,524287]) := ⟨replay [seal220,seal221] (by decide +kernel)⟩
private def seal222 := pack done222.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done223 : PLift (Dead 16777184 126 [16777183,566911,262111,131071,3,3,127,9343,8126431]) := ⟨replay [] (by decide +kernel)⟩
private def seal223 := pack done223.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done224 : PLift (Dead 566912 116 [566911,262111,131071,3,3,127,9343,253951,524287]) := ⟨replay [seal223] (by decide +kernel)⟩
private def seal224 := pack done224.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done225 : PLift (Dead 528384 121 [528383,262111,131071,103,3,127,9343,253951,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal225 := pack done225.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done226 : PLift (Dead 699008 98 [699007,131071,103,3,3,9343,253951,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal226 := pack done226.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done227 : PLift (Dead 32505728 117 [32505727,524221,9343,127,3,3,43,103,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal227 := pack done227.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done228 : PLift (Dead 536866808 142 [536866807,103,43,3,3,127,253951,524221,16777183,306151423]) := ⟨replay [] (by decide +kernel)⟩
private def seal228 := pack done228.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done229 : PLift (Dead 67108352 124 [67108351,103,43,3,3,127,9343,253951,524221,16777183]) := ⟨replay [seal228] (by decide +kernel)⟩
private def seal229 := pack done229.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done230 : PLift (Dead 2147483648 175 [2147483647,54001663,43,3,127,9343,253951,524221,16777183,402650111]) := ⟨replay [] (by decide +kernel)⟩
private def seal230 := pack done230.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done231 : PLift (Dead 16777184 115 [16777183,524221,253951,9343,127,3,3,43,103,131071]) := ⟨replay [seal229,seal230] (by decide +kernel)⟩
private def seal231 := pack done231.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done232 : PLift (Dead 524288 110 [524287,131071,103,43,3,3,127,9343,253951,524221]) := ⟨replay [seal227,seal231] (by decide +kernel)⟩
private def seal232 := pack done232.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done233 : PLift (Dead 524222 91 [524221,253951,9343,127,3,3,43,103,131071]) := ⟨replay [seal226,seal232] (by decide +kernel)⟩
private def seal233 := pack done233.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done234 : PLift (Dead 528384 103 [528383,262111,131071,103,3,127,9343,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal234 := pack done234.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done235 : PLift (Dead 100650624 117 [100650623,507901,9343,127,3,43,103,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal235 := pack done235.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done236 : PLift (Dead 90166184 113 [90166183,507901,9343,127,3,3,103,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal236 := pack done236.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done237 : PLift (Dead 536866808 122 [536866807,524287,262111,103,43,3,3,127,9343,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal237 := pack done237.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done238 : PLift (Dead 306151424 134 [306151423,524287,262111,103,43,3,3,127,507901,67108351]) := ⟨replay [] (by decide +kernel)⟩
private def seal238 := pack done238.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done239 : PLift (Dead 67108352 119 [67108351,507901,9343,127,3,3,43,103,262111,524287]) := ⟨replay [seal237,seal238] (by decide +kernel)⟩
private def seal239 := pack done239.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done240 : PLift (Dead 2147483648 170 [2147483647,54001663,9343,127,3,43,131071,262111,524287,1560271871]) := ⟨replay [] (by decide +kernel)⟩
private def seal240 := pack done240.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done241 : PLift (Dead 2147483648 163 [2147483647,507901,9343,127,3,43,131071,262111,524287,1296039911]) := ⟨replay [] (by decide +kernel)⟩
private def seal241 := pack done241.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done242 : PLift (Dead 51539509184 144 [51539509183,54001663,507901,9343,127,3,43,131071,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal242 := pack done242.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done243 : PLift (Dead 805304832 138 [805304831,262111,131071,43,3,127,9343,507901,54001663]) := ⟨replay [seal242] (by decide +kernel)⟩
private def seal243 := pack done243.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done244 : PLift (Dead 799014912 150 [799014911,524287,262111,131071,43,3,9343,507901,54001663]) := ⟨replay [] (by decide +kernel)⟩
private def seal244 := pack done244.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done245 : PLift (Dead 54001664 129 [54001663,507901,9343,127,3,3,43,131071,262111,524287]) := ⟨replay [seal240,seal241,seal243,seal244] (by decide +kernel)⟩
private def seal245 := pack done245.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done246 : PLift (Dead 306151424 116 [306151423,524221,103,43,3,3,127,507901,67108351]) := ⟨replay [] (by decide +kernel)⟩
private def seal246 := pack done246.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done247 : PLift (Dead 67108352 101 [67108351,507901,9343,127,3,3,43,103,524221]) := ⟨replay [seal246] (by decide +kernel)⟩
private def seal247 := pack done247.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done248 : PLift (Dead 54001664 111 [54001663,507901,9343,127,3,3,43,131071,524221]) := ⟨replay [] (by decide +kernel)⟩
private def seal248 := pack done248.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done249 : PLift (Dead 507902 91 [507901,9343,127,3,3,43,103,131071,262111]) := ⟨replay [seal234,seal235,seal236,seal239,seal245,seal247,seal248] (by decide +kernel)⟩
private def seal249 := pack done249.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done250 : PLift (Dead 262112 90 [262111,131071,103,43,3,3,127,9343,253951]) := ⟨replay [seal212,seal214,seal215,seal218,seal219,seal222,seal224,seal225,seal233,seal249] (by decide +kernel)⟩
private def seal250 := pack done250.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done251 : PLift (Dead 253952 85 [253951,9343,127,3,3,43,103,8191,131071]) := ⟨replay [seal192,seal206,seal207,seal210,seal250] (by decide +kernel)⟩
private def seal251 := pack done251.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done252 : PLift (Dead 699008 109 [699007,210943,9343,3,3,31,8191,131071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal252 := pack done252.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done253 : PLift (Dead 524288 102 [524287,131071,8191,43,31,3,3,127,9343,210943]) := ⟨replay [seal252] (by decide +kernel)⟩
private def seal253 := pack done253.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done254 : PLift (Dead 524288 103 [524287,210943,9343,3,3,8191,131071,338581]) := ⟨replay [] (by decide +kernel)⟩
private def seal254 := pack done254.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done255 : PLift (Dead 1265658 108 [1265657,262111,131071,43,31,3,127,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal255 := pack done255.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done256 : PLift (Dead 1048574 108 [1048573,262111,131071,43,31,3,3,127,9343,210943]) := ⟨replay [] (by decide +kernel)⟩
private def seal256 := pack done256.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done257 : PLift (Dead 524288 107 [524287,210943,9343,127,3,3,31,43,131071,262111]) := ⟨replay [seal255,seal256] (by decide +kernel)⟩
private def seal257 := pack done257.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done258 : PLift (Dead 524222 89 [524221,210943,9343,127,3,3,31,43,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal258 := pack done258.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done259 : PLift (Dead 262112 88 [262111,131071,43,31,3,3,127,9343,210943]) := ⟨replay [seal257,seal258] (by decide +kernel)⟩
private def seal259 := pack done259.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done260 : PLift (Dead 3587708 111 [3587707,253951,131071,43,3,127,210943,2096893]) := ⟨replay [] (by decide +kernel)⟩
private def seal260 := pack done260.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done261 : PLift (Dead 1048448 108 [1048447,253951,131071,43,3,127,210943,896927]) := ⟨replay [seal260] (by decide +kernel)⟩
private def seal261 := pack done261.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done262 : PLift (Dead 2096894 122 [2096893,786431,210943,9343,127,3,43,131071,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal262 := pack done262.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done263 : PLift (Dead 699008 103 [699007,210943,9343,3,3,8191,131071,253951]) := ⟨replay [] (by decide +kernel)⟩
private def seal263 := pack done263.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done264 : PLift (Dead 8126432 121 [8126431,524287,9343,127,3,43,8191,131071,1265657]) := ⟨replay [] (by decide +kernel)⟩
private def seal264 := pack done264.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done265 : PLift (Dead 33554168 124 [33554167,1265657,253951,8191,43,3,127,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal265 := pack done265.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done266 : PLift (Dead 1265658 116 [1265657,253951,131071,8191,43,3,127,9343,524287]) := ⟨replay [seal264,seal265] (by decide +kernel)⟩
private def seal266 := pack done266.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done267 : PLift (Dead 32505728 128 [32505727,1048573,131071,8191,3,3,127,210943,12855967]) := ⟨replay [] (by decide +kernel)⟩
private def seal267 := pack done267.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done268 : PLift (Dead 195034352 133 [195034351,210943,9343,127,3,43,8191,1048573,67108351]) := ⟨replay [] (by decide +kernel)⟩
private def seal268 := pack done268.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done269 : PLift (Dead 1048574 116 [1048573,253951,131071,8191,43,3,3,127,9343,210943]) := ⟨replay [seal267,seal268] (by decide +kernel)⟩
private def seal269 := pack done269.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done270 : PLift (Dead 67108352 143 [67108351,16777183,210943,9343,127,3,3,43,1048447,32505727]) := ⟨replay [] (by decide +kernel)⟩
private def seal270 := pack done270.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done271 : PLift (Dead 16777184 127 [16777183,210943,9343,127,3,3,43,131071,253951,1048447]) := ⟨replay [seal270] (by decide +kernel)⟩
private def seal271 := pack done271.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done272 : PLift (Dead 12855968 127 [12855967,524287,210943,127,3,3,131071,253951,1048447]) := ⟨replay [] (by decide +kernel)⟩
private def seal272 := pack done272.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done273 : PLift (Dead 195034352 139 [195034351,524287,210943,9343,127,3,43,1048447,67108351]) := ⟨replay [] (by decide +kernel)⟩
private def seal273 := pack done273.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done274 : PLift (Dead 1048448 122 [1048447,253951,131071,43,3,3,127,9343,210943,524287]) := ⟨replay [seal271,seal272,seal273] (by decide +kernel)⟩
private def seal274 := pack done274.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done275 : PLift (Dead 524288 115 [524287,210943,9343,127,3,3,43,8191,131071,253951]) := ⟨replay [seal266,seal269,seal274] (by decide +kernel)⟩
private def seal275 := pack done275.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done276 : PLift (Dead 1048448 104 [1048447,131071,43,3,3,127,9343,210943,507901]) := ⟨replay [] (by decide +kernel)⟩
private def seal276 := pack done276.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done277 : PLift (Dead 253952 96 [253951,131071,8191,43,3,3,127,9343,210943]) := ⟨replay [seal261,seal262,seal263,seal275,seal276] (by decide +kernel)⟩
private def seal277 := pack done277.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done278 : PLift (Dead 210944 83 [210943,9343,127,3,3,31,43,8191,131071]) := ⟨replay [seal253,seal254,seal259,seal277] (by decide +kernel)⟩
private def seal278 := pack done278.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done279 : PLift (Dead 524288 95 [524287,196583,9343,3,103,131071,338581]) := ⟨replay [] (by decide +kernel)⟩
private def seal279 := pack done279.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done280 : PLift (Dead 4194272 112 [4194271,253951,103,43,3,127,9343,196583,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal280 := pack done280.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done281 : PLift (Dead 4194272 113 [4194271,196583,9343,127,43,103,253951,3145721]) := ⟨replay [] (by decide +kernel)⟩
private def seal281 := pack done281.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done282 : PLift (Dead 306151424 144 [306151423,33554167,524287,127,3,43,103,3145327,260045791]) := ⟨replay [] (by decide +kernel)⟩
private def seal282 := pack done282.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done283 : PLift (Dead 260045792 129 [260045791,3145327,103,43,3,127,9343,524287,33554167]) := ⟨replay [seal282] (by decide +kernel)⟩
private def seal283 := pack done283.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done284 : PLift (Dead 33554168 124 [33554167,524287,9343,127,3,43,103,3145327,8126431]) := ⟨replay [seal283] (by decide +kernel)⟩
private def seal284 := pack done284.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done285 : PLift (Dead 8126432 121 [8126431,3145327,103,43,3,127,9343,524287,4194271]) := ⟨replay [seal284] (by decide +kernel)⟩
private def seal285 := pack done285.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done286 : PLift (Dead 4194272 116 [4194271,524287,9343,127,3,43,103,253951,3145327]) := ⟨replay [seal285] (by decide +kernel)⟩
private def seal286 := pack done286.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done287 : PLift (Dead 3145328 111 [3145327,253951,131071,103,43,3,127,9343,524287]) := ⟨replay [seal286] (by decide +kernel)⟩
private def seal287 := pack done287.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done288 : PLift (Dead 524288 107 [524287,196583,9343,127,3,43,103,131071,253951]) := ⟨replay [seal280,seal281,seal287] (by decide +kernel)⟩
private def seal288 := pack done288.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done289 : PLift (Dead 253952 88 [253951,131071,103,43,3,127,9343,196583]) := ⟨replay [seal288] (by decide +kernel)⟩
private def seal289 := pack done289.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done290 : PLift (Dead 196584 75 [196583,9343,127,3,31,43,103,131071]) := ⟨replay [seal279,seal289] (by decide +kernel)⟩
private def seal290 := pack done290.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done291 : PLift (Dead 524288 100 [524287,131071,8191,103,43,31,3,9343,195071]) := ⟨replay [] (by decide +kernel)⟩
private def seal291 := pack done291.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done292 : PLift (Dead 524288 105 [524287,195071,9343,3,31,43,103,131071,262111]) := ⟨replay [] (by decide +kernel)⟩
private def seal292 := pack done292.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done293 : PLift (Dead 4194272 118 [4194271,253951,8191,103,43,3,9343,195071,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal293 := pack done293.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done294 : PLift (Dead 524288 113 [524287,195071,9343,3,43,103,8191,131071,253951]) := ⟨replay [seal293] (by decide +kernel)⟩
private def seal294 := pack done294.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done295 : PLift (Dead 253952 94 [253951,131071,8191,103,43,3,9343,195071]) := ⟨replay [seal294] (by decide +kernel)⟩
private def seal295 := pack done295.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done296 : PLift (Dead 195072 81 [195071,9343,3,31,43,103,8191,131071]) := ⟨replay [seal291,seal292,seal295] (by decide +kernel)⟩
private def seal296 := pack done296.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done297 : PLift (Dead 156972 74 [156971,9343,3,31,43,8191,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal297 := pack done297.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done298 : PLift (Dead 131072 72 [131071,8191,103,43,31,3,3,127,9343]) := ⟨replay [seal188,seal251,seal278,seal290,seal296,seal297] (by decide +kernel)⟩
private def seal298 := pack done298.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done299 : PLift (Dead 1048448 101 [1048447,131071,9343,3,31,103,131063,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal299 := pack done299.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done300 : PLift (Dead 131064 58 [131063,8191,103,31,3,9343]) := ⟨replay [seal299] (by decide +kernel)⟩
private def seal300 := pack done300.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done301 : PLift (Dead 95232 65 [95231,8191,103,43,3,127,9343]) := ⟨replay [] (by decide +kernel)⟩
private def seal301 := pack done301.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done302 : PLift (Dead 253952 76 [253951,9343,127,3,43,8191,79103]) := ⟨replay [] (by decide +kernel)⟩
private def seal302 := pack done302.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done303 : PLift (Dead 79104 63 [79103,8191,43,31,3,127,9343]) := ⟨replay [seal302] (by decide +kernel)⟩
private def seal303 := pack done303.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done304 : PLift (Dead 786432 101 [786431,66047,8191,103,31,127,9343,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal304 := pack done304.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done305 : PLift (Dead 2096894 93 [2096893,524287,9343,127,3,3,43,103,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal305 := pack done305.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done306 : PLift (Dead 524288 85 [524287,9343,127,3,3,43,103,8191,63487]) := ⟨replay [seal305] (by decide +kernel)⟩
private def seal306 := pack done306.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done307 : PLift (Dead 9344 55 [9343,127,3,3,31,43,103,8191]) := ⟨replay [seal179,seal181,seal298,seal300,seal301,seal303,seal304,seal306] (by decide +kernel)⟩
private def seal307 := pack done307.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done308 : PLift (Dead 8192 48 [8191,73,103,43,31,3,3,127]) := ⟨replay [seal39,seal40,seal41,seal45,seal48,seal49,seal93,seal142,seal144,seal160,seal176,seal307] (by decide +kernel)⟩
private def seal308 := pack done308.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done309 : PLift (Dead 13184 43 [13183,3,3,43,73,7873]) := ⟨replay [] (by decide +kernel)⟩
private def seal309 := pack done309.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done310 : PLift (Dead 210944 71 [210943,9343,3,3,43,7873,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal310 := pack done310.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done311 : PLift (Dead 9344 43 [9343,3,3,43,103,7873]) := ⟨replay [seal310] (by decide +kernel)⟩
private def seal311 := pack done311.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done312 : PLift (Dead 131072 60 [131071,6277,31,3,3,127,13183]) := ⟨replay [] (by decide +kernel)⟩
private def seal312 := pack done312.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done313 : PLift (Dead 12554 37 [12553,127,3,3,31,103]) := ⟨replay [] (by decide +kernel)⟩
private def seal313 := pack done313.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done314 : PLift (Dead 52322 48 [52321,6143,73,43,31,3]) := ⟨replay [] (by decide +kernel)⟩
private def seal314 := pack done314.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done315 : PLift (Dead 26162 47 [26161,3,31,43,73,6143]) := ⟨replay [seal314] (by decide +kernel)⟩
private def seal315 := pack done315.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done316 : PLift (Dead 25112 49 [25111,127,3,31,103,6143]) := ⟨replay [] (by decide +kernel)⟩
private def seal316 := pack done316.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done317 : PLift (Dead 63488 59 [63487,73,103,43,3,127,24571]) := ⟨replay [] (by decide +kernel)⟩
private def seal317 := pack done317.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done318 : PLift (Dead 253952 86 [253951,33023,73,103,127,24571,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal318 := pack done318.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done319 : PLift (Dead 33024 56 [33023,73,103,31,127,24571]) := ⟨replay [seal318] (by decide +kernel)⟩
private def seal319 := pack done319.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done320 : PLift (Dead 28032 55 [28031,103,43,31,127,24571]) := ⟨replay [] (by decide +kernel)⟩
private def seal320 := pack done320.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done321 : PLift (Dead 24572 48 [24571,127,3,31,43,103,73]) := ⟨replay [seal317,seal319,seal320] (by decide +kernel)⟩
private def seal321 := pack done321.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done322 : PLift (Dead 524288 105 [524287,131071,18541,3,43,6143,63487,210943]) := ⟨replay [] (by decide +kernel)⟩
private def seal322 := pack done322.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done323 : PLift (Dead 18542 47 [18541,3,31,43,103,6143]) := ⟨replay [seal322] (by decide +kernel)⟩
private def seal323 := pack done323.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done324 : PLift (Dead 253952 66 [253951,6143,73,43,3,127,13183]) := ⟨replay [] (by decide +kernel)⟩
private def seal324 := pack done324.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done325 : PLift (Dead 524288 83 [524287,13183,127,3,31,43,6143,149503]) := ⟨replay [] (by decide +kernel)⟩
private def seal325 := pack done325.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done326 : PLift (Dead 11184128 100 [11184127,131071,6143,73,31,3,13183,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal326 := pack done326.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done327 : PLift (Dead 8454144 105 [8454143,131071,6143,73,31,127,13183,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal327 := pack done327.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done328 : PLift (Dead 8126402 90 [8126401,6143,73,43,3,127,13183,524287]) := ⟨replay [] (by decide +kernel)⟩
private def seal328 := pack done328.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done329 : PLift (Dead 524288 89 [524287,13183,127,3,31,43,73,6143,131071]) := ⟨replay [seal326,seal327,seal328] (by decide +kernel)⟩
private def seal329 := pack done329.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done330 : PLift (Dead 131072 70 [131071,6143,73,43,31,3,127,13183]) := ⟨replay [seal329] (by decide +kernel)⟩
private def seal330 := pack done330.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done331 : PLift (Dead 6144 46 [6143,73,103,43,31,3,127]) := ⟨replay [seal315,seal316,seal321,seal323,seal324,seal325,seal330] (by decide +kernel)⟩
private def seal331 := pack done331.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done332 : PLift (Dead 131072 77 [131071,28031,127,3,103,5503,63487]) := ⟨replay [] (by decide +kernel)⟩
private def seal332 := pack done332.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done333 : PLift (Dead 52322 44 [52321,5503,73,31,3,3]) := ⟨replay [] (by decide +kernel)⟩
private def seal333 := pack done333.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done334 : PLift (Dead 26162 43 [26161,3,3,31,73,5503]) := ⟨replay [seal333] (by decide +kernel)⟩
private def seal334 := pack done334.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done335 : PLift (Dead 524288 79 [524287,18541,3,3,31,103,5503,131071]) := ⟨replay [] (by decide +kernel)⟩
private def seal335 := pack done335.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done336 : PLift (Dead 131072 60 [131071,5503,103,31,3,3,18541]) := ⟨replay [seal335] (by decide +kernel)⟩
private def seal336 := pack done336.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done337 : PLift (Dead 18542 43 [18541,3,3,31,103,5503]) := ⟨replay [seal336] (by decide +kernel)⟩
private def seal337 := pack done337.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done338 : PLift (Dead 5504 42 [5503,73,103,31,3,3,127]) := ⟨replay [seal332,seal334,seal337] (by decide +kernel)⟩
private def seal338 := pack done338.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done339 : PLift (Dead 4944 39 [4943,73,43,31,3,127]) := ⟨replay [] (by decide +kernel)⟩
private def seal339 := pack done339.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done340 : PLift (Dead 4128 40 [4127,73,103,31,3,127]) := ⟨replay [] (by decide +kernel)⟩
private def seal340 := pack done340.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done341 : PLift (Dead 128 35 [127,3,3,31,43,103,73]) := ⟨replay [seal37,seal308,seal309,seal311,seal312,seal313,seal331,seal338,seal339,seal340] (by decide +kernel)⟩
private def seal341 := pack done341.down

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def done342 : PLift (Dead 44 27 [3,3,31,37,43,103]) := ⟨replay [seal0,seal3,seal4,seal5,seal10,seal16,seal17,seal25,seal36,seal341] (by decide +kernel)⟩
private def seal342 := pack done342.down

private theorem no_solution : Dead 44 27 [3,3,31,37,43,103] := seal342.dead

theorem root_implies_leaf (dead : Dead 44 27 [3,3,31,37,43,103]) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H3 := by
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
    have e : ([3,3,31,37,43,103] : List ℕ).prod = 45720567 := by decide
    exact ⟨a, by rw [e]; exact ha⟩
  · have e : 3*([3,3,31,37,43,103] : List ℕ).prod = 137161701 := by decide
    rw [e]
    change 134217728*(∏ q ∈ Q,(q+1)) < 137161701*∏ q ∈ Q,q
    change 2^27*(∏ q ∈ Q,(q+1)) < 3*45720567*(∏ q ∈ Q,q) at below
    omega
  · have e : 3*([3,3,31,37,43,103] : List ℕ).prod = 137161701 := by decide
    rw [e]
    change 2^64*137161701*(∏ q ∈ Q,q) ≤ (2^64+1)*134217728*∏ q ∈ Q,(q+1)
    change 2^256*(3*45720567)*(∏ q ∈ Q,q) ≤ (2^256+1)*(2^27)*(∏ q ∈ Q,(q+1)) at near
    change 2^27*(∏ q ∈ Q,(q+1)) < 3*45720567*(∏ q ∈ Q,q) at below
    linarith

end Supply43H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H3 :=
  Supply43H3.root_implies_leaf Supply43H3.no_solution
