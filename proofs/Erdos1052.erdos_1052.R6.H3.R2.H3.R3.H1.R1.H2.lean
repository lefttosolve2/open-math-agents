import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1
/- References:
S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quarterly 27 (1989), 317–322, https://www.fq.math.ca/Scanned/27-4/graham.pdf (decreasing chains).
Repository: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.lean (forest product comparison).
Repository: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean (smooth reciprocal bound).
-/
/-! Euler product bounds in the branch with no factor five. -/

namespace FreiFiveFree
open Finset

private lemma supplier_unique {n p r s : ℕ} (hn : n ≠ 0)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2*n)
    (pp : p.Prime) (p2 : p ≠ 2) (h1 : n.factorization p = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (dr : p ∣ 1+r^n.factorization r) (ds : p ∣ 1+s^n.factorization s) : r = s := by
  classical
  have nz (i : ℕ) : 1+i^n.factorization i ≠ 0 := by omega
  have f := Nat.factorization_prod_apply (p:=p) (fun i (_ : i ∈ n.primeFactors) => nz i)
  rw [bal, Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)), zero_add, h1] at f
  by_contra ne
  have hsub : {r,s} ⊆ n.primeFactors := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have h := sum_le_sum_of_subset (f := fun i => (1+i^n.factorization i).factorization p) hsub
  rw [sum_insert (by simpa using ne), sum_singleton, ← f] at h
  have a := (pp.dvd_iff_one_le_factorization (nz r)).mp dr
  have b := (pp.dvd_iff_one_le_factorization (nz s)).mp ds
  omega

private noncomputable def abundance (p : ℕ) : ℝ := ((p:ℝ)+1)/p
private noncomputable def potential (p : ℕ) : ℝ :=
  if p=7 then 728/663 else if p=13 then 52/51 else (p:ℝ)/(p-1)
private noncomputable def cap (p : ℕ) : ℝ := ((p:ℝ)+1)/(p-1)

private lemma potential_bounds {p : ℕ} (h : 7 ≤ p) :
    1 ≤ potential p ∧ abundance p * potential p ≤ cap p := by
  by_cases e : p=7
  · subst p; norm_num [potential, abundance, cap]
  by_cases e' : p=13
  · subst p; norm_num [potential, abundance, cap]
  have hp : (7:ℝ) ≤ p := by exact_mod_cast h
  simp only [potential, if_neg e, if_neg e']
  constructor
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · unfold abundance cap
    field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
    rfl

-- The smaller potentials at seven and thirteen use that 25 is not prime.
private lemma edge {p r : ℕ} (hp : p.Prime) (p7 : 7 ≤ p) (r7 : 7 ≤ r)
    (hr : r.Prime) (po : p%2=1) (pm : p%3=1) (rm : r%3=1)
    (hd : r ∣ p+1) : abundance p * potential p ≤ potential r := by
  obtain ⟨k, hk⟩ : 2*r ∣ p+1 := ((Nat.coprime_primes Nat.prime_two hr).mpr (by omega)).mul_dvd_of_dvd_of_dvd (by omega) hd
  have kp : 1 ≤ k := by by_contra! h; interval_cases k; simp at hk
  have k3 : k%3=1 := by
    have h := congrArg (· % 3) hk
    rw [Nat.mul_mod (2*r), Nat.mul_mod 2 r, rm] at h
    norm_num at h
    omega
  have large : 2*r ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨k,hk⟩
  have pc : (7:ℝ) ≤ p := by exact_mod_cast p7
  have rc : (7:ℝ) ≤ r := by exact_mod_cast r7
  by_cases e : r=13
  · subst r
    have n25 : p ≠ 25 := by rintro rfl; exact (by decide : ¬ Nat.Prime 25) hp
    have h103 : 103 ≤ p := by
      by_cases z : k=1
      · subst k; norm_num at hk; omega
      · have : 4 ≤ k := by omega
        omega
    have a : (103:ℝ) ≤ p := by exact_mod_cast h103
    refine (potential_bounds p7).2.trans ?_
    norm_num [potential, cap]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  by_cases e' : r=7
  · subst r
    by_cases z : k=1
    · subst k; norm_num at hk
      have : p=13 := by omega
      subst p; norm_num [abundance,potential]
    · have h55 : 55 ≤ p := by
        have : 4 ≤ k := by omega
        omega
      have a : (55:ℝ) ≤ p := by exact_mod_cast h55
      refine (potential_bounds p7).2.trans ?_
      norm_num [potential, cap]
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
  refine (potential_bounds p7).2.trans ?_
  simp only [potential, if_neg e, if_neg e', cap]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have z : 2*(r:ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast large
  nlinarith

private lemma forest (P I : Finset ℕ) (f : ℕ → ℕ) (sub : I ⊆ P)
    (lo : ∀ p ∈ P, 7 ≤ p) (child : ∀ p ∈ I, f p ∈ P) (inj : Set.InjOn f I)
    (step : ∀ p ∈ I, abundance p * potential p ≤ potential (f p)) :
    ∏ p ∈ P, abundance p ≤ ∏ p ∈ P \ I, abundance p * potential p := by
  classical
  have one (p : ℕ) (hp : p ∈ P) := (potential_bounds (lo p hp)).1
  have pos : 0 < ∏ p ∈ P, potential p := prod_pos fun p hp => zero_lt_one.trans_le (one p hp)
  have prodI : ∏ p ∈ I, abundance p * potential p ≤ ∏ p ∈ P, potential p := by
    refine (prod_le_prod (fun p hp => ?_) step).trans ?_
    · exact mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (one p (sub hp)))
    rw [← prod_image inj]
    have inc : I.image f ⊆ P := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact child q hq
    exact prod_le_prod_of_subset_of_one_le inc (fun p hp => zero_le_one.trans (one p (inc hp)))
      (fun p hp _ => one p hp)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [← prod_mul_distrib, ← prod_sdiff sub]
  exact mul_le_mul_of_nonneg_left prodI (prod_nonneg fun p hp =>
    mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (one p (mem_sdiff.mp hp).1)))

private lemma geom {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (J : Finset ℕ) :
    ∑ j ∈ J, x^j ≤ 1/(1-x) := by
  refine (sum_le_sum_of_subset_of_nonneg (t:=range (J.sup id + 1)) (fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))) (fun j _ _ => pow_nonneg h0 j)).trans ?_
  rw [range_eq_Ico]
  simpa using (geom_sum_Ico_le_of_lt_one (m:=0) (n:=J.sup id+1) h0 h1)

private lemma smooth (S : Finset ℕ) (pr : ∀ z∈S, Nat.Prime z) (U : Finset ℕ)
    (hU : ∀ u∈U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r∣u → r∈S) :
    ∑ u∈U, 1/(u:ℝ) ≤ ∏ z∈S, (z:ℝ)/(z-1) := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have inc : U ⊆ {1} := by
      intro u hu
      by_contra h
      have ne : u ≠ 1 := fun e => h (mem_singleton.mpr e)
      exact notMem_empty _ ((hU u hu).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd u))
    simpa using sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => 1/(u:ℝ)) inc (fun _ _ _ => by positivity)
  | @insert z S hz ih =>
    let g (u : ℕ) := u / z ^ u.factorization z
    let V := U.image g
    have zp := pr z (mem_insert_self ..)
    have zr : (2:ℝ) ≤ z := by exact_mod_cast zp.two_le
    have eq (u : ℕ) : z ^ u.factorization z * g u = u := Nat.ordProj_mul_ordCompl_eq_self u z
    have hs (v : ℕ) (hv : v∈V) : v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r∣v → r∈S := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      refine ⟨(Nat.ordCompl_pos z (hU u hu).1).ne', ?_⟩
      intro r rp rd
      rcases mem_insert.mp ((hU u hu).2 r rp (rd.trans (Nat.ordCompl_dvd u z))) with rfl|h
      · exact (Nat.not_dvd_ordCompl zp (hU u hu).1 rd).elim
      · exact h
    have fiber (v : ℕ) (hv : v∈V) :
        ∑ u∈U.filter (fun u => g u=v), 1/(u:ℝ) ≤ ((z:ℝ)/(z-1)) * (1/(v:ℝ)) := by
      let W := U.filter (fun u => g u=v)
      let f (u : ℕ) := u.factorization z
      have data (u : ℕ) (hu : u∈W) : z ^ f u * v = u := by
        rw [← (mem_filter.mp hu).2]; exact eq u
      have inj : Set.InjOn f W := fun a ha b hb e => by rw [←data a ha, ←data b hb, e]
      change ∑ u∈W, 1/(u:ℝ) ≤ _
      calc
        _ = ∑ w∈W.image f, (1/(v:ℝ))*(1/(z:ℝ))^w := by
          rw [sum_image inj]
          apply sum_congr rfl
          intro u hu
          have e : (z:ℝ)^f u * (v:ℝ) = (u:ℝ) := by exact_mod_cast data u hu
          rw [←e, one_div_pow, one_div_mul_one_div, mul_comm]
        _ ≤ _ := by
          rw [←mul_sum, mul_comm ((z:ℝ)/(z-1))]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (geom (x:=1/(z:ℝ)) (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) _).trans ?_
          apply le_of_eq
          field_simp [show (z:ℝ) ≠ 0 by linarith, show (z:ℝ)-1 ≠ 0 by linarith]
    rw [← sum_fiberwise_of_maps_to (g:=g) (t:=V) (fun u hu => mem_image_of_mem g hu), prod_insert hz]
    refine (sum_le_sum fiber).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ih (fun z hz => pr z (mem_insert_of_mem hz)) V hs)
      (div_nonneg (by positivity) (by linarith))

private lemma parity_geom (J : Finset ℕ) (b : ℕ) (h : ∀ k∈J, b≤k ∧ k%2=b%2) :
    ∑ k∈J, (1/2:ℝ)^k ≤ (1/2:ℝ)^b * (4/3) := by
  let f (k : ℕ) := (k-b)/2
  have eq (k : ℕ) (hk : k∈J) : k=b+2*f k := by dsimp [f]; have := h k hk; omega
  have inj : Set.InjOn f J := fun a ha c hc e => by rw [eq a ha, eq c hc, e]
  calc
    _ = ∑ j∈J.image f, (1/2:ℝ)^b * (1/4:ℝ)^j := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro k hk
      conv_lhs => rw [eq k hk, pow_add, pow_mul]
      norm_num
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := geom (x:=1/4) (by norm_num) (by norm_num) (J.image f)
      exact h.trans_eq (by norm_num)

private lemma two_mod (k : ℕ) : 2^k % 3 = if k%2=0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma parity_of_split {p k v : ℕ} (eq : 2^k*v=p+1) (pm : p%3=1) :
    k%2 = if v%3=1 then 1 else 0 := by
  have hh := congrArg (· % 3) eq
  rw [Nat.mul_mod, two_mod] at hh
  split_ifs at hh ⊢ <;> omega

private lemma exp_cap_charge {p : ℕ} (lo : 7≤p) :
    abundance p * potential p ≤ Real.exp (2/((p:ℝ)-1)) := by
  refine (potential_bounds lo).2.trans ?_
  have h : (7:ℝ) ≤ p := by exact_mod_cast lo
  have eq : cap p = 2/((p:ℝ)-1)+1 := by
    unfold cap
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith] <;> ring
  rw [eq]
  exact Real.add_one_le_exp _

private noncomputable def charge (k : ℕ) : ℝ := (if k=1 then 7/3 else 28/13)*(1/2:ℝ)^k

private lemma charge_sum (J : Finset ℕ) (b : ℕ) (hb : b≤1)
    (h : ∀ k∈J, 1≤k ∧ k%2=b) : ∑ k∈J, charge k ≤ 23/15 := by
  classical
  have tail (d : ℕ) {K : Finset ℕ} (hh : ∀ k∈K, k≠1 ∧ d≤k ∧ k%2=d%2) :
      ∑ k∈K, charge k ≤ (28/13:ℝ)*((1/2:ℝ)^d*(4/3)) := by
    calc
      _ = (28/13:ℝ)*∑ k∈K, (1/2:ℝ)^k := by
        rw [mul_sum]; exact sum_congr rfl (fun k hk => by simp [charge, (hh k hk).1])
      _ ≤ _ := mul_le_mul_of_nonneg_left (parity_geom K d (fun k hk => (hh k hk).2)) (by norm_num)
  by_cases e : b=0
  · have a := tail 2 (K:=J) (fun k hk => by have := h k hk; omega)
    norm_num at a ⊢
    linarith
  have b1 : b=1 := by omega
  have a := tail 3 (K:=J.erase 1) (fun k hk => by
    have d := mem_erase.mp hk
    have := h k d.2
    omega)
  norm_num at a
  by_cases m : 1∈J
  · rw [← sum_erase_add _ _ m]
    rw [show charge 1 = 7/6 by norm_num [charge]]
    linarith
  · rw [erase_eq_of_notMem m] at a
    linarith

private lemma charge_point {p k v : ℕ} (eq : 2^k*v=p+1) (kp : 1≤k) (hv : 7≤v) :
    2/((p:ℝ)-1) ≤ charge k * (1/(v:ℝ)) := by
  have a : (2:ℝ)^k*(v:ℝ)=(p:ℝ)+1 := by exact_mod_cast eq
  have vr : (7:ℝ) ≤ v := by exact_mod_cast hv
  have t : (0:ℝ)<(2:ℝ)^k := by positivity
  have lower (j : ℕ) (hj : j≤k) : (2:ℝ)^j*7 ≤ (p:ℝ)+1 := by
    rw [← a]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) vr (by norm_num) t.le
  have l14 := lower 1 kp
  norm_num at l14
  unfold charge
  rw [one_div_pow, mul_assoc, one_div_mul_one_div, a]
  split_ifs with e
  · rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  · have l28 := lower 2 (by omega)
    norm_num at l28
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith

-- Sum charges by the odd part of the successor of an endpoint.
private lemma mass (S L : Finset ℕ) (pr : ∀ r∈S, r.Prime) (lo : ∀ r∈S, 7≤r)
    (data : ∀ p∈L, p%2=1 ∧ p%3=1 ∧ 7≤p ∧ p≠7)
    (pure : ∀ p∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S) :
    ∑ p∈L, 2/((p:ℝ)-1) ≤ 7/72 + (23/15)*((∏ r∈S,(r:ℝ)/(r-1))-1) := by
  classical
  let k (p : ℕ) := (p+1).factorization 2
  let g (p : ℕ) := (p+1) / 2^k p
  let A := L.filter (fun p => g p=1)
  let B := L \ A
  let U := B.image g
  have eq (p : ℕ) : 2^k p*g p=p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have kp (p : ℕ) (hp : p∈L) : 1≤k p := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
    have := (data p hp).1; omega
  have pa (p : ℕ) (hp : p∈L) := parity_of_split (eq p) (data p hp).2.1
  have hU (v : ℕ) (hv : v∈U) : v ≠ 0 ∧ v ≠ 1 ∧ ∀ r : ℕ, r.Prime → r∣v → r∈S := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨pL,pA⟩ := mem_sdiff.mp hp
    refine ⟨(Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne', fun e => pA (mem_filter.mpr ⟨pL,e⟩), ?_⟩
    intro r rp rd
    by_cases h : r=2
    · subst r; exact (Nat.not_dvd_ordCompl rp (Nat.succ_ne_zero p) rd).elim
    exact pure p pL r rp h (rd.trans (Nat.ordCompl_dvd (p+1) 2))
  have sb : ∑ v∈U, 1/(v:ℝ) ≤ (∏ r∈S,(r:ℝ)/(r-1))-1 := by
    have h1 : 1∉U := fun m => (hU 1 m).2.1 rfl
    have hh := smooth S pr (insert 1 U) (by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨by decide, fun r rp rd => (rp.not_dvd_one rd).elim⟩
      · exact ⟨(hU u hu).1,(hU u hu).2.2⟩)
    rw [sum_insert h1] at hh
    rw [show 1/(↑(1:ℕ):ℝ)=1 by norm_num] at hh
    linarith
  have af : ∑ p∈A, 2/((p:ℝ)-1) ≤ 7/72 := by
    have ea (p : ℕ) (hp : p∈A) : 2^k p=p+1 := by
      have e := eq p
      rwa [(mem_filter.mp hp).2, mul_one] at e
    have inj : Set.InjOn k A := fun p hp q hq he => by
      exact Nat.add_right_cancel ((ea p hp).symm.trans ((congrArg (fun j : ℕ => (2:ℕ)^j) he).trans (ea q hq)))
    have ak (p : ℕ) (hp : p∈A) : 5≤k p ∧ k p%2=1 := by
      obtain ⟨pL,e⟩ := mem_filter.mp hp
      have h := pa p pL
      rw [e] at h
      norm_num at h
      refine ⟨?_,h⟩
      by_contra! hk
      have u := ea p hp
      have d := data p pL
      interval_cases (k p) <;> norm_num at * <;> omega
    have gA := parity_geom (A.image k) 5 (fun j hj => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hj; exact ak p hp)
    norm_num at gA
    calc
      _ ≤ ∑ p∈A, (7/3:ℝ)*(1/2:ℝ)^k p := by
        apply sum_le_sum
        intro p hp
        have e : (2:ℝ)^k p=(p:ℝ)+1 := by exact_mod_cast ea p hp
        have big := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (ak p hp).1
        rw [e] at big
        norm_num at big
        rw [one_div_pow,e,mul_one_div]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      _ = (7/3:ℝ)*∑ j∈A.image k, (1/2:ℝ)^j := by rw [sum_image inj,mul_sum]
      _ ≤ _ := by linarith
  have bf : ∑ p∈B, 2/((p:ℝ)-1) ≤ (23/15)*∑ v∈U, 1/(v:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g:=g) (t:=U) (fun p hp => mem_image_of_mem g hp), mul_sum]
    apply sum_le_sum
    intro v hv
    let W := B.filter (fun p => g p=v)
    have ew (p : ℕ) (hp : p∈W) : 2^k p*v=p+1 := by rw [←(mem_filter.mp hp).2]; exact eq p
    have inc (p : ℕ) (hp : p∈W) : p∈L := (mem_sdiff.mp (mem_filter.mp hp).1).1
    have inj : Set.InjOn k W := fun p hp q hq he => by
      have z := ew p hp
      rw [he,ew q hq] at z
      omega
    have v7 : 7≤v := lo _ ((hU v hv).2.2 _ (Nat.minFac_prime (hU v hv).2.1) (Nat.minFac_dvd v)) |>.trans (Nat.minFac_le (Nat.pos_of_ne_zero (hU v hv).1))
    let b := if v%3=1 then 1 else 0
    have cv := charge_sum (W.image k) b (by dsimp [b]; split_ifs <;> omega) (fun j hj => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact ⟨kp p (inc p hp), parity_of_split (ew p hp) (data p (inc p hp)).2.1⟩)
    calc
      _ ≤ ∑ p∈W, charge (k p)*(1/(v:ℝ)) := sum_le_sum (fun p hp => charge_point (ew p hp) (kp p (inc p hp)) v7)
      _ = (∑ j∈W.image k, charge j)*(1/(v:ℝ)) := by rw [sum_image inj,sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right cv (by positivity)
  have split : (∑ p∈B, 2/((p:ℝ)-1)) + (∑ p∈A, 2/((p:ℝ)-1)) = ∑ p∈L, 2/((p:ℝ)-1) :=
    sum_sdiff (filter_subset _ _)
  rw [←split]
  linarith

private lemma repeated_mass (n : ℕ) (S : Finset ℕ) (pr : ∀ p∈S, p.Prime)
    (re : ∀ p∈S, 2≤n.factorization p) {b : ℝ} (bpos : 0<b) (lo : ∀ p∈S, b≤(p:ℝ)) :
    ∑ p∈S, 1/((p:ℝ)^n.factorization p) ≤ (1/b)*((∏ p∈S,(p:ℝ)/(p-1))-1) := by
  have non : 1∉S := fun h => Nat.not_prime_one (pr _ h)
  have hs := smooth S pr (insert 1 S) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨by decide, fun r rp rd => (rp.not_dvd_one rd).elim⟩
    · exact ⟨(pr _ hu).ne_zero,fun r rp rd => (Nat.prime_dvd_prime_iff_eq rp (pr _ hu)).mp rd ▸ hu⟩)
  rw [sum_insert non,show 1/(↑(1:ℕ):ℝ)=1 by norm_num] at hs
  calc
    _ ≤ ∑ p∈S, (1/b)*(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      rw [one_div_mul_one_div]
      have p2 : (2:ℝ)≤p := by exact_mod_cast (pr p hp).two_le
      apply one_div_le_one_div_of_le (by positivity)
      calc b*(p:ℝ) ≤ (p:ℝ)^2 := by rw [pow_two]; gcongr; exact lo p hp
           _ ≤ _ := pow_le_pow_right₀ (by linarith) (re p hp)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma exp_A : (5824/4641:ℝ)*Real.exp (23/50) < 2 := by
  have u := (abs_le.mp (Real.exp_bound (x:=23/50) (by norm_num) (n:=6) (by norm_num))).2
  norm_num [sum_range_succ, Nat.factorial] at u
  linarith

private lemma exp_B : Real.exp (11/16) < 2 := by
  have u := (abs_le.mp (Real.exp_bound (x:=11/16) (by norm_num) (n:=6) (by norm_num))).2
  norm_num [sum_range_succ, Nat.factorial] at u
  linarith

private lemma small_prime_bound {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (h5 : p≠5) : 7≤p := by
  by_contra! h
  interval_cases p <;> norm_num at *

private lemma large_prime_bound {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (hne : p≠7) : 11≤p := by
  by_contra! h
  interval_cases p <;> norm_num at *

private lemma few {S : Finset ℕ} (pr : ∀ p∈S, p.Prime) (lo : ∀ p∈S, 7≤p)
    {q : ℕ} (hq : q∈S) (qlo : 17≤q)
    (low : (11/9:ℝ)<∏ p∈S,(p:ℝ)/(p-1))
    (high : 7∈S → (27/20:ℝ)<∏ p∈S,(p:ℝ)/(p-1)) : 3≤S.card := by
  classical
  by_contra! h
  have small : (S.erase q).card ≤ 1 := by rw [card_erase_of_mem hq]; omega
  let E (p : ℕ) : ℝ := (p:ℝ)/(p-1)
  have mono {a p : ℕ} (ha : 2≤a) (hap : a≤p) : E p ≤ E a := by
    have ar : (2:ℝ)≤a := by exact_mod_cast ha
    have rr : (a:ℝ)≤p := by exact_mod_cast hap
    unfold E
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have est {a : ℕ} (ha : 2≤a) (hmin : ∀ p∈S.erase q, a≤p) :
      (∏ p∈S, E p) ≤ (17/16)*E a := by
    have card' : ((S.erase q).card:ℝ) ≤ 1 := by exact_mod_cast small
    have ar : (2:ℝ)≤a := by exact_mod_cast ha
    have one : 1≤E a := by
      dsimp [E]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have ub : (∏ p∈S.erase q,E p) ≤ E a := by
      calc
        _ ≤ ∏ _p∈S.erase q, E a := prod_le_prod (fun p hp => by
          have pp : (7:ℝ)≤p := by exact_mod_cast lo p (mem_of_mem_erase hp)
          unfold E; exact div_nonneg (by positivity) (by linarith)) (fun p hp => mono ha (hmin p hp))
        _ = E a ^ (S.erase q).card := prod_const _
        _ ≤ _ := (pow_le_pow_right₀ one small).trans_eq (pow_one _)
    have qcap : E q ≤ 17/16 := (mono (a:=17) (by decide) qlo).trans_eq (by norm_num [E])
    rw [←mul_prod_erase _ _ hq]
    refine mul_le_mul qcap ub (prod_nonneg fun p hp => ?_) (by norm_num)
    have pp : (7:ℝ)≤p := by exact_mod_cast lo p (mem_of_mem_erase hp)
    unfold E; exact div_nonneg (by positivity) (by linarith)
  by_cases m : 7∈S
  · have a := est (a:=7) (by decide) (fun p hp => lo p (mem_of_mem_erase hp))
    have b : (27/20:ℝ)<∏ p∈S,E p := high m
    rw [show E 7 = 7/6 by norm_num [E]] at a
    linarith
  · have a := est (a:=11) (by decide) (fun p hp => by
      have pp := mem_of_mem_erase hp
      exact large_prime_bound (pr _ pp) (lo _ pp) (fun e => m (e ▸ pp)))
    rw [show E 11 = 11/10 by norm_num [E]] at a
    change (11/9:ℝ)<∏ p∈S,E p at low
    linarith

private lemma real_balance {n : ℕ} (hn : n ≠ 0)
    (h : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n) :
    ∏ p∈n.primeFactors,(1+1/(p:ℝ)^n.factorization p)=2 := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h1 : ∏ p∈n.primeFactors,(1+(p:ℝ)^n.factorization p)=2*(n:ℝ) := by exact_mod_cast h
  have h2 : ∏ p∈n.primeFactors,(p:ℝ)^n.factorization p=(n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    _ = ∏ p∈n.primeFactors,(1+(p:ℝ)^n.factorization p)/(p:ℝ)^n.factorization p := by
      apply prod_congr rfl
      intro p hp
      have pp : (p:ℝ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [pp]
      ring
    _ = _ := by rw [prod_div_distrib,h1,h2]; field_simp

private lemma exp_prod (U : Finset ℕ) (w : ℕ→ℝ) (hw : ∀p∈U, 0≤w p) :
    ∏p∈U,(1+w p) ≤ Real.exp (∑p∈U,w p) := by
  rw [Real.exp_sum]
  exact prod_le_prod (fun p hp => by linarith [hw p hp])
    (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (w p))

private lemma endpoint_bound (L S : Finset ℕ) (lo : ∀p∈L, 7≤p) (dis : Disjoint L S) :
    ∏ p∈L, abundance p * potential p ≤ (if 7∈S then 1 else 5824/4641) *
       Real.exp (∑p∈L.erase 7, 2/((p:ℝ)-1)) := by
  have q : (∏p∈L.erase 7, abundance p * potential p) ≤ _ :=
    (prod_le_prod (fun p hp => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (potential_bounds (lo p (mem_of_mem_erase hp))).1))
      (fun p hp => exp_cap_charge (lo p (mem_of_mem_erase hp)))).trans_eq
        (Real.exp_sum _ _).symm
  by_cases hL : 7∈L
  · have hS : 7∉S := fun h => disjoint_left.mp dis hL h
    rw [←mul_prod_erase _ _ hL,if_neg hS,show abundance 7 * potential 7 = 5824/4641 by norm_num [abundance,potential]]
    exact mul_le_mul_of_nonneg_left q (by norm_num)
  · rw [erase_eq_of_notMem hL] at q ⊢
    refine q.trans ?_
    have u : (1:ℝ) ≤ if 7∈S then 1 else 5824/4641 := by split_ifs <;> norm_num
    exact le_mul_of_one_le_left (Real.exp_pos _).le u

theorem real_conclusion {n : ℕ} (hn : 0<n)
    (bal : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (ha : 50≤padicValNat 2 n)
    (hm : ∀ p∈n.primeFactors,p≠2 → p^n.factorization p % 3=1)
    (h5 : ¬5∣n) {q : ℕ} (qp : q.Prime) (qlo : 17≤q) (qd : q^2∣n) :
    let S := (n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p)
    let E := ∏p∈S,(p:ℝ)/(p-1)
    11/9<E ∧ (7∈S → 27/20<E) ∧ 3≤S.card := by
  classical
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => 2≤n.factorization p)
  let P := O \ S
  let E := ∏p∈S,(p:ℝ)/(p-1)
  change 11/9<E ∧ (7∈S → 27/20<E) ∧ 3≤S.card
  have sO : S⊆O := filter_subset _ _
  have hO (p : ℕ) (hp : p∈O) : p.Prime ∧ p≠2 ∧ p∈n.primeFactors :=
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp), ne_of_mem_erase hp, mem_of_mem_erase hp⟩
  have olo (p : ℕ) (hp : p∈O) : 7≤p := by
    obtain ⟨pp,p2,pn⟩ := hO p hp
    have m := hm p pn p2
    have p3 : p≠3 := by
      intro e; subst p
      have h : 0<n.factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors pn)
      rw [Nat.pow_mod] at m
      simp [zero_pow h.ne'] at m
    exact small_prime_bound pp p2 p3 (fun e => h5 (e ▸ Nat.dvd_of_mem_primeFactors pn))
  have sPr (p : ℕ) (hp : p∈S) := (hO p (sO hp)).1
  have plo (p : ℕ) (hp : p∈P) := olo p (mem_sdiff.mp hp).1
  have pdat (p : ℕ) (hp : p∈P) : p.Prime ∧ p∈n.primeFactors ∧ p%2=1 ∧ n.factorization p=1 ∧ p%3=1 := by
    obtain ⟨po,ns⟩ := mem_sdiff.mp hp
    obtain ⟨pp,p2,pn⟩ := hO p po
    have val := (pp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors pn)
    have less : ¬ 2≤n.factorization p := fun h => ns (mem_filter.mpr ⟨po,h⟩)
    have one : n.factorization p=1 := by omega
    refine ⟨pp,pn,(pp.eq_two_or_odd).resolve_left p2,one,?_⟩
    simpa [one] using hm p pn p2
  let hasChild (p : ℕ) := ∃ r∈P, r∣p+1
  let I := P.filter hasChild
  let f (p : ℕ) := if h : hasChild p then h.choose else 0
  let L := P \ I
  have iP : I⊆P := filter_subset _ _
  have fs (p : ℕ) (hp : p∈I) : f p∈P ∧ f p∣p+1 := by
    have h := (mem_filter.mp hp).2
    simpa only [f,dif_pos h] using h.choose_spec
  have inj : Set.InjOn f I := by
    intro p hp r hr e
    have pd := pdat p (iP hp)
    have rd := pdat r (iP hr)
    have fd := pdat (f p) (fs p hp).1
    apply supplier_unique hn.ne' bal fd.1 (by have := plo _ (fs p hp).1; omega) fd.2.2.2.1 pd.2.1 rd.2.1
    · simpa [pd.2.2.2.1,add_comm] using (fs p hp).2
    · rw [e]; simpa [rd.2.2.2.1,add_comm] using (fs r hr).2
  have chain := forest P I f iP plo (fun p hp => (fs p hp).1) inj (fun p hp => by
    have pd := pdat p (iP hp)
    have fd := pdat (f p) (fs p hp).1
    exact edge pd.1 (plo p (iP hp)) (plo _ (fs p hp).1) fd.1 pd.2.2.1 pd.2.2.2.2 fd.2.2.2.2 (fs p hp).2)
  have pure (p : ℕ) (hp : p∈L) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈S := by
    have pd := pdat p (mem_sdiff.mp hp).1
    have divprod : r∣2*n := by
      rw [←bal]
      apply dvd_trans _ (dvd_prod_of_mem (fun i => 1+i^n.factorization i) pd.2.1)
      simpa [pd.2.2.2.1,add_comm] using d
    have rn := (rp.dvd_mul.mp divprod).resolve_left (fun dd => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dd))
    have ro : r∈O := mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨rp,rn,hn.ne'⟩⟩
    by_contra ns
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,r,mem_sdiff.mpr ⟨ro,ns⟩,d⟩)
  have ms := mass S (L.erase 7) sPr (fun p hp => olo p (sO hp)) (fun p hp => by
      have pP := (mem_sdiff.mp (mem_of_mem_erase hp)).1
      have pd := pdat p pP
      exact ⟨pd.2.2.1,pd.2.2.2.2,plo p pP,ne_of_mem_erase hp⟩)
      (fun p hp => pure p (mem_of_mem_erase hp))
  let M := ∑p∈L.erase 7, 2/((p:ℝ)-1)
  let R := ∑p∈S, 1/((p:ℝ)^n.factorization p)
  let C : ℝ := if 7∈S then 1 else 5824/4641
  have dis : Disjoint L S := disjoint_left.mpr (fun _ hp hs => (mem_sdiff.mp (mem_sdiff.mp hp).1).2 hs)
  have chain' : ∏ p∈P, abundance p ≤ C * Real.exp M := chain.trans
    (endpoint_bound L S (fun p hp => plo p (mem_sdiff.mp hp).1) dis)
  have a50 : 50≤n.factorization 2 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have pr2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega),hn.ne'⟩
  let B := 1/((2:ℝ)^n.factorization 2)
  have bsmall : B≤1/1024 := by
    have h := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show 10≤n.factorization 2 by omega)
    have l := one_div_le_one_div_of_le (by positivity : (0:ℝ)<(2:ℝ)^10) h
    dsimp [B]
    norm_num at l ⊢
    exact l
  have hr := real_balance hn.ne' bal
  rw [←mul_prod_erase _ _ pr2] at hr
  change (1+B)*(∏p∈O,(1+1/(p:ℝ)^n.factorization p))=2 at hr
  rw [←prod_sdiff sO] at hr
  have prodP : (∏p∈P,(1+1/(p:ℝ)^n.factorization p))=∏p∈P,abundance p := by
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℝ)≠0 := by exact_mod_cast (pdat p hp).1.ne_zero
    rw [(pdat p hp).2.2.2.1,pow_one]
    unfold abundance
    field_simp [pp]
  change (1+B)*((∏p∈P,(1+1/(p:ℝ)^n.factorization p))*(∏p∈S,(1+1/(p:ℝ)^n.factorization p)))=2 at hr
  rw [prodP] at hr
  have total : 2≤C*Real.exp (B+M+R) := by
    rw [←hr, Real.exp_add,Real.exp_add]
    have rbound : ∏p∈S,(1+1/(p:ℝ)^n.factorization p) ≤ Real.exp R := exp_prod _ _ (fun _ _ => by positivity)
    calc
      _ ≤ Real.exp B * ((C * Real.exp M) * Real.exp R) := by
        apply mul_le_mul (by simpa only [add_comm] using Real.add_one_le_exp B)
        · exact mul_le_mul chain' rbound (prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (by dsimp [C]; split_ifs <;> norm_num) (Real.exp_pos _).le)
        · exact mul_nonneg (prod_nonneg fun _ _ => by unfold abundance; positivity) (prod_nonneg fun _ _ => by positivity)
        · positivity
      _ = _ := by ring
  have mse : M≤7/72+(23/15)*(E-1) := ms
  have sbound {b : ℝ} (bp : 0<b) (large : ∀p∈S,b≤(p:ℝ)) : R≤(1/b)*(E-1) :=
    repeated_mass n S sPr (fun p hp => (mem_filter.mp hp).2) bp large
  have high (s7 : 7∈S) : 27/20<E := by
    by_contra! fail
    have h := sbound (b:=7) (by norm_num) (fun p hp => by exact_mod_cast olo p (sO hp))
    have t : B+M+R ≤ 11/16 := by linarith
    have u := (Real.exp_le_exp.mpr t).trans_lt exp_B
    simp [C,s7] at total
    linarith
  have low : 11/9<E := by
    by_cases s7 : 7∈S
    · linarith [high s7]
    by_contra! fail
    have h := sbound (b:=11) (by norm_num) (fun p hp => by
      exact_mod_cast large_prime_bound (sPr p hp) (olo p (sO hp)) (fun e => s7 (e ▸ hp)))
    have t : B+M+R ≤ 23/50 := by linarith
    have u := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr t) (by norm_num : (0:ℝ) ≤ 5824/4641)).trans_lt exp_A
    simp only [C,if_neg s7] at total
    exact (total.trans_lt u).false
  have qs : q∈S := by
    have val := (qp.pow_dvd_iff_le_factorization hn.ne').mp qd
    have qn := (qp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨qp,qn,hn.ne'⟩⟩,val⟩
  exact ⟨low,high,few sPr (fun p hp => olo p (sO hp)) qs qlo low high⟩

end FreiFiveFree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1.H2 := by
  intro n hn _ ha hm h5 hq
  obtain ⟨q,qp,qlo,_,_,qd,_⟩ := hq
  dsimp only
  obtain ⟨lo,hi,card⟩ := FreiFiveFree.real_conclusion hn.1 hn.2 ha hm h5 qp qlo qd
  refine ⟨?_,?_,card⟩
  · apply Rat.cast_lt (K:=ℝ).mp
    push_cast
    exact lo
  · intro s
    apply Rat.cast_lt (K:=ℝ).mp
    push_cast
    exact hi s
