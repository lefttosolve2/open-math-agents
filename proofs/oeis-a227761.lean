import OMAStatements.S_oeis_a227761

open OMA.S_oeis_a227761

private lemma sum_le_capacity (xs : List ℕ) (K : ℕ) (h : ∀ x ∈ xs, x ≤ K) :
    xs.sum ≤ K * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private lemma repeated_sorted (k m v : ℕ) :
    (List.replicate k 0 ++ List.replicate m v).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b _ => by
      rw [List.eq_of_mem_replicate ha]
      exact Nat.zero_le b⟩

private lemma bounded_partition {n L K : ℕ} (hL : 0 < L) (hlo : L ≤ n) (hhi : n ≤ K*L) :
    ∃ M ds, PartitionCode n M ds ∧ M ≤ K ∧ ds.length+1 = L := by
  let q := (n-1)/L
  let r := (n-1)%L
  let M := q+1
  let D := L-(r+1)
  let ds := List.replicate (L-1-D) 0 ++ List.replicate D 1
  have hr : r < L := Nat.mod_lt _ hL
  have hD : D < L := by dsimp [D]; omega
  have hq : q < K := (Nat.div_lt_iff_lt_mul hL).2 (by omega)
  have hdiv : L*q+r = n-1 := Nat.div_add_mod _ _
  have hprod : M*L = L*q+L := by dsimp [M]; ring
  have hsum : n+D = M*L := by dsimp [D]; omega
  have hlen : ds.length+1 = L := by simp [ds]; omega
  have hMp : 0 < M := Nat.zero_lt_succ q
  refine ⟨M, ds, ⟨hMp, repeated_sorted _ _ _, ?_, ?_⟩,
    Nat.succ_le_iff.mpr hq, hlen⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rw [List.eq_of_mem_replicate hd]
      exact hMp
    · rw [List.eq_of_mem_replicate hd]
      have hDp : 0 < D := by
        by_contra! h
        have hzero : D = 0 := by omega
        simp [hzero] at hd
      by_contra! h
      have hM : M = 1 := by omega
      rw [hM, one_mul] at hsum
      omega
  · rw [hlen, ← hsum]
    simp [ds]

private lemma deficit_limits {n M : ℕ} {ds : List ℕ} (h : PartitionCode n M ds)
    (hbest : ∀ N es, PartitionCode n N es → ¬ codeBefore N es M ds) :
    ds.sum < M ∧ ds.sum < ds.length+1 := by
  obtain ⟨hM, _, hlt, hsum⟩ := h
  let L := ds.length+1
  have hcap := sum_le_capacity ds (M-1) (fun d hd => by have := hlt d hd; omega)
  have hM' : M-1+1 = M := by omega
  have hdistrib : M*(ds.length+1) = (M-1)*ds.length + ds.length + M := by
    rw [Nat.mul_succ]
    have hx : M * ds.length = (M-1)*ds.length + ds.length := by
      conv_lhs => rw [← hM']
      rw [Nat.add_mul, Nat.one_mul]
    rw [hx]
  have hlo : L ≤ n := by
    rw [hdistrib] at hsum
    dsimp [L]
    omega
  change ds.sum < M ∧ ds.sum < L
  constructor
  · by_contra! hbig
    have hL : 1 < L := by
      by_contra! hsmall
      have hlen : ds.length = 0 := by dsimp [L] at hsmall; omega
      have hnil := List.length_eq_zero_iff.mp hlen
      simp [hnil] at hbig
      omega
    have hhi : n ≤ M * (L-1) := by
      have hL' : L-1+1 = L := by omega
      have heq : M*L = M*(L-1)+M := by conv_lhs => rw [← hL', Nat.mul_succ]
      change n + ds.sum = M*L at hsum
      omega
    obtain ⟨N, es, hcode, hNM, hlen⟩ :=
      bounded_partition (L := L-1) (K := M) (by omega) (by omega) hhi
    exact hbest N es hcode (Or.inl (by dsimp [L] at *; omega))
  · by_contra! hbig
    have heq : M*L = (M-1)*L+L := by
      conv_lhs => rw [← hM']
      rw [Nat.add_mul, Nat.one_mul]
    have hhi : n ≤ (M-1)*L := by
      change n + ds.sum = M*L at hsum
      omega
    obtain ⟨N, es, hcode, hNM, hlen⟩ :=
      bounded_partition (L := L) (K := M-1) (by dsimp [L]; omega) hlo hhi
    exact hbest N es hcode (Or.inl (by dsimp [L] at *; omega))

private lemma lex_after_zeros (M k j x y : ℕ) (xs ys : List ℕ)
    (h : (-1 : ℤ)^(j+k) * ((x+1 : ℕ) : ℤ) <
      (-1 : ℤ)^(j+k) * ((y+1 : ℕ) : ℤ)) :
    List.Lex (· < ·) (signedRuns M j 0 (List.replicate k 0 ++ x::xs))
      (signedRuns M j 0 (List.replicate k 0 ++ y::ys)) := by
  induction k generalizing j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, signedRuns, Nat.sub_zero]
    exact List.Lex.rel (by simpa only [Nat.add_zero] using h)
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, signedRuns]
    apply List.Lex.cons
    apply ih
    rwa [show j+1+k = j+(k+1) by omega]

private lemma has_improvement {n M k d v : ℕ} {ds tail : List ℕ}
    (h : PartitionCode n M ds)
    (hbest : ∀ N es, PartitionCode n N es → ¬ codeBefore N es M ds)
    (hds : ds = List.replicate k 0 ++ d :: tail) (ht : tail ≠ [])
    (hD : ds.sum < M) (hcap : v * (tail.length+1) ≤ ds.sum)
    (hbetter : (-1 : ℤ)^k * ((v+1 : ℕ) : ℤ) < (-1 : ℤ)^k * ((d+1 : ℕ) : ℤ)) : False := by
  let w := ds.sum - v*tail.length
  let es := (List.replicate k 0 ++ List.replicate tail.length v) ++ [w]
  rw [Nat.mul_succ] at hcap
  have hvw : v ≤ w := by
    dsimp [w]
    omega
  have hw : w < M := by dsimp [w]; omega
  have hlen : es.length = ds.length := by simp [es, hds]
  have hsum : es.sum = ds.sum := by
    simp only [es, List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    dsimp [w]
    rw [Nat.mul_comm tail.length v]
    omega
  have hbounded : ∀ a ∈ List.replicate k 0 ++ List.replicate tail.length v, a ≤ w := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]
      exact Nat.zero_le _
    · simpa only [List.eq_of_mem_replicate ha] using hvw
  have hcode : PartitionCode n M es := by
    refine ⟨h.1, ?_, ?_, ?_⟩
    · exact List.pairwise_append.mpr ⟨repeated_sorted _ _ _, by simp, fun a ha b hb => by
        have he := List.mem_singleton.mp hb
        subst b
        exact hbounded a ha⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (hbounded a ha).trans_lt hw
      · simpa only [List.mem_singleton.mp ha] using hw
    · rw [hlen, hsum]
      exact h.2.2.2
  refine hbest M es hcode (Or.inr ⟨by rw [hlen], ?_⟩)
  obtain ⟨t, ts, rfl⟩ : ∃ t ts, tail = t::ts := by
    cases tail with
    | nil => exact (ht rfl).elim
    | cons t ts => exact ⟨t,ts,rfl⟩
  rw [hds]
  change List.Lex (· < ·)
    (signedRuns M 0 0 ((List.replicate k 0 ++ List.replicate (t::ts).length v) ++ [w])) _
  rw [List.append_assoc, List.length_cons, List.replicate_succ, List.cons_append]
  exact lex_after_zeros M k 0 v d _ _ (by simpa only [Nat.zero_add] using hbetter)

private lemma leading_zeros (ds : List ℕ) :
    (∀ d ∈ ds, d = 0) ∨ ∃ k d tail, 0 < d ∧ ds = List.replicate k 0 ++ d :: tail := by
  induction ds with
  | nil => exact Or.inl (by simp)
  | cons d tail ih =>
    by_cases hd : d = 0
    · subst d
      rcases ih with ih | ⟨k,b,ts,hb,ht⟩
      · exact Or.inl fun d hd => (List.mem_cons.mp hd).elim id (ih d)
      · exact Or.inr ⟨k+1,b,ts,hb,by rw [List.replicate_succ, List.cons_append, ← ht]⟩
    · exact Or.inr ⟨0,d,tail,by omega,by simp⟩

private lemma length_le_sum_positive (xs : List ℕ) (h : ∀ d ∈ xs, 0 < d) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    have hx := h d (by simp)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons,List.sum_cons]
    omega

private lemma individual_le_two (xs : List ℕ) (hpos : ∀ d ∈ xs, 0 < d)
    (hbound : xs.sum < xs.length+2) : ∀ d ∈ xs, d ≤ 2 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    have hd := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht := length_le_sum_positive ds hds
    simp only [List.length_cons,List.sum_cons] at hbound
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih hds (by omega) x hx

private lemma chain_of_bounded (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 2) :
    xs.IsChain (fun a b : ℕ => b ≤ a+2) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.isChain_cons]
    refine ⟨fun b hb => ?_, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    have hb' := h b (List.mem_cons_of_mem _ (List.mem_of_mem_head? hb))
    omega

private lemma even_run_gain {k d : ℕ} (hk : Even k) (hd : 0 < d) :
    (-1 : ℤ)^k * ((0+1 : ℕ) : ℤ) < (-1 : ℤ)^k * ((d+1 : ℕ) : ℤ) := by
  rw [hk.neg_one_pow, one_mul, one_mul]
  exact_mod_cast Nat.add_lt_add_right hd 1

private lemma odd_run_gain {k : ℕ} (hk : Odd k) :
    (-1 : ℤ)^k * ((1+1 : ℕ) : ℤ) < (-1 : ℤ)^k * ((0+1 : ℕ) : ℤ) := by
  rw [hk.neg_one_pow]
  norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a227761.main := by
  intro n M ds h hbest
  obtain ⟨hM,hL⟩ := deficit_limits h hbest
  apply chain_of_bounded
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · decide
  rcases leading_zeros ds with hzero | ⟨k,d,tail,hd,hds⟩
  · simp [hzero v hv]
  have hlen : ds.length = k + (d::tail).length := by simp [hds]
  have hsum : ds.sum = (d::tail).sum := by simp [hds]
  have hpos : ∀ x ∈ d::tail, 0 < x := by
    have hsorted := h.2.1
    rw [hds] at hsorted
    have ht := List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · exact hd.trans_le (ht.1 x hx)
  have hv' : v = 0 ∨ v ∈ d::tail := by
    rw [hds] at hv
    exact (List.mem_append.mp hv).imp List.eq_of_mem_replicate id
  rcases hv' with rfl | hv'
  · decide
  suffices hb : ds.sum < (d::tail).length+2 by
    exact individual_le_two (d::tail) hpos (hsum ▸ hb) v hv'
  by_cases hk : Even k
  · have ht : tail = [] := by
      by_contra ht
      exact has_improvement h hbest hds ht hM (by simp) (even_run_gain hk hd)
    subst tail
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero] at hlen hsum ⊢
    by_contra! hb
    have hkpos : 0 < k := by omega
    let j := k-1
    have hj : Odd j := by
      apply Nat.odd_iff.mpr
      have := Nat.even_iff.mp hk
      dsimp [j]
      omega
    have heq : ds = List.replicate j 0 ++ 0 :: [d] := by
      rw [hds, show k = j+1 by dsimp [j]; omega, List.replicate_add]
      simp
    exact has_improvement h hbest heq (by simp) hM (by simp; omega) (odd_run_gain hj)
  · by_contra! hb
    have hkO := Nat.not_even_iff_odd.mp hk
    have hk2 : 2 ≤ k := by
      have := Nat.odd_iff.mp hkO
      omega
    let j := k-2
    have hj : Odd j := by
      apply Nat.odd_iff.mpr
      have := Nat.odd_iff.mp hkO
      dsimp [j]
      omega
    have heq : ds = List.replicate j 0 ++ 0 :: 0 :: d :: tail := by
      rw [hds, show k = j+2 by dsimp [j]; omega, List.replicate_add]
      simp
    have htail : (0::d::tail).length+1 = (d::tail).length+2 := by simp
    exact has_improvement h hbest heq (by simp) hM
      (by rw [one_mul, htail]; exact hb) (odd_run_gain hj)
