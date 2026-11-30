import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2

/-! Exceptional prime divisors of integer cyclotomic values. -/

open Polynomial Finset

private lemma exceptional_index {p m r : ℕ} (hm : 2 < m) (hr : r.Prime)
    (hd : r ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs)
    (he : orderOf (p : ZMod r) ≠ m) :
    ∃ k d : ℕ, m = r ^ (k+1) * d ∧ d = orderOf (p : ZMod r) ∧ d ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have root : IsRoot (cyclotomic m (ZMod r)) (p : ZMod r) := by
    rw [IsRoot.def, ← map_cyclotomic_int m (ZMod r), eval_map]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_natAbs.1 (by exact_mod_cast hd))
    simpa [eval₂_at_apply] using h
  obtain ⟨k,d,hnd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) r hr.ne_one
  have : NeZero (d : ZMod r) := NeZero.of_not_dvd _ hnd
  have prim := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := r)).mp (eq ▸ root)
  have ord : d = orderOf (p : ZMod r) := prim.eq_orderOf
  cases k with
  | zero => simp_all
  | succ k =>
    refine ⟨k,d,eq,ord,?_⟩
    rw [ord]
    apply ZMod.orderOf_dvd_card_sub_one
    exact mt (CharP.cast_eq_zero_iff _ _ _).1
      (hr.coprime_iff_not_dvd.1 (coprime_of_root_cyclotomic (by omega) root).symm)

private lemma geom_bound {p m r k d : ℕ} (hp : p.Prime) (hr : r.Prime) (hm : 2 < m)
    (eq : m = r^(k+1)*d) (ord : d = orderOf (p : ZMod r)) (hdiv : d ∣ r-1) :
    ¬ r^2 ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs := by
  have : Fact r.Prime := ⟨hr⟩
  let t := r^k*d
  have mt : m = t*r := by rw [eq, pow_succ]; dsimp [t]; ring
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, zero_mul] at mt
    omega
  let x : ℤ := (p : ℤ)^t
  have hx : 1 < x := one_lt_pow₀ (by exact_mod_cast hp.one_lt) ht.ne'
  have dvd : (cyclotomic m ℤ).eval (p : ℤ) ∣ ∑ i ∈ range r, x^i := by
    have h := eval_dvd (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (d := t) (n := m) (Nat.mem_properDivisors.mpr ⟨mt ▸ dvd_mul_right t r,
        mt ▸ (by nlinarith [hr.one_lt] : t < t*r)⟩)) (x := (p : ℤ))
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at h
    have power : (p : ℤ)^m - 1 = (∑ i ∈ range r, x^i) * (x-1) := by
      rw [geom_sum_mul]
      change (p : ℤ)^m - 1 = ((p : ℤ)^t)^r - 1
      rw [← pow_mul, mt]
    rw [power, mul_comm ((p : ℤ)^t-1)] at h
    exact (mul_dvd_mul_iff_right (show x - 1 ≠ 0 by omega)).mp h
  have modx : (r : ℤ) ∣ x-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [x,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,sub_eq_zero]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← ord]
    exact dvd_mul_left _ _
  intro hsq
  have h : (r : ℤ)^2 ∣ ∑ i ∈ range r, x^i := dvd_trans
    (Int.dvd_natAbs.mp (by exact_mod_cast hsq)) dvd
  rcases hr.eq_two_or_odd with rfl | hodd
  · have hd : d = 1 := Nat.dvd_one.mp (by simpa using hdiv)
    subst d
    cases k with
    | zero => norm_num at eq; omega
    | succ j =>
      have xx : x = ((p : ℤ)^(2^j))^2 := by simp [x,t,hd,pow_succ (2:ℕ) j,pow_mul]
      rw [xx] at h
      simp [Finset.sum_range_succ] at h
      obtain ⟨v,hv⟩ := h
      have impossible (z : ZMod 4) : 1 + z^2 ≠ 0 := by
        fin_cases z <;> decide
      apply impossible (((p : ℤ)^(2^j) : ℤ) : ZMod 4)
      have hz := congrArg (Int.castRingHom (ZMod 4)) hv
      push_cast at hz ⊢
      simpa [show (4 : ZMod 4) = 0 by decide] using hz
  · have hnot : ¬ (r : ℤ) ∣ x := fun hh => hr.not_dvd_one (by
      have hh' := dvd_sub hh modx
      ring_nf at hh'
      exact_mod_cast hh')
    have mult := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hr) (Nat.odd_iff.mpr hodd) modx hnot
    simp only [one_pow,mul_one] at mult
    exact (emultiplicity_eq_coe.mp (show emultiplicity (r : ℤ) _ = ((1 : ℕ) : ℕ∞) from mult)).2 h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro p m hp hm he
  let n := (eval (p : ℤ) (cyclotomic m ℤ)).natAbs
  have hn : 1 < n := by
    have := sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < m) hp.ne_one
    have := hp.two_le
    dsimp [n]; omega
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,Nat.minFac_dvd _,by omega⟩
  have largest (s : ℕ) (hs : s ∈ n.primeFactors) :
      m.primeFactors.sup id = s ∧ ¬ s^2 ∣ n := by
    have hs' := Nat.prime_of_mem_primeFactors hs
    obtain ⟨k,d,eq,ord,hdiv⟩ := exceptional_index hm hs' (Nat.dvd_of_mem_primeFactors hs) (he s hs)
    refine ⟨le_antisymm (Finset.sup_le fun q hq => ?_) (Finset.le_sup (f := id) ?_),
      geom_bound hp hs' hm eq ord hdiv⟩
    · have hq' := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rw [eq] at hqd
      rcases hq'.dvd_mul.mp hqd with h | h
      · exact Nat.le_of_dvd hs'.pos (hq'.dvd_of_dvd_pow h)
      · exact (Nat.le_of_dvd (by have := hs'.two_le; omega) (h.trans hdiv)).trans (Nat.sub_le _ _)
    · apply Nat.mem_primeFactors.mpr
      exact ⟨hs',eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _,by omega⟩
  obtain ⟨er,ns⟩ := largest r mem
  have ep := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0) (p := r)
    (fun hq hd => (largest _ (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)).1.symm.trans er)
  have hl : n.primeFactorsList.length ≤ 1 := by
    by_contra! hh
    exact ns (ep ▸ pow_dvd_pow r (by omega))
  change n ≤ _
  rw [er,ep]
  simpa using pow_le_pow_right' hr.one_le hl
