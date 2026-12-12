import OMAReductions.R_mo_139058_R2

-- Reduction mo-139058.R2.H1.R1 of step mo-139058.R2.H1
-- Credit: @vovakirdan

/-!
# Separate the odd part of the gap from its binary jumps

Divisibility makes the odd part nondecreasing. A bounded subsequence
therefore gives a constant odd part on an entire tail, which we can
restart as a fresh orbit. In that tail a gap ratio below four is at
most two. Conversely, if the original growth condition holds, a
plateau forces eventual constancy and strict growth forces eventual
doubling. Both new conditions are thus necessary as well as sufficient.
-/

namespace OMA.R_mo_139058_R2_H1_R1
open OMA.S_mo_139058
open OMA.R_mo_139058_R2
open scoped Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-139058.R2.lean#L67-L79 (via LTS Wiki)
private theorem primes_above {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (N : ℕ) :
    ∃ s > N, s.Prime ∧ (s : ℤ) ∈ A p q := by
  let d := q - p
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  let : NeZero d := ⟨hd⟩
  have hcop : p.Coprime d := (Nat.coprime_sub_self_right hlt.le).mpr
    ((Nat.coprime_primes hp hq).mpr hlt.ne)
  let u := ZMod.unitOfCoprime p hcop
  obtain ⟨s, hs, hprime, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit N
  refine ⟨s, hs, hprime, (mem_progression hlt.le).mpr ?_⟩
  apply (ZMod.natCast_eq_natCast_iff (s * p) 1 d).mp
  rw [Nat.cast_mul, Nat.cast_one, hres, ← ZMod.coe_unitOfCoprime p hcop]
  exact Units.inv_mul u

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-139058.R2.lean#L81-L99 (via LTS Wiki)
private theorem step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let y := f (p, q)
    y.1.Prime ∧ y.2.Prime ∧ y.1 < y.2 ∧
    y.1 * p ≡ 1 [MOD q - p] ∧ y.2 * p ≡ 1 [MOD q - p] ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 ≤ z) ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 < z → y.2 ≤ z) := by
  obtain ⟨u, _, hup, hua⟩ := primes_above hp hq hlt 0
  have ha : (first p q).Prime ∧ (first p q : ℤ) ∈ A p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q}.Nonempty from ⟨u, hup, hua⟩)
  obtain ⟨v, hv, hvp, hva⟩ := primes_above hp hq hlt (first p q)
  have hb : (second p q).Prime ∧ (second p q : ℤ) ∈ A p q ∧ first p q < second p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q ∧ first p q < x}.Nonempty from
      ⟨v, hvp, hva, hv⟩)
  exact ⟨ha.1, hb.1, hb.2.2, (mem_progression hlt.le).mp ha.2,
    (mem_progression hlt.le).mp hb.2.1,
    fun z hz hr => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q from
      ⟨hz, (mem_progression hlt.le).mpr hr⟩),
    fun z hz hr h => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q ∧ first p q < z from
      ⟨hz, (mem_progression hlt.le).mpr hr, h⟩)⟩

lemma valid_orbit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (i : ℕ) :
    (f^[i] (p,q)).1.Prime ∧ (f^[i] (p,q)).2.Prime ∧ (f^[i] (p,q)).1 < (f^[i] (p,q)).2 := by
  induction i with
  | zero => exact ⟨hp,hq,hlt⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a,b,c,_⟩ := step ih.1 ih.2.1 ih.2.2
    exact ⟨a,b,c⟩

lemma gap_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (i : ℕ) :
    (f^[i] (p,q)).2 - (f^[i] (p,q)).1 ∣ (f^[i+1] (p,q)).2 - (f^[i+1] (p,q)).1 := by
  rw [Function.iterate_succ_apply']
  obtain ⟨a,b,c⟩ := valid_orbit hp hq hlt i
  exact (refinement a b c).1

lemma stabilize {g : ℕ → ℕ} (hg : Monotone g)
    (hb : ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, g n ≤ C) :
    ∃ t : ℕ, ∀ k, g (t+k) = g t := by
  obtain ⟨C,h⟩ := hb
  have hall (i : ℕ) : g i ≤ C := by
    obtain ⟨j,hj,hb⟩ := h i
    exact (hg hj).trans hb
  have hfin : (Set.range g).Finite :=
    (Set.finite_Iic C).subset (Set.range_subset_iff.mpr hall)
  obtain ⟨x, ⟨t,rfl⟩, hx⟩ := Set.exists_max_image (Set.range g) id hfin (Set.range_nonempty g)
  exact ⟨t, fun k => le_antisymm (hx _ (Set.mem_range_self (t+k))) (hg (by omega))⟩

lemma binary_small {x y : ℕ}
    (he : ordCompl[2] x = ordCompl[2] y) (hl : y < 4*x) : y ≤ 2*x := by
  have ha := Nat.ordProj_mul_ordCompl_eq_self x 2
  have hb := Nat.ordProj_mul_ordCompl_eq_self y 2
  rw [← he] at hb
  by_cases h : y.factorization 2 ≤ x.factorization 2 + 1
  · have hh := Nat.mul_le_mul_right (ordCompl[2] x) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [hb, _root_.pow_succ' 2, mul_assoc, ha] at hh
    exact hh
  · have hh := Nat.mul_le_mul_right (ordCompl[2] x) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show x.factorization 2 + 2 ≤ y.factorization 2 by omega))
    rw [hb,pow_add,mul_comm (2^x.factorization 2),mul_assoc,ha] at hh
    omega

lemma rigid_tail (growth : OMA.R_mo_139058_R2.H1) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let d := fun i : ℕ => (f^[i] (p,q)).2 - (f^[i] (p,q)).1
    ∃ N : ℕ, (∀ k : ℕ, d (N+k) = d N) ∨ (∀ k : ℕ, d (N+k) = 2^k*d N) := by
  intro d
  let x (n : ℕ) := f^[n] (p,q)
  have pos (i : ℕ) : 0 < d i := Nat.sub_pos_of_lt (valid_orbit hp hq hlt i).2.2
  have ds (i : ℕ) : d i ∣ d (i+1) := gap_dvd hp hq hlt i
  have mono : Monotone d := monotone_nat_of_le_succ (fun i => Nat.le_of_dvd (pos _) (ds i))
  have sx (i : ℕ) : x (i+1) = f (x i) := Function.iterate_succ_apply' _ _ _
  by_cases he : ∃ i : ℕ, d (i+1) = d (i+2)
  · obtain ⟨i,hi⟩ := he
    have hc : ∀ z, Nat.Prime z → z ≡ (x (i+1)).1 [MOD d (i+1)] → (x (i+1)).1 ≤ z := by
      have g := valid_orbit hp hq hlt i
      change ∀ z, Nat.Prime z → z ≡ (x (i+1)).1 [MOD (x (i+1)).2-(x (i+1)).1] → _
      rw [sx]
      exact (refinement g.1 g.2.1 g.2.2).2
    have hret : x (i+3) = x (i+1) := by
      have g := valid_orbit hp hq hlt (i+1)
      have hr := local_rules g.1 g.2.1 g.2.2 hc
      have e : (f (x (i+1))).2 - (f (x (i+1))).1 = (x (i+1)).2 - (x (i+1)).1 := by
        rw [← sx]; exact hi.symm
      rw [sx (i+2), sx (i+1)]
      exact hr.1 e
    have repeat2 (k : ℕ) : x (i+3+k) = x (i+1+k) := by
      induction k with
      | zero => exact hret
      | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc (i+1), sx, sx (i+1+k), ih]
    refine ⟨i+1,Or.inl ?_⟩
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hr : d (i+3+k) = d (i+1+k) := congrArg (fun z : ℕ × ℕ => z.2 - z.1) (repeat2 k)
      exact le_antisymm ((mono (show i+1+(k+1) ≤ i+3+k by omega)).trans (hr.trans ih).le)
        (mono (by omega))
  · have strict (i : ℕ) : d (i+1) < d (i+1+1) :=
      lt_of_le_of_ne (mono (by omega)) (fun e => he ⟨i,e⟩)
    have hsub : ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, d (n+1) ≤ C*2^n := by
      obtain ⟨C,h⟩ := growth p q hp hq hlt
      refine ⟨2*C,fun N => ?_⟩
      obtain ⟨m,hm,he'⟩ := h (N+1)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      exact ⟨n,by omega,he'.trans (by rw [pow_succ]; exact le_of_eq (by ring))⟩
    obtain ⟨N,hN⟩ := doubling_tail (d := fun n => d (n+1)) (fun n => pos _) (fun n => by
      exact strict n) (fun n => ds _) hsub
    refine ⟨N+1,Or.inr fun k => ?_⟩
    rw [show N+1+k=N+k+1 by omega]
    exact hN k

/-- The odd part need only be bounded on a cofinal set of times.
There is no bound here on the two-adic valuation. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    let d := fun n : ℕ => (f^[n] (p,q)).2 - (f^[n] (p,q)).1
    ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, ordCompl[2] (d n) ≤ B

/-- Only consider orbits where the odd part never changes.
The local test is that jumps by a factor at least four stop. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    let d := fun n : ℕ => (f^[n] (p,q)).2 - (f^[n] (p,q)).1
    (∀ n, ordCompl[2] (d n) = ordCompl[2] (d 0)) →
    ∃ t : ℕ, ∀ k : ℕ, d (t+k+1) < 4*d (t+k)

theorem necessary (h : OMA.R_mo_139058_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro p q hp hq hlt d
    obtain ⟨N,hN⟩ := rigid_tail h hp hq hlt
    refine ⟨ordCompl[2] (d N),fun k => ⟨N+k,by omega,?_⟩⟩
    change (∀ i, d (N+i) = d N) ∨ (∀ i, d (N+i) = 2^i*d N) at hN
    rcases hN with hN|hN
    · rw [hN k]
    · rw [hN k, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  · intro p q hp hq hlt d _
    obtain ⟨N,hN⟩ := rigid_tail h hp hq hlt
    change (∀ i, d (N+i) = d N) ∨ (∀ i, d (N+i) = 2^i*d N) at hN
    have pos : 0 < d N := Nat.sub_pos_of_lt (valid_orbit hp hq hlt N).2.2
    refine ⟨N, fun k => ?_⟩
    rw [Nat.add_assoc]
    rcases hN with hN|hN
    · rw [hN (k+1), hN k]; omega
    · rw [hN (k+1), hN k, _root_.pow_succ', mul_assoc]
      have hpos : 0 < 2^k*d N := Nat.mul_pos (by positivity) pos
      omega

theorem main : H1 → H2 → OMA.R_mo_139058_R2.H1 := by
  intro oddPart binary p q hp hq hlt
  let d := fun n : ℕ => (f^[n] (p,q)).2 - (f^[n] (p,q)).1
  let g := fun n : ℕ => ordCompl[2] (d n)
  have pos (n : ℕ) : 0 < d n := Nat.sub_pos_of_lt (valid_orbit hp hq hlt n).2.2
  have monotone : Monotone g := by
    apply monotone_nat_of_le_succ
    intro n
    exact Nat.le_of_dvd (Nat.ordCompl_pos 2 (pos _).ne')
      (Nat.ordCompl_dvd_ordCompl_of_dvd (gap_dvd hp hq hlt n) 2)
  obtain ⟨t,ht⟩ := stabilize monotone (oddPart p q hp hq hlt)
  obtain ⟨a,b,c⟩ := valid_orbit hp hq hlt t
  have shifted := binary _ _ a b c
  let y := f^[t] (p,q)
  have eq (n : ℕ) : f^[n] (y.1,y.2) = f^[t+n] (p,q) := by
    rw [Nat.add_comm t, Function.iterate_add_apply]
  have jump : ∃ u : ℕ, ∀ k, d (t+(u+k+1)) < 4*d (t+(u+k)) := by
    change (∀ n, ordCompl[2] ((f^[n] (y.1,y.2)).2 - (f^[n] (y.1,y.2)).1) =
      ordCompl[2] ((f^[0] (y.1,y.2)).2 - (f^[0] (y.1,y.2)).1)) →
      ∃ u : ℕ, ∀ k, (f^[u+k+1] (y.1,y.2)).2 - (f^[u+k+1] (y.1,y.2)).1 <
        4*((f^[u+k] (y.1,y.2)).2 - (f^[u+k] (y.1,y.2)).1) at shifted
    simp_rw [eq] at shifted
    exact shifted (fun n => ht n)
  obtain ⟨u,hu⟩ := jump
  have upper (k : ℕ) : d (t+(u+k)) ≤ d (t+u)*2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := (ht (u+k)).trans (ht (u+k+1)).symm
      have hh := binary_small he (hu k)
      rw [pow_succ]
      change d (t+(u+k+1)) ≤ _
      exact hh.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))
  refine ⟨d (t+u), fun N => ⟨t+(u+N),by omega,?_⟩⟩
  exact (upper N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end OMA.R_mo_139058_R2_H1_R1
