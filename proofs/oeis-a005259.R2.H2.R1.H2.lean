import OMAReductions.R_oeis_a005259_R2_H2_R1

/- GearoidDC. All positive powers in Sun's Apéry irreducibility conjecture.
   Statement by niclorusso, reductions by hafidh561 and mushfique-dgist.
   The same prime-degree moduli occur in teamwong111's R3. We verify by Horner.
   The shift and binomial selection adapt the work of GearoidDC, GearoidDC's dot
   and the composite-degree scout. Our earlier board proofs used Dusart 6.8.
   Here the fourth-order equation and resultants remove that external input.
   The derivative root count follows from Rolle applied to Rodrigues' formula.
   For the large degrees take a prime divisor of a binomial coefficient chosen
   from the degree forced by the shifted valuation, accounting for all primes
   of bad reduction at once. The short prefix uses Lucas primality. -/

open Polynomial Finset OMA.S_oeis_a005259
namespace AperyCut
lemma nearTop {p n : ℕ} (h : ∀ k, 0 < k → k < n → p ∣ n.choose k)
    (i : ℕ) (hi : 2*i < n) : (n-1).choose (2*i) ≡ 1 [MOD p] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have aux (k : ℕ) (hk : k+1 < n) :
        (n-1).choose k + (n-1).choose (k+1) ≡ 0 [MOD p] := by
      rw [← Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact (h _ (by omega) hk).modEq_zero_nat
    have h1 := aux (2*i) (by omega)
    have h2 := aux (2*i+1) (by omega)
    rw [add_comm] at h1
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    exact (Nat.ModEq.add_left_cancel' _ (h2.trans h1.symm)).trans (ih (by omega))

lemma block {p : ℕ} (hp : p.Prime) (ho : Odd p) (r : ℕ) :
    (p^(r+1)).choose (p^r) ≡ p [MOD p^2] := by
  let n := p^(r+1)
  let m := p^r
  have hm : 0 < m := pow_pos hp.pos _
  have hn : n = p*m := pow_succ' _ _
  have hmn : m < n := by rw [hn]; exact lt_mul_of_one_lt_left hm hp.one_lt
  have hh : ∀ k, 0 < k → k < n → p ∣ n.choose k :=
    fun _ h0 hlt => hp.dvd_choose_pow h0.ne' hlt.ne
  obtain ⟨i,hi⟩ := (ho.pow : Odd m)
  have hw : (n-1).choose (m-1) ≡ 1 [MOD p] := by
    rw [show m-1 = 2*i by omega]
    exact nearTop hh i (by omega)
  have he : n.choose m = p * (n-1).choose (m-1) := by
    apply Nat.eq_of_mul_eq_mul_right hm
    have ht := Nat.add_one_mul_choose_eq (n-1) (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hm] at ht
    rw [← ht, hn]
    ac_rfl
  change n.choose m ≡ p [MOD p^2]
  rw [he, pow_two]
  simpa only [mul_one] using hw.mul_left' p

theorem factor_bound {p n j : ℕ} (hp : p.Prime) (B D : ℤ[X])
    (hdeg : B.natDegree + D.natDegree = n)
    (hn : (B*D).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hl : ∀ i < n, (p:ℤ) ∣ (B*D).coeff i)
    (hj : ¬ (p:ℤ)^2 ∣ (B*D).coeff j) :
    B.natDegree ≤ j ∨ D.natDegree ≤ j := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have ht : n ≤ ((B*D).map f).natTrailingDegree := by
    apply le_natTrailingDegree hn
    intro i hi
    rw [coeff_map, Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hl i hi)
  rw [Polynomial.map_mul] at hn ht
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  have hb := (B.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have hd := (D.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  change n ≤ (B.map f).natTrailingDegree + (D.map f).natTrailingDegree at ht
  by_contra! hc
  apply hj
  rw [coeff_mul, pow_two]
  apply dvd_sum
  intro x hx
  have he := mem_antidiagonal.mp hx
  apply mul_dvd_mul
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : (B.map f).coeff x.1 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : (D.map f).coeff x.2 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at hz

def run (n x M : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,0)
  | k+1 =>
    let r := run n x M k
    let b := r.1 * (n+k+1)^2 * (n-k)^2 / (k+1)^4
    (b, (r.2.1*x+b)%M, (r.2.2*x+r.2.1)%M)

def A (n k : ℕ) := n.choose k ^ 2 * (n+k).choose k ^ 2
noncomputable def F (n j : ℕ) : ℕ[X] :=
  ∑ i ∈ range (j+1), C (A n i) * X^(j-i)

theorem ratio (n k : ℕ) :
    A n k * (n+k+1)^2 * (n-k)^2 / (k+1)^4 = A n (k+1) := by
  have he : A n k * (n+k+1)^2 * (n-k)^2 = A n (k+1) * (k+1)^4 := by
    unfold A
    calc
      _ = (n.choose k * (n-k))^2 * ((n+k).choose k * (n+k+1))^2 := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq, mul_comm ((n+k).choose k), Nat.add_one_mul_choose_eq, Nat.add_assoc n k 1]
        ring
  rw [he, Nat.mul_div_cancel _ (by positivity)]

lemma step (n j : ℕ) : F n (j+1) = F n j * X + C (A n (j+1)) := by
  unfold F
  rw [sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show j+1-i=j-i+1 by omega,pow_succ,mul_assoc]

theorem correct (n x M j : ℕ) (hm : 1 < M) :
    run n x M j = (A n j, (F n j).eval x % M, (derivative (F n j)).eval x % M) := by
  induction j with
  | zero => simp [run, F, A, Nat.mod_eq_of_lt hm]
  | succ j ih =>
    rw [run, ih, step]
    simp only [ratio, eval_add, eval_mul, eval_X, eval_C, derivative_add, derivative_mul,
      derivative_X, derivative_C, mul_one, add_zero]
    simp only [Nat.add_mod_mod]
    simp [Nat.add_mod, Nat.mul_mod, add_comm]

noncomputable def ZF (n : ℕ) := (F n n).map (Nat.castRingHom ℤ)

lemma g_coeff (n i : ℕ) : (aperyPoly n).coeff i = if i ≤ n then (A n i : ℚ) else 0 := by
  simp only [aperyPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [mem_range,
    A]

lemma g_deg (n : ℕ) : (aperyPoly n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [g_coeff, if_neg (not_le.mpr hi)]
  · rw [g_coeff, if_pos le_rfl]
    have : 0 < A n n := by unfold A; exact Nat.mul_pos (pow_pos (Nat.choose_pos le_rfl) _) (pow_pos (Nat.choose_pos (by omega)) _)
    exact_mod_cast this.ne'

lemma zf_coeff (n i : ℕ) : (ZF n).coeff i = if i ≤ n then (A n (n-i) : ℤ) else 0 := by
  rw [ZF, coeff_map, F, finsetSum_coeff]
  by_cases hi : i ≤ n
  · rw [sum_eq_single (n-i), coeff_C_mul_X_pow,if_pos (by omega),if_pos hi]
    · simp
    · intro j hj ne
      have := mem_range.mp hj
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · simp [mem_range]
  · rw [sum_eq_zero, map_zero, if_neg hi]
    intro j _
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma zf_shape (n : ℕ) : (ZF n).Monic ∧ (ZF n).natDegree = n := by
  have h : (ZF n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [zf_coeff, if_neg (not_le.mpr hi)]
  have he : (ZF n).coeff n = 1 := by simp [zf_coeff,A]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h he,
    natDegree_eq_of_le_of_coeff_ne_zero h (by rw [he]; decide)⟩

lemma g_reverse (n : ℕ) : (aperyPoly n).reverse = (ZF n).map (Int.castRingHom ℚ) := by
  ext i
  by_cases hi : i ≤ n
  · rw [coeff_reverse,g_deg,revAt_le hi,g_coeff,if_pos (Nat.sub_le _ _),
      coeff_map,zf_coeff,if_pos hi]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
      (by rw [g_deg]; omega)), coeff_map,zf_coeff,if_neg hi,map_zero]

lemma reverse_irred {f : ℚ[X]} (hd : 0 < f.natDegree) (hc : f.coeff 0 ≠ 0)
    (h : Irreducible f.reverse) : Irreducible f := by
  have aux (a : ℚ[X]) (ha : a.coeff 0 ≠ 0) (hu : IsUnit a.reverse) : IsUnit a := by
    have hz := natDegree_eq_zero_of_isUnit hu
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr ha),Nat.sub_zero] at hz
    rw [eq_C_of_natDegree_eq_zero hz]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  refine ⟨not_isUnit_of_natDegree_pos _ hd, ?_⟩
  intro a b hab
  rw [hab,reverse_mul_of_domain] at h
  rw [hab,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hc
  exact (h.isUnit_or_isUnit rfl).imp (aux a (left_ne_zero_of_mul hc)) (aux b (right_ne_zero_of_mul hc))

theorem reciprocal_factor {n : ℕ} (hn : Odd n) (hr : ¬ Irreducible (aperyPoly n)) :
    ∃ B E : ℤ[X], B.Monic ∧ E.Monic ∧ B * E = ZF n ∧
      0 < B.natDegree ∧ B.natDegree < E.natDegree ∧ B.natDegree + E.natDegree = n := by
  obtain ⟨hm,hd⟩ := zf_shape n
  obtain ⟨k,hk⟩ := hn
  have hi : ¬ Irreducible (ZF n) := by
    intro hi
    apply hr
    apply reverse_irred
    · rw [g_deg]; omega
    · simp [g_coeff,A]
    rw [g_reverse]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  rw [hm.irreducible_iff_natDegree, and_iff_right (show ZF n ≠ 1 by
    intro h; rw [h,natDegree_one] at hd; omega)] at hi
  push Not at hi
  obtain ⟨B,E,hB,hE,he,hb,he'⟩ := hi
  have hs : B.natDegree + E.natDegree = n := by
    rw [← natDegree_mul hB.ne_zero hE.ne_zero,he,hd]
  by_cases hlt : B.natDegree < E.natDegree
  · exact ⟨B,E,hB,hE,he,by omega,hlt,hs⟩
  · exact ⟨E,B,hE,hB,(mul_comm _ _).trans he,by omega,by omega,by omega⟩

theorem shifted_shapes {p : ℕ} (hp : p.Prime) {B E : ℤ[X]}
    (hb : B.Monic) (he : E.Monic)
    (h : ∀ i < B.natDegree+E.natDegree, (p:ℤ) ∣ (B*E).coeff i) :
    C (p:ℤ) ∣ B-X^B.natDegree ∧ C (p:ℤ) ∣ E-X^E.natDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hn := (hb.mul he).map f |>.ne_zero
  have ht : B.natDegree+E.natDegree ≤ ((B*E).map f).natTrailingDegree := by
    apply le_natTrailingDegree hn
    intro i hi
    rw [coeff_map,Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i hi)
  rw [Polynomial.map_mul,natTrailingDegree_mul (hb.map f).ne_zero (he.map f).ne_zero] at ht
  have h1 := (B.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have h2 := (E.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have aux (A : ℤ[X]) (ha : A.Monic) (hl : A.natDegree ≤ (A.map f).natTrailingDegree) :
      C (p:ℤ) ∣ A-X^A.natDegree := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,coeff_X_pow]
    rcases lt_trichotomy i A.natDegree with l|e|g
    · rw [if_neg l.ne,sub_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hz : (A.map f).coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree (l.trans_le hl)
      rwa [coeff_map] at hz
    · subst i; simp [ha.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt g,g.ne']
  exact ⟨aux B hb (by omega),aux E he (by omega)⟩

theorem exact_degree {p m : ℕ} (hp : p.Prime) {B E : ℤ[X]}
    (hb : B.Monic) (he : E.Monic) (hj : 0 < B.natDegree)
    (hlt : B.natDegree < E.natDegree)
    (h : ∀ i < B.natDegree+E.natDegree, (p:ℤ) ∣ (B*E).coeff i)
    (hc : ¬(p:ℤ)^3 ∣ (B*E).coeff 0)
    (hlo : ∀ i < m, (p:ℤ)^2 ∣ (B*E).coeff i)
    (hm : ¬(p:ℤ)^2 ∣ (B*E).coeff m) : B.natDegree = m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu := factor_bound hp B E rfl ((hb.mul he).map _).ne_zero h hm
  obtain ⟨⟨L,hL⟩,⟨M,hM⟩⟩ := shifted_shapes hp hb he h
  have hB := sub_eq_iff_eq_add.mp hL
  have hE := sub_eq_iff_eq_add.mp hM
  have hn : ¬(p:ℤ)^2 ∣ E.coeff 0 := by
    intro hd
    apply hc
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, pow_succ',hB,coeff_add,coeff_X_pow,if_neg hj.ne,add_zero,coeff_C_mul]
    exact mul_dvd_mul (dvd_mul_right _ _) hd
  have hge : m ≤ B.natDegree := by
    by_contra! hh
    have hx := hlo _ hh
    have hy : (p:ℤ)^2 ∣ (B*E).coeff B.natDegree - E.coeff 0 := by
      have ht : B*E = X^B.natDegree*E + C ((p:ℤ)^2)*(L*M) + (C (p:ℤ)*L)*X^E.natDegree := by
        conv_lhs => rw [hB]
        rw [map_pow,show (C (p:ℤ)*L+X^B.natDegree)*E =
          X^B.natDegree*E+C (p:ℤ)*L*E by ring]
        conv_lhs => rhs; rw [hE]
        ring
      rw [ht,coeff_add,coeff_add,coeff_X_pow_mul',coeff_mul_X_pow',if_neg (not_le.mpr hlt),
        if_pos le_rfl,Nat.sub_self,coeff_C_mul,add_zero,add_sub_cancel_left]
      exact dvd_mul_right _ _
    exact hn (by simpa using dvd_sub hx hy)
  omega

noncomputable def secP (a : ℕ) (f : ℤ[X]) := expand ℤ a (contract a f)

variable {a : ℕ} {p : ℤ} {B E U V : ℤ[X]}
theorem section_coeff (ha : 0 < a) (f : ℤ[X]) (i : ℕ) :
    (secP a f).coeff i = if a ∣ i then f.coeff i else 0 := by
  rw [secP, coeff_expand ha, coeff_contract ha.ne']
  split <;> rename_i h
  · rw [Nat.div_mul_cancel h]
  · rfl

noncomputable def scaleP (p : ℕ) : ℤ[X] :=
  ∏ i ∈ range (p-1), (X + C ((i:ℤ)+1))

lemma scaleP_symm {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (scaleP p).eval (-(p:ℤ)) = (scaleP p).eval 0 := by
  have he : Even (p-1) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  simp only [scaleP, eval_prod, eval_add, eval_X, eval_C, zero_add]
  rw [← prod_range_reflect (fun j => (j:ℤ)+1) (p-1)]
  calc
    _ = ∏ j ∈ range (p-1), (-1:ℤ) * (((p-1-1-j : ℕ):ℤ)+1) := by
      apply prod_congr rfl
      intro j hj
      have := mem_range.mp hj
      omega
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, he.neg_one_pow, one_mul]

lemma scaleP_reduce {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (scaleP p).map (Int.castRingHom (ZMod p)) =
      C (((scaleP p).eval 0 : ℤ) : ZMod p) * (1-X^(p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := ZMod p))
  · intro x
    simp only [id_eq, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
    by_cases hx : x = 0
    · subst x
      simp [zero_pow (show p-1 ≠ 0 by omega)]
    rw [ZMod.pow_card_sub_one_eq_one hx, sub_self, mul_zero, scaleP, Polynomial.map_prod, eval_prod]
    have hn : (-x).val ≠ 0 := (ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr hx)
    have hl := (-x).val_lt
    apply prod_eq_zero (mem_range.mpr (show (-x).val-1 < p-1 by omega))
    simp only [Polynomial.map_add, map_X, map_C, eval_add, eval_X, eval_C,
      Int.coe_castRingHom, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
      ZMod.natCast_zmod_val, add_neg_cancel]
  · rw [ZMod.card]
    apply max_lt
    · apply lt_of_le_of_lt natDegree_map_le
      unfold scaleP
      apply lt_of_le_of_lt (natDegree_prod_le _ _)
      simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
      omega
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C, zero_add]
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [natDegree_one, natDegree_X_pow]
      omega

lemma scaleP_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (j : ℕ) :
    (p:ℤ)^3 ∣ (scaleP p).eval ((j:ℤ)*p) - (scaleP p).eval 0 := by
  let P := scaleP p
  have hd : X - C (0:ℤ) ∣ P - C (P.eval 0) := X_sub_C_dvd_sub_C_eval
  rw [map_zero, sub_zero] at hd
  obtain ⟨R,hR⟩ := hd
  have hz : R.eval (-(p:ℤ)) = 0 := by
    have hh := congrArg (eval (-(p:ℤ))) hR
    rw [eval_sub, eval_C, scaleP_symm hp h5, sub_self, eval_mul, eval_X] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by omega)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show R.IsRoot (-(p:ℤ)) from hz)
  rw [hQ] at hR
  have hu : (p:ℤ) ∣ Q.eval 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hh := congrArg (fun V : ℤ[X] => V.map (Int.castRingHom (ZMod p))) hR
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, Int.coe_castRingHom,
      Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero, map_zero, sub_zero] at hh
    rw [scaleP_reduce hp h5] at hh
    have hc := congrArg (fun V => Polynomial.coeff V 2) hh
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_C, coeff_X_mul,
      coeff_zero_eq_eval_zero,
      show 2 ≠ p-1 by omega] at hc
    simpa using hc.symm
  have hv : (p:ℤ) ∣ Q.eval ((j:ℤ)*p) := by
    have hh := Polynomial.sub_dvd_eval_sub ((j:ℤ)*p) 0 Q
    rw [sub_zero] at hh
    exact (dvd_sub_left hu).mp ((dvd_mul_left _ _).trans hh)
  have hh := congrArg (eval ((j:ℤ)*p)) hR
  rw [eval_sub, eval_C, eval_mul, eval_X, eval_mul, eval_sub, eval_X, eval_C] at hh
  change _ ∣ P.eval ((j:ℤ)*p) - P.eval 0
  rw [hh]
  obtain ⟨q,hq⟩ := hv
  rw [hq]
  exact ⟨(j:ℤ)*(j+1)*q, by ring⟩

lemma scaleP_eval (p m : ℕ) :
    (scaleP p).eval (m:ℤ) = (((m+1).ascFactorial (p-1) : ℕ) : ℤ) := by
  suffices hh : ∀ k : ℕ, (∏ i ∈ range k, ((m:ℤ)+((i:ℤ)+1))) =
      (((m+1).ascFactorial k : ℕ) : ℤ) by
    simpa only [scaleP, eval_prod, eval_add, eval_X, eval_C] using hh (p-1)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.ascFactorial_succ]
    push_cast
    ring

lemma scale_block {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (j : ℕ) :
    (j*p+1).ascFactorial (p-1) ≡ (p-1).factorial [MOD p^3] := by
  symm
  rw [Nat.modEq_iff_dvd, Nat.cast_pow]
  have h := scaleP_three hp h5 j
  rw [← Nat.cast_mul, scaleP_eval, ← Nat.cast_zero (R:=ℤ), scaleP_eval,
    zero_add, Nat.one_ascFactorial] at h
  exact h

def scaleUnit (p j : ℕ) : ℕ :=
  ∏ i ∈ range j, (i*p+1).ascFactorial (p-1)

lemma scaleUnit_mod {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (j : ℕ) :
    scaleUnit p j ≡ (p-1).factorial^j [MOD p^3] := by
  induction j with
  | zero => simp [scaleUnit, Nat.ModEq]
  | succ j ih =>
    rw [scaleUnit, prod_range_succ, pow_succ]
    exact ih.mul (scale_block hp h5 j)

lemma scale_factorial {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (j*p).factorial = j.factorial * p^j * scaleUnit p j := by
  induction j with
  | zero => simp [scaleUnit]
  | succ j ih =>
    have h := Nat.factorial_mul_ascFactorial (j*p) (p-1)
    rw [Nat.succ_mul, show j*p+p = (j*p+(p-1))+1 by have := hp.pos; omega,
      Nat.factorial_succ, ← h, ih, Nat.factorial_succ, pow_succ, show scaleUnit p (j+1) = ∏ i ∈ range (j+1), (i*p+1).ascFactorial (p-1) by rfl,
      prod_range_succ, ← show j*p+p = (j*p+(p-1))+1 by have := hp.pos; omega]
    unfold scaleUnit
    ring

lemma scale_coprime {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p) :
    p.Coprime n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact (hp.coprime_iff_not_dvd.mpr fun h => (Nat.not_le.mpr hn)
      (Nat.le_of_dvd (by omega) h)).mul_right (ih (by omega))

lemma scale_choose_add {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^3] := by
  let L := ((a+b)*p).choose (b*p)
  let R := (a+b).choose b
  let d := a.factorial * b.factorial * p^(a+b)
  have he : L * (scaleUnit p a * scaleUnit p b) = R * scaleUnit p (a+b) := by
    have hpos : 0 < d := mul_pos
      (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (pow_pos hp.pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hv := Nat.add_choose_mul_factorial_mul_factorial (a*p) (b*p)
    rw [← Nat.add_mul, scale_factorial hp a, scale_factorial hp b, scale_factorial hp (a+b),
      ← Nat.add_choose_mul_factorial_mul_factorial a b] at hv
    unfold L R d
    rw [pow_add] at hv ⊢
    convert hv using 1 <;> ring
  apply Nat.ModEq.cancel_right_of_coprime
    ((scale_coprime hp (p-1) (by omega)).pow 3 (a+b))
  have hl := (scaleUnit_mod hp h5 a).mul (scaleUnit_mod hp h5 b)
  rw [← pow_add] at hl
  have hh := hl.symm.mul_left L
  rw [he] at hh
  exact hh.trans ((scaleUnit_mod hp h5 (a+b)).mul_left R)

lemma scale_choose_once {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    (a*p).choose (b*p) ≡ a.choose b [MOD p^3] := by
  by_cases h : b ≤ a
  · have hh := scale_choose_add hp h5 (a-b) b
    rw [Nat.sub_add_cancel h] at hh
    exact hh
  · have hl := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hl hp.pos),
      Nat.choose_eq_zero_of_lt hl]

theorem scaled_choose {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b r : ℕ) :
    (a*p^r).choose (b*p^r) ≡ a.choose b [MOD p^3] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [pow_succ p r, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (scale_choose_once hp h5 _ _).trans ih

lemma sparse_choose {p : ℕ} (hp : p.Prime) {r j : ℕ}
    (hn : ¬ p^r ∣ j) : p^2 ∣ (p^(r+1)).choose j := by
  let n := p^(r+1)
  have he : p^r ∣ n := pow_dvd_pow _ (by omega)
  have hj : j ≠ 0 := by intro h; exact hn (by rw [h]; simp)
  have hjn : j ≠ n := by intro h; exact hn (h.symm ▸ he)
  obtain ⟨b,hb⟩ := hp.dvd_choose_pow hj hjn
  have eq : n ∣ n.choose j * j := by
    have e := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rw [Nat.sub_add_cancel (show 1 ≤ n from pow_pos hp.pos _),
      Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
    rw [← e]
    exact dvd_mul_right _ _
  rw [hb] at eq
  have h : p^r ∣ b*j := by
    dsimp [n] at eq
    rw [pow_succ', mul_assoc] at eq
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos eq
  have hd : p ∣ b := by
    by_contra ht
    exact hn (((hp.coprime_iff_not_dvd.mpr ht).pow_left r).dvd_of_dvd_mul_left h)
  change p^2 ∣ n.choose j
  rw [hb,pow_two]
  exact mul_dvd_mul (dvd_refl _) hd

lemma compression {p : ℕ} (hp : p.Prime)
    (sc : ∀ a b r : ℕ, (a*p^r).choose (b*p^r) ≡ a.choose b [MOD p^3]) (r : ℕ) :
    ∃ P : ℤ[X], C (p:ℤ)^3 ∣ P - ZF p ∧
      C (p:ℤ)^4 ∣ ZF (p^(r+1)) - P.comp (X^(p^r)) := by
  have hm := pow_pos hp.pos r
  refine ⟨contract (p^r) (ZF (p^(r+1))), ?_, ?_⟩
  · rw [← map_pow, C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_contract hm.ne', zf_coeff, zf_coeff, pow_succ' p r]
    simp only [Nat.mul_le_mul_right_iff hm]
    split
    · rw [← Nat.sub_mul]
      have h := ((sc p (p-i) r).pow 2).mul ((sc (p+(p-i)) (p-i) r).pow 2)
      rw [add_mul] at h
      simpa only [Nat.cast_pow, A] using h.symm.dvd
    · simp
  · change C (p:ℤ)^4 ∣ ZF (p^(r+1)) - secP (p^r) (ZF (p^(r+1)))
    rw [← map_pow, C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, section_coeff hm]
    by_cases hi : p^r ∣ i
    · simp [hi]
    rw [if_neg hi,sub_zero,zf_coeff]
    split
    · rename_i hle
      have hn : ¬p^r ∣ p^(r+1)-i := by
        intro h
        have h1 := Nat.dvd_sub (show p^r ∣ p^(r+1) from pow_dvd_pow _ (by omega)) h
        rw [Nat.sub_sub_self hle] at h1
        exact hi h1
      have h2 := pow_dvd_pow_of_dvd (sparse_choose hp hn) 2
      rw [← pow_mul] at h2
      exact_mod_cast dvd_mul_of_dvd_left h2 ((p^(r+1)+(p^(r+1)-i)).choose (p^(r+1)-i)^2)
    · simp

lemma root_quotient (P : ℤ[X]) (r : ℤ) :
    ∃ V : ℤ[X], P - C (P.eval r) = (X-C r)*V ∧ V.eval r = P.derivative.eval r := by
  have hv : X-C r ∣ P - C (P.eval r) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨V,hV⟩ := hv
  refine ⟨V,hV,?_⟩
  have h := congrArg (fun F : ℤ[X] => F.derivative.eval r) hV
  simpa [derivative_sub, derivative_mul] using h.symm

theorem prime_shape {p : ℕ} (hp : p.Prime) :
    ∃ W : ℤ[X], ZF p = X^p + C ((A p p):ℤ) + C ((p:ℤ)^2)*W := by
  suffices C ((p:ℤ)^2) ∣ ZF p - (X^p + C ((A p p):ℤ)) by
    obtain ⟨W,hW⟩ := this
    exact ⟨W,by rw [← hW]; ring⟩
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub, zf_coeff, coeff_add, coeff_X_pow, coeff_C]
  rcases eq_or_ne i 0 with rfl|hi
  · simp [Ne.symm hp.ne_zero]
  rcases lt_trichotomy i p with hl|rfl|hg
  · rw [if_pos hl.le, if_neg hl.ne, if_neg hi, add_zero, sub_zero]
    have h : p ∣ p.choose (p-i) := by
      simpa using hp.dvd_choose_pow (n:=1) (k:=p-i) (by omega) (by simp; omega)
    exact_mod_cast dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) ((p+(p-i)).choose (p-i)^2)
  · simp [hi,A]
  · simp [not_le.mpr hg,hg.ne',hi]

lemma stable_shift {p : ℕ} {a : ℤ} (ha : (p:ℤ)^2 ∣ a^p-a) (r : ℕ) :
    (p:ℤ)^2 ∣ a^(p^r)-a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p r,pow_mul]
    simpa using dvd_add (ih.trans (sub_dvd_pow_sub_pow (a^(p^r)) a p)) ha

lemma height_preserved {p : ℕ} (hp : p.Prime) {P : ℤ[X]} {a : ℤ}
    (hP : C (p:ℤ)^3 ∣ P - ZF p)
    (ha : (p:ℤ)^2 ∣ a^p-a) (r : ℕ)
    (hc : C (p:ℤ)^4 ∣ ZF (p^(r+1)) - P.comp (X^(p^r))) :
    (p:ℤ)^3 ∣ (ZF (p^(r+1))).eval a - (ZF p).eval a := by
  let x := a^(p^r)
  have he : (p:ℤ)^2 ∣ x-a := stable_shift ha r
  have hd : (p:ℤ) ∣ (ZF p).derivative.eval a := by
    obtain ⟨W,hW⟩ := prime_shape hp
    rw [hW,derivative_add,derivative_add,derivative_X_pow,derivative_C,
      derivative_C_mul,add_zero,eval_add,eval_mul,eval_C,eval_mul,eval_C]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  obtain ⟨V,hV,hVr⟩ := root_quotient (ZF p) a
  have hv : (p:ℤ) ∣ V.eval x := by
    rw [← hVr] at hd
    have ht := ((dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans he).trans (sub_dvd_eval_sub x a V)
    simpa using dvd_add ht hd
  have h1 : (p:ℤ)^3 ∣ (ZF p).eval x - (ZF p).eval a := by
    have h := congrArg (fun Q : ℤ[X] => Q.eval x) hV
    simp only [eval_sub,eval_C,eval_mul,eval_X] at h
    rw [h,show (p:ℤ)^3=(p:ℤ)^2*p by ring]
    exact mul_dvd_mul he hv
  obtain ⟨T,hT⟩ := hP
  obtain ⟨U,hU⟩ := (pow_dvd_pow (C (p:ℤ)) (by decide : 3 ≤ 4)).trans hc
  rw [sub_eq_iff_eq_add.mp hU,eval_add,eval_mul,eval_pow,eval_C,eval_comp,
    eval_pow,eval_X,sub_eq_iff_eq_add.mp hT,eval_add,eval_mul,eval_pow,eval_C,
    add_sub_assoc,add_sub_assoc]
  exact dvd_add (dvd_mul_right _ _) (dvd_add (dvd_mul_right _ _) h1)

lemma tower_shape {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ W : ℤ[X], ZF (p^(r+1)) = X^(p^(r+1)) + C ((A (p^(r+1)) (p^(r+1))):ℤ) + C ((p:ℤ)^2)*W := by
  let n := p^(r+1)
  have hn : n ≠ 0 := (pow_pos hp.pos _).ne'
  suffices C ((p:ℤ)^2) ∣ ZF n - (X^n + C ((A n n):ℤ)) by
    obtain ⟨W,hW⟩ := this
    exact ⟨W,by change ZF n = X^n + C ((A n n):ℤ) + _; rw [← hW]; ring⟩
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub, zf_coeff, coeff_add, coeff_X_pow, coeff_C]
  rcases eq_or_ne i 0 with rfl|hi
  · simp [Ne.symm hn]
  rcases lt_trichotomy i n with hl|h|hg
  · rw [if_pos hl.le, if_neg hl.ne, if_neg hi, add_zero, sub_zero]
    have h : p ∣ n.choose (n-i) := hp.dvd_choose_pow (by omega) (by omega)
    exact_mod_cast dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) ((n+(n-i)).choose (n-i)^2)
  · subst i; simp [hn,A]
  · simp [not_le.mpr hg,hg.ne',hi]

lemma shifted_cut {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {a : ℤ} (r : ℕ) {B E : ℤ[X]}
    (hb : B.Monic) (he : E.Monic) (hf : B*E = ZF (p^(r+1)))
    (hj : 0 < B.natDegree) (hlt : B.natDegree < E.natDegree) (ha : ¬ (p:ℤ) ∣ a)
    (hc : ¬ (p:ℤ)^3 ∣ (ZF (p^(r+1))).eval a)
    (hlo : (p:ℤ)^2 ∣ (ZF (p^(r+1))).eval a) :
    B.natDegree=p^r := by
  let T := X+C a
  have hd : B.natDegree+E.natDegree = p^(r+1) := by
    rw [← natDegree_mul hb.ne_zero he.ne_zero, hf, (zf_shape _).2]
  have hbt : (B.comp T).natDegree = B.natDegree := by simp only [T,natDegree_comp,natDegree_X_add_C,mul_one]
  have het : (E.comp T).natDegree = E.natDegree := by simp only [T,natDegree_comp,natDegree_X_add_C,mul_one]
  have hz : (B.comp T*E.comp T).coeff 0 = (ZF (p^(r+1))).eval a := by
    rw [← mul_comp,hf,coeff_zero_eq_eval_zero,eval_comp]
    simp [T]
  obtain ⟨W,hW⟩ := tower_shape hp r
  have hx (i : ℕ) (hi : i ≠ 0) :
      (B.comp T*E.comp T).coeff i =
        a^(p^(r+1)-i)*((p^(r+1)).choose i:ℤ) + (p:ℤ)^2*(W.comp T).coeff i := by
    rw [← mul_comp,hf,hW,add_comp,add_comp,pow_comp,X_comp,C_comp,mul_comp,C_comp,
      coeff_add,coeff_add,coeff_C,if_neg hi,add_zero,coeff_C_mul,coeff_X_add_C_pow]
  have hm : 0 < p^r := pow_pos hp.pos _
  have aux : ∀ i < p^r, (p:ℤ)^2 ∣ (B.comp T*E.comp T).coeff i := by
    intro i hi
    rcases eq_or_ne i 0 with rfl|h0
    · rwa [hz]
    rw [hx i h0]
    have hn := sparse_choose hp (Nat.not_dvd_of_pos_of_lt (by omega) hi)
    exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast hn) _) (dvd_mul_right _ _)
  have hl : ∀ i < (B.comp T).natDegree+(E.comp T).natDegree,
      (p:ℤ) ∣ (B.comp T*E.comp T).coeff i := by
    rw [hbt,het,hd]
    intro i hi
    rcases eq_or_ne i 0 with rfl|h0
    · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (aux _ hm)
    rw [hx i h0]
    have hn := hp.dvd_choose_pow h0 hi.ne
    exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast hn) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)

  have hu : ¬ (p:ℤ)^2 ∣ (B.comp T*E.comp T).coeff (p^r) := by
    rw [hx _ hm.ne']
    intro hu
    have hu' := (dvd_add_left (dvd_mul_right ((p:ℤ)^2) ((W.comp T).coeff (p^r)))).mp hu
    have co : p.Coprime a.natAbs := hp.coprime_iff_not_dvd.mpr (by intro ht; apply ha; exact Int.natAbs_dvd_natAbs.mp (by simpa using ht))
    have hh : p^2 ∣ a.natAbs^(p^(r+1)-p^r) * (p^(r+1)).choose (p^r) := by
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hu'
    have hnat := ((co.pow_left 2).pow_right (p^(r+1)-p^r)).dvd_of_dvd_mul_left hh
    have ht := ((block hp (hp.odd_of_ne_two (by omega)) r).dvd_iff (dvd_refl _)).mp hnat
    exact (Nat.not_lt.mpr (Nat.le_of_dvd hp.pos ht)) (by nlinarith [hp.one_lt])
  exact hbt.symm.trans (exact_degree hp (hb.comp_X_add_C a) (he.comp_X_add_C a)
    (by rw [hbt]; exact hj) (by rw [hbt,het]; exact hlt) hl (by rwa [hz]) aux hu)

lemma eval_ZF (n x : ℕ) : (ZF n).eval (x:ℤ) = (((F n n).eval x : ℕ) : ℤ) := by
  exact eval_map_apply (p:=F n n) (Nat.castRingHom ℤ) x

lemma int_rem {a b d : ℕ} (h : a%d=b) : (d:ℤ) ∣ (a:ℤ)-b := by
  subst b
  exact Nat.modEq_iff_dvd.mp (show a%d ≡ a [MOD d] by simp [Nat.ModEq])

end AperyCut

open Polynomial Finset OMA.S_oeis_a005259
namespace AperyCut

lemma single {q m : ℕ} (hq : q.Prime) (hm : m < 2*q) :
    ¬ q^2 ∣ m.factorial := by
  induction m with
  | zero => simp [pow_two, hq.ne_one]
  | succ m ih =>
    rw [Nat.factorial_succ]
    by_cases h : q ∣ m+1
    · have he : m+1=q := by
        obtain ⟨k,hk⟩ := h
        have h1 : k < 2 := Nat.lt_of_mul_lt_mul_left (show q*k < q*2 by omega)
        have h2 : k ≠ 0 := by intro hh; rw [hh,mul_zero] at hk; omega
        rwa [show k=1 by omega,mul_one] at hk
      rw [he,pow_two]
      intro hq2
      have := hq.dvd_factorial.mp (Nat.dvd_of_mul_dvd_mul_left hq.pos hq2)
      omega
    · exact fun hq2 => ih (by omega) (((hq.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hq2)

lemma central {q n : ℕ} (hq : q.Prime) (hn : n < q) (hl : q ≤ n+n) :
    ¬ (q:ℤ)^3 ∣ (ZF n).coeff 0 := by
  rw [zf_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, A, Nat.choose_self,one_pow,one_mul]
  have h := hq.dvd_choose hn (show n+n-n < q by omega) hl
  obtain ⟨c,hc⟩ := h
  intro hd
  have he : q^3 ∣ (n+n).choose n ^ 2 := by exact_mod_cast hd
  rw [hc,mul_pow,pow_succ q 2] at he
  have hc' := hq.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 2) he)
  apply single hq (by omega : n+n < 2*q)
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n n),hc,pow_two]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl q) hc') _) _

theorem upper_cut {q n : ℕ} (hq : q.Prime) (hn : n < q) {B E : ℤ[X]}
    (hb : B.Monic) (he : E.Monic) (hf : B*E = ZF n)
    (h2 : 3*B.natDegree ≤ n) (hd : q ≤ n+B.natDegree) : False := by
  let _ : Fact q.Prime := ⟨hq⟩
  let f := Int.castRingHom (ZMod q)
  have heq : B.natDegree + E.natDegree = n := by
    rw [← natDegree_mul hb.ne_zero he.ne_zero, hf, (zf_shape _).2]
  have low (i : ℕ) (hi : i ≤ E.natDegree) : (q:ℤ)^2 ∣ (B*E).coeff i := by
    rw [hf,zf_coeff, if_pos (by omega),A]
    have h := hq.dvd_choose (show n-i < q by omega) (show n+(n-i)-(n-i) < q by omega)
      (by omega)
    exact_mod_cast dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) (n.choose (n-i)^2)
  have ht : E.natDegree+1 ≤ ((B*E).map f).natTrailingDegree := by
    apply le_natTrailingDegree ((hb.mul he).map f).ne_zero
    intro i hi
    rw [coeff_map, Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (low i (by omega)))
  rw [Polynomial.map_mul,natTrailingDegree_mul (hb.map f).ne_zero (he.map f).ne_zero] at ht
  have hb' := (B.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have he' := (E.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  let r := (B.map f).natTrailingDegree
  have hr : r < (E.map f).natTrailingDegree := by unfold r; omega
  have bl (i : ℕ) (hi : i < r) : (q:ℤ) ∣ B.coeff i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : (B.map f).coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree hi
    rwa [coeff_map] at hz
  have el (i : ℕ) (hi : i ≤ r) : (q:ℤ) ∣ E.coeff i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : (E.map f).coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_lt hr)
    rwa [coeff_map] at hz
  have bu : ¬ (q:ℤ) ∣ B.coeff r := by
    intro h
    have hz : (B.map f).coeff r = 0 := by
      rw [coeff_map,Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    exact trailingCoeff_nonzero_iff_nonzero.mpr (hb.map f).ne_zero hz
  have h := low r (by omega)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ (show (r,0) ∈ antidiagonal r by simp)] at h
  have hz : (q:ℤ)^2 ∣ B.coeff r * E.coeff 0 := by
    apply (dvd_add_left _).mp h
    apply dvd_sum
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have he := mem_antidiagonal.mp hx
    rw [pow_two]
    have hne : x.1 ≠ r := fun heq => ne (Prod.ext heq (by omega))
    exact mul_dvd_mul (bl _ (by omega)) (el _ (by omega))
  have co : q.Coprime (B.coeff r).natAbs := hq.coprime_iff_not_dvd.mpr
    (by intro ht; apply bu; exact Int.natAbs_dvd_natAbs.mp (by simpa using ht))
  have h0 : (q:ℤ)^2 ∣ E.coeff 0 := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using
      (co.pow_left 2).dvd_of_dvd_mul_left (show q^2 ∣ (B.coeff r).natAbs * (E.coeff 0).natAbs by
        simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz)
  apply central hq hn (by omega)
  rw [← hf,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,pow_succ']
  exact mul_dvd_mul (bl 0 (by unfold r; omega)) h0

end AperyCut
open Polynomial OMA.S_oeis_a005259
namespace AperyCut

theorem noRoot {p q : ℕ} (hq : 1 < q)
    (test : (List.range q).all (fun i => (run p i q p).2.1 != 0) = true) (x : ℤ)
    (he : (ZF p).eval x = 0) : False := by
  let _ : NeZero q := ⟨by omega⟩
  let i := (x : ZMod q).val
  have h : (q:ℤ) ∣ (i:ℤ) - x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [i]
  have hw := h.trans (sub_dvd_eval_sub (i:ℤ) x (ZF p))
  rw [he,sub_zero,eval_ZF] at hw
  have hz : q ∣ (F p p).eval i := by exact_mod_cast hw
  have hu := List.all_eq_true.mp test i (List.mem_range.mpr (ZMod.val_lt _))
  simp [correct p i q p hq, Nat.mod_eq_zero_of_dvd hz] at hu

end AperyCut
open Polynomial Finset
namespace ApLocal

lemma wr_euler_coeff {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (X * derivative P).coeff k = P.coeff k * (k : R) := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

lemma wr_euler_le {R : Type*} [CommRing R] {P : R[X]} {t : ℕ} (h : P.natDegree ≤ t) :
    (X * derivative P).natDegree ≤ t := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [wr_euler_coeff, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk), zero_mul]

lemma wr_dvd_der {R : Type*} [CommRing R] {P D : R[X]} {k : ℕ}
    (h : D^(k+1) ∣ P) : D^k ∣ derivative P := by
  obtain ⟨Q, rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma wr_smallunit {p k : ℕ} [Fact p.Prime] (h1 : 0 < k) (h2 : k < p) :
    IsUnit (k : ZMod (p^2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt h1 h2)

lemma wr_raise_weighted {R : Type*} [CommRing R] {k : ℕ} {D F : R[X]}
    (hm : D.Monic) (hd : IsCoprime D (derivative D))
    (hf : D^(k+1) ∣ F) (h1 : D^(k+1) ∣ derivative F) :
    D^(k+2) ∣ C ((k+1 : ℕ) : R) * F := by
  obtain ⟨Q, rfl⟩ := hf
  rw [derivative_mul, derivative_pow_succ, ← Nat.cast_succ] at h1
  have h2 := (dvd_add_left (dvd_mul_right (D^(k+1)) (derivative Q))).mp h1
  obtain ⟨P, hp⟩ := h2
  rw [pow_succ, mul_assoc (D^k), show C ((k+1 : ℕ) : R) * D^k * derivative D * Q =
    D^k * (derivative D * (C ((k+1 : ℕ) : R) * Q)) by ring] at hp
  have hx := (hm.pow k).isRegular.left hp
  have hq : D ∣ C ((k+1 : ℕ) : R) * Q := hd.dvd_of_dvd_mul_left ⟨P, hx⟩
  rw [pow_succ D (k+1), mul_left_comm (C _) (D^(k+1))]
  exact mul_dvd_mul_left _ hq

lemma wr_raise_unit {R : Type*} [CommRing R] {k : ℕ} {D F : R[X]}
    (hm : D.Monic) (hd : IsCoprime D (derivative D)) (hu : IsUnit ((k+1 : ℕ) : R))
    (hf : D^(k+1) ∣ F) (h1 : D^(k+1) ∣ derivative F) :
    D^(k+2) ∣ F := by
  have hu' := hu.map (C : R →+* R[X])
  have hc : IsCoprime (D^(k+2)) (C ((k+1 : ℕ) : R)) :=
    ⟨0, hu'.unit⁻¹.val, by rw [zero_mul, zero_add]; exact hu'.val_inv_mul⟩
  exact hc.dvd_of_dvd_mul_left (wr_raise_weighted hm hd hf h1)

lemma ovLift (P D : ℤ[X]) (p : ℕ)
    (h : D.map (Int.castRingHom (ZMod p)) ∣ P.map (Int.castRingHom (ZMod p))) :
    ∃ U V : ℤ[X], P = D*U + C (p : ℤ)*V := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective u
  have hm : (P - D*U).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hu, sub_self]
  have hv : C (p : ℤ) ∣ P - D*U := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) ((P - D*U).coeff i) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (fun R : (ZMod p)[X] => R.coeff i) hm
  obtain ⟨V,hV⟩ := hv
  exact ⟨U, V, by rw [← hV]; ring⟩

lemma ovLiftProduct (P Q D : ℤ[X]) (p : ℕ)
    (h : D.map (Int.castRingHom (ZMod p)) ∣ P.map (Int.castRingHom (ZMod p)))
    (k : D.map (Int.castRingHom (ZMod p)) ∣ Q.map (Int.castRingHom (ZMod p))) :
    D.map (Int.castRingHom (ZMod (p^2))) ∣ (P*Q).map (Int.castRingHom (ZMod (p^2))) := by
  obtain ⟨U,V,rfl⟩ := ovLift P D p h
  obtain ⟨W,Y,rfl⟩ := ovLift Q D p k
  have he : (D*U + C (p : ℤ)*V)*(D*W + C (p : ℤ)*Y) =
      D*(U*(D*W+C (p : ℤ)*Y)+C (p : ℤ)*V*W) + C ((p : ℤ)^2)*(V*Y) := by
    rw [_root_.map_pow]; ring
  have hz : (Int.castRingHom (ZMod (p^2))) ((p : ℤ)^2) = 0 := by
    change (((p : ℤ)^2 : ℤ) : ZMod (p^2)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  rw [he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul (p := C ((p : ℤ)^2)),
    Polynomial.map_C, hz, map_zero, zero_mul, add_zero]
  exact dvd_mul_right _ _

lemma gm_lift {p : ℕ} (U V : ℤ[X]) (h : IsCoprime (U.map (Int.castRingHom (ZMod p)))
    (V.map (Int.castRingHom (ZMod p)))) :
    IsCoprime (U.map (Int.castRingHom (ZMod (p^2)))) (V.map (Int.castRingHom (ZMod (p^2)))) := by
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^2))
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨R,rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective A
  obtain ⟨S,rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective B
  let T := 1 - (R*U+S*V)
  have he : T.map f = 0 := by
    change R.map f * U.map f + S.map f * V.map f = 1 at hAB
    simp only [T,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,hAB,sub_self]
  have hz : T.map g * T.map g = 0 := by
    have h0 : (0 : ℤ[X]).map f ∣ T.map f := by rw [he]; exact dvd_zero _
    have h1 := ovLiftProduct T T 0 p h0 h0
    simpa [g,Polynomial.map_mul] using h1
  refine ⟨(1+T.map g)*R.map g,(1+T.map g)*S.map g,?_⟩
  change _ * U.map g + _ * V.map g = 1
  simp only [T,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] at hz ⊢
  linear_combination -hz

lemma wr_annihilator {p : ℕ} [Fact p.Prime] {P : (ZMod (p^2))[X]}
    (h : C (p : ZMod (p^2)) * P = 0) : C (p : ZMod (p^2)) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun Q : (ZMod (p^2))[X] => Q.coeff i) h
  simp only [coeff_C_mul, coeff_zero] at he
  rw [← ZMod.natCast_zmod_val (P.coeff i), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at he
  conv_lhs at he => rw [sq]
  have hd := Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos he
  obtain ⟨v,hv⟩ := hd
  refine ⟨(v : ZMod (p^2)), ?_⟩
  rw [← Nat.cast_mul, ← hv, ZMod.natCast_zmod_val]

lemma wr_unscale {p : ℕ} [Fact p.Prime] {F G : (ZMod (p^2))[X]}
    (hm : G.Monic) (h : G ∣ C (p : ZMod (p^2)) * F) :
    G.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ∣
    F.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) := by
  let c := C (p : ZMod (p^2))
  have hz : c*c = 0 := by
    unfold c
    rw [← map_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self, map_zero]
  obtain ⟨P,hP⟩ := h
  have h0 : c * P = 0 := by
    apply hm.mul_right_eq_zero_iff.mp
    rw [mul_left_comm, ← hP]
    change c * (c * F) = 0
    rw [← mul_assoc, hz, zero_mul]
  obtain ⟨Q,hQ⟩ := wr_annihilator h0
  have h1 : c * (F - G * Q) = 0 := by
    rw [mul_sub, mul_left_comm c G]
    unfold c
    rw [hP, hQ, sub_self]
  obtain ⟨T,hT⟩ := wr_annihilator h1
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  refine ⟨Q.map f, ?_⟩
  rw [sub_eq_iff_eq_add.mp hT, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    map_natCast, ZMod.natCast_self, map_zero, zero_mul, zero_add, Polynomial.map_mul]

lemma gm_share {K : Type*} [Field K] {D U V : K[X]} (hi : Irreducible D)
    {p : ℕ} (hp : 4 ≤ p) (h : D^p ∣ U*V) (hn : ¬ D^4 ∣ U) : D^(p-3) ∣ V := by
  have aux (k : ℕ) {U : K[X]} (hk : k+1 ≤ p) (hh : D^(p-3+k) ∣ U*V)
      (hu : ¬ D^(k+1) ∣ U) : D^(p-3) ∣ V := by
    induction k generalizing U with
    | zero =>
      rw [pow_one] at hu
      exact hi.prime.pow_dvd_of_dvd_mul_left _ hu hh
    | succ k ih =>
      by_cases h : D ∣ U
      · obtain ⟨R,rfl⟩ := h
        rw [mul_assoc, ← Nat.add_assoc, pow_succ'] at hh
        apply ih (by omega) ((mul_dvd_mul_iff_left hi.ne_zero).mp hh)
        exact fun hd => hu (by rw [pow_succ']; exact mul_dvd_mul_left _ hd)
      exact (pow_dvd_pow _ (by omega : p-3 ≤ p-3+(k+1))).trans
        (hi.prime.pow_dvd_of_dvd_mul_left _ h hh)
  exact aux 3 hp (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ p)]) hn

lemma propagate {R : Type*} [CommRing R] {k : ℕ}
    (hu : ∀ i : ℕ, 0 < i → i ≤ k+3 → IsUnit (i : R))
    (F A B G E J D : R[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative (derivative F))) =
      B * derivative (derivative (derivative F)) + G * derivative (derivative F) +
        E * derivative F + J * F)
    (hf : D^(k+4) ∣ F) :
    D^(k+4) ∣ derivative F ∧ D^(k+4) ∣ derivative (derivative F) ∧
    D^(k+4) ∣ derivative (derivative (derivative F)) ∧
    D^(k+4) ∣ derivative (derivative (derivative (derivative F))) := by
  have lift (i : ℕ) (g0 : D^i ∣ F) (g1 : D^i ∣ derivative F)
      (g2 : D^i ∣ derivative (derivative F)) (g3 : D^i ∣ derivative (derivative (derivative F))) :
      D^i ∣ derivative (derivative (derivative (derivative F))) := by
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [ho]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right g3 B)
      (dvd_mul_of_dvd_right g2 G)) (dvd_mul_of_dvd_right g1 E)) (dvd_mul_of_dvd_right g0 J)
  have f1 := wr_dvd_der (k:=k+3) hf
  have f2 := wr_dvd_der (k:=k+2) f1
  have f3 := wr_dvd_der (k:=k+1) f2
  have f4 := lift (k+1) ((pow_dvd_pow D (by omega : k+1 ≤ k+4)).trans hf) ((pow_dvd_pow D (by omega : k+1 ≤ k+3)).trans f1) ((pow_dvd_pow D (by omega : k+1 ≤ k+2)).trans f2) ((pow_dvd_pow D (by omega : k+1 ≤ k+1)).trans f3)
  have f3 := wr_raise_unit (k:=k+0) hm hd (hu _ (by omega) (by omega)) f3 f4
  have f4 := lift (k+2) ((pow_dvd_pow D (by omega : k+2 ≤ k+4)).trans hf) ((pow_dvd_pow D (by omega : k+2 ≤ k+3)).trans f1) ((pow_dvd_pow D (by omega : k+2 ≤ k+2)).trans f2) ((pow_dvd_pow D (by omega : k+2 ≤ k+2)).trans f3)
  have f2 := wr_raise_unit (k:=k+1) hm hd (hu _ (by omega) (by omega)) f2 f3
  have f3 := wr_raise_unit (k:=k+1) hm hd (hu _ (by omega) (by omega)) f3 f4
  have f4 := lift (k+3) ((pow_dvd_pow D (by omega : k+3 ≤ k+4)).trans hf) ((pow_dvd_pow D (by omega : k+3 ≤ k+3)).trans f1) ((pow_dvd_pow D (by omega : k+3 ≤ k+3)).trans f2) ((pow_dvd_pow D (by omega : k+3 ≤ k+3)).trans f3)
  have f1 := wr_raise_unit (k:=k+2) hm hd (hu _ (by omega) (by omega)) f1 f2
  have f2 := wr_raise_unit (k:=k+2) hm hd (hu _ (by omega) (by omega)) f2 f3
  have f3 := wr_raise_unit (k:=k+2) hm hd (hu _ (by omega) (by omega)) f3 f4
  have f4 := lift (k+4) ((pow_dvd_pow D (by omega : k+4 ≤ k+4)).trans hf) ((pow_dvd_pow D (by omega : k+4 ≤ k+4)).trans f1) ((pow_dvd_pow D (by omega : k+4 ≤ k+4)).trans f2) ((pow_dvd_pow D (by omega : k+4 ≤ k+4)).trans f3)
  exact ⟨f1,f2,f3,f4⟩

lemma to_p {R : Type*} [CommRing R] {p : ℕ} (hp : 4 ≤ p)
    (hu : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : R))
    (F A B G E J D : R[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative (derivative F))) =
      B * derivative (derivative (derivative F)) + G * derivative (derivative F) +
        E * derivative F + J * F)
    (hf : D^4 ∣ F) : D^p ∣ F := by
  induction p,hp using Nat.le_induction with
  | base => exact hf
  | succ p hp ih =>
    have h := ih (fun i hi hi' => hu i hi (by omega))
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, p=k+4 := ⟨p-4,by omega⟩
    have hg := propagate (k:=k) (fun i hi hi' => hu i hi (by omega)) F A B G E J D hm hc hd ho h
    exact wr_raise_unit (k:=k+3) hm hd (hu _ (by omega) (by omega)) h hg.1

theorem cross {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (F A B G E J D : (ZMod (p^2))[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative (derivative F))) =
      B * derivative (derivative (derivative F)) + G * derivative (derivative F) +
        E * derivative F + J * F)
    (hf : D^4 ∣ F) :
    D.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ^ (p+4) ∣
    F.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) := by
  have h := to_p (by omega : 4 ≤ p) (fun _ => wr_smallunit) F A B G E J D hm hc hd ho hf
  have hu (i : ℕ) (hi : 0 < i) (hi' : i < p) : IsUnit ((p+i : ℕ) : ZMod (p^2)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2),
      Nat.dvd_add_right (dvd_refl p)]
    exact Nat.not_dvd_of_pos_of_lt hi hi'
  rw [← Polynomial.map_pow]
  apply wr_unscale (hm.pow _)
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, p=k+4 := ⟨p-4,by omega⟩
  obtain ⟨f1,f2,f3,f4⟩ := propagate (k:=k) (fun _ hi hi' => wr_smallunit hi (by omega : _ < k+4))
    F A B G E J D hm hc hd ho h
  have h0 := wr_raise_weighted (k:=k+3) hm hd h f1
  have h1 := wr_raise_weighted (k:=k+3) hm hd f1 f2
  have h2 := wr_raise_weighted (k:=k+3) hm hd f2 f3
  have h3 := wr_raise_weighted (k:=k+3) hm hd f3 f4
  have h0 := wr_raise_unit (k:=k+4) hm hd (hu 1 (by decide) (by omega)) h0
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h1)
  have h1 := wr_raise_unit (k:=k+4) hm hd (hu 1 (by decide) (by omega)) h1
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h2)
  have h2 := wr_raise_unit (k:=k+4) hm hd (hu 1 (by decide) (by omega)) h2
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h3)
  have h0 := wr_raise_unit (k:=k+5) hm hd (hu 2 (by decide) (by omega)) h0
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h1)
  have h1 := wr_raise_unit (k:=k+5) hm hd (hu 2 (by decide) (by omega)) h1
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h2)
  have h0 := wr_raise_unit (k:=k+6) hm hd (hu 3 (by decide) (by omega)) h0
    (by simpa only [derivative_mul,derivative_C,zero_mul,zero_add] using h1)
  exact h0
end ApLocal

open Polynomial Finset AperyCut
namespace ApLocal

lemma recA (n j : ℕ) (hj : j < n) :
    A n (n-j)*(n-j)^4 = A n (n-(j+1))*(j+1)^2*(2*n-j)^2 := by
  let k := n-(j+1)
  have he : n-j=k+1 := by unfold k; omega
  have he' : j+1=n-k := by unfold k; omega
  have he'' : 2*n-j = n+k+1 := by unfold k; omega
  change A n (n-j)*(n-j)^4 = A n k*(j+1)^2*(2*n-j)^2
  rw [he,he',he'']
  unfold A
  calc
    _ = (n.choose (k+1)*(k+1))^2 * ((n+(k+1)).choose (k+1)*(k+1))^2 := by ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq, ← Nat.add_assoc n k 1, ← Nat.add_one_mul_choose_eq]
      ring

set_option maxHeartbeats 2400000 in
lemma ode (n m : ℕ) :
    let F := (ZF n).map (Int.castRingHom (ZMod m))
    ∃ B G E J : (ZMod m)[X], (X-C 1)*X^4 * derivative (derivative (derivative (derivative F))) =
      B * derivative (derivative (derivative F)) + G * derivative (derivative F) +
        E * derivative F + J * F := by
  intro F
  let T (P : (ZMod m)[X]) := X * derivative P
  let N := C (n : ZMod m)
  let W := C (2*(n : ZMod m)+1)
  have he (P : (ZMod m)[X]) (k : ℕ) : (T P).coeff k = P.coeff k * (k : ZMod m) := wr_euler_coeff P k
  have eqn : X * (N^4 * F - C 4 * N^3 * T F + C 6 * N^2 * T (T F) -
        C 4 * N * T (T (T F)) + T (T (T (T F)))) =
      W^2 * T (T F) - C 2 * W * T (T (T F)) + T (T (T (T F))) := by
    have hf (j : ℕ) : F.coeff j = if j ≤ n then (A n (n-j) : ZMod m) else 0 := by
      simp only [F,coeff_map,zf_coeff]; split <;> simp
    simp only [N,W,← map_pow,← map_mul]
    ext k
    cases k with
    | zero => simp [coeff_sub, he]
    | succ j =>
      simp only [coeff_X_mul, coeff_C_mul, coeff_sub, coeff_add, he, hf]
      by_cases hj : j < n
      · rw [if_pos hj.le, if_pos (show j+1 ≤ n from hj)]
        have hr := congrArg (Nat.cast : ℕ → ZMod m) (recA n j hj)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          Nat.cast_sub hj.le, Nat.cast_sub (show j ≤ 2*n by omega)] at hr
        simp only [Nat.cast_add,Nat.cast_one]
        linear_combination hr
      · rw [if_neg (by omega : ¬ j+1 ≤ n)]
        by_cases h : j = n
        · subst j; ring
        rw [if_neg (by omega : ¬ j ≤ n)]
        ring
  let L : (ZMod m)[X] := X-1
  let M := 2*W-4*N*X
  let U := 6*N^2*X-W^2
  refine ⟨-(6*L+M)*X^3, -(7*L+3*M+U)*X^2, -(L+M+U-4*N^3*X)*X, -N^4*X, ?_⟩
  simp only [T, derivative_mul, derivative_X, one_mul, map_add, map_ofNat] at eqn
  simp only [L,M,U,map_one]
  linear_combination eqn

lemma gm_sun (F : ℕ → ℤ[X]) (hf : F = ZF) (n : ℕ) :
    (F n).Monic ∧ (F n).natDegree = n ∧
    ∀ m : ℕ, let P := (F n).map (Int.castRingHom (ZMod m))
             ∃ B G E J : (ZMod m)[X], (X-C 1)*X^4 * derivative (derivative (derivative (derivative P))) =
               B * derivative (derivative (derivative P)) + G * derivative (derivative P) +
               E * derivative P + J * P := by
  subst F
  exact ⟨(zf_shape n).1,(zf_shape n).2,ode n⟩
end ApLocal

open Polynomial Finset AperyCut
namespace ApLocal
lemma gl_choose {p t j : ℕ} [Fact p.Prime] (b i : ℕ) (ht : t < p) (hj : j < p) :
    ((b*p+t).choose (i*p+j) : ZMod p) = (b.choose i : ZMod p) * (t.choose j : ZMod p) := by
  have hp : 0 < p := by omega
  rw [mul_comm (b.choose i : ZMod p), ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans
  rw [add_comm (b*p), add_comm (i*p), Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hp, Nat.add_mul_div_right _ _ hp, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hj, zero_add, zero_add]

lemma gl_side {p t j : ℕ} [Fact p.Prime] (b i : ℕ) (ht : t < p) (hj : j < p) :
    (((b*p+t)+(i*p+j)).choose (i*p+j) : ZMod p) = ((b+i).choose i : ZMod p) * ((t+j).choose j : ZMod p) := by
  have hp : 0 < p := by omega
  have e (a b : ℕ) :
      (a.choose b : ZMod p) = ((a % p).choose (b % p) : ZMod p) * ((a / p).choose (b / p) : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [show b*p+t+(i*p+j) = (b+i)*p+(t+j) by ring]
  rw [e ((b+i)*p+(t+j)) (i*p+j), e (t+j) j,
      add_comm ((b+i)*p) (t+j), add_comm (i*p) j,
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hp, Nat.add_mul_div_right _ _ hp,
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, zero_add]
  by_cases h : (t+j) < p
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_comm]
  · have hm : (t+j) % p < j := by
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ (t+j)), Nat.mod_eq_of_lt (by omega : (t+j)-p < p)]
      omega
    simp [Nat.choose_eq_zero_of_lt hm]

lemma gl_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (b p : ℕ) :
    ∑ j ∈ range (b*p), f j = ∑ i ∈ range b, ∑ j ∈ range p, f (i*p+j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

set_option maxHeartbeats 800000 in
theorem gl_lucas (p b t : ℕ) (hp : p.Prime) (ht : t < p) (F : ℕ → ℤ[X])
    (hf : F = ZF) :
    (F (b*p+t)).map (Int.castRingHom (ZMod p)) =
    (F b).map (Int.castRingHom (ZMod p)) ^ p * (F t).map (Int.castRingHom (ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n j : ℕ) := C ((n.choose j : ZMod p)^2 * ((n+(n-j)).choose (n-j) : ZMod p)^2) * X^j
  have expr (n k : ℕ) (hk : n < k) :
      (F n).map (Int.castRingHom (ZMod p)) = ∑ j ∈ range k, f n j := by
    rw [hf,show ZF n = ∑ j ∈ range (n+1), C ((A n (n-j)):ℤ)*X^j by
      ext i; rw [zf_coeff];simp [finsetSum_coeff,mem_range]]
    unfold A
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Int.coe_castRingHom, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_pow]
    trans ∑ j ∈ range (n+1), f n j
    · apply sum_congr rfl
      intro j hj
      simp only [f, Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj))]
    apply sum_subset (range_mono (by omega : n+1 ≤ k))
    intro j _ hj
    rw [mem_range] at hj
    simp [f, Nat.choose_eq_zero_of_lt (by omega : n < j)]
  rw [expr (b*p+t) ((b+1)*p) (by rw [add_mul, one_mul]; omega), gl_blocks,
    expr b (b+1) (by omega), expr t p ht, sum_pow_char, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  unfold f
  rw [gl_choose b i ht hj]
  by_cases hjt : j ≤ t
  · have hsub : b*p+t-(i*p+j) = (b-i)*p+(t-j) := by
      rw [Nat.sub_mul]
      have hle : i*p ≤ b*p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [hsub, gl_side b _ ht (by omega : t-j < p), mul_pow (C _) (X^i) p,
      ← map_pow, ZMod.pow_card, ← pow_mul, pow_add]
    simp only [map_mul, map_pow]
    ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : t < j)]

theorem partition_powers {K : Type*} [Field K] (P Q : K[X]) (k : ℕ)
    (B : K[X]) (hm : B.Monic) (hs : B.Separable)
    (hh : ∀ D : K[X], D.Monic → Irreducible D → D ∣ B → D^k ∣ P ∨ D^k ∣ Q) :
    ∃ U V : K[X], U.Monic ∧ V.Monic ∧ B = U*V ∧ U^k ∣ P ∧ V^k ∣ Q := by
  induction n_1 : B.natDegree using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hz : n = 0
    · have h1 := hm.natDegree_eq_zero.mp (n_1.trans hz)
      exact ⟨1,1,monic_one,monic_one,by simp [h1],by simp,by simp⟩
    obtain ⟨D,hD,hi,T,rfl⟩ := exists_monic_irreducible_factor B
      (not_isUnit_of_natDegree_pos B (by omega))
    have hT := Monic.of_mul_monic_left hD hm
    have dD := hD.natDegree_pos_of_not_isUnit hi.not_isUnit
    rw [hD.natDegree_mul hT] at n_1
    have hdt := hs.isCoprime
    obtain ⟨U,V,hu,hv,he,hp,hq⟩ := ih T.natDegree (by omega) T hT hs.of_mul_right
      (fun Z hz' hi' hZ => hh Z hz' hi' (hZ.trans (dvd_mul_left _ _))) rfl
    rw [he] at hdt
    rcases hh D hD hi (dvd_mul_right _ _) with h | h
    · refine ⟨D*U,V,hD.mul hu,hv,by rw [he,mul_assoc],?_,hq⟩
      rw [mul_pow]
      exact hdt.of_mul_right_left.pow.mul_dvd h hp
    · refine ⟨U,D*V,hu,hD.mul hv,by rw [he,mul_left_comm],hp,?_⟩
      rw [mul_pow]
      exact hdt.of_mul_right_right.pow.mul_dvd h hq

theorem no_overlap (F : ℕ → ℤ[X]) (hf : F = ZF)
    (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hs : ((F b).map (Int.castRingHom (ZMod p))).Separable)
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 1)*X^4))
    (P Q : ℤ[X]) (he : F (b*p+t) = P*Q)
    (D : (ZMod p)[X]) (hm : D.Monic) (hi : Irreducible D)
    (hd : D ∣ (F b).map (Int.castRingHom (ZMod p)))
    (hP : D^4 ∣ P.map (Int.castRingHom (ZMod p)))
    (hQ : D^4 ∣ Q.map (Int.castRingHom (ZMod p))) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^2))
  obtain ⟨L,hL,_,hLm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f := f) ZMod.intCast_surjective D) hm
  have h3 : (L.map g)^4 ∣ (F (b*p+t)).map g := by
    rw [← Polynomial.map_pow,he]
    apply ovLiftProduct P Q (L^4) p
    · rw [Polynomial.map_pow]; exact hL.symm ▸ hP
    · rw [Polynomial.map_pow]; exact hL.symm ▸ hQ
  obtain ⟨T,hT⟩ := hd
  rw [hT] at hc hs
  have hdc : IsCoprime D ((X-C 1)*X^4) := hc.of_mul_left_left
  have hds : IsCoprime D (derivative D) := hs.of_mul_left
  have hd' : IsCoprime (L.map g) (derivative (L.map g)) := by
    rw [derivative_map]
    apply gm_lift (p := p)
    rw [← derivative_map]
    change IsCoprime (L.map f) (derivative (L.map f))
    rw [hL]
    exact hds
  have hc' : IsCoprime (L.map g) ((X-C 1)*X^4) := by
    have hdc' : IsCoprime (L.map f) (((X-C 1)*X^4 : ℤ[X]).map f) := by
      rw [hL]
      simpa [map_ofNat] using hdc
    simpa [g,map_ofNat] using gm_lift (p := p) L ((X-C 1)*X^4) hdc'
  obtain ⟨_,_,on'⟩ := gm_sun F hf (b*p+t)
  obtain ⟨A,B,G,E,H⟩ := on' (p^2)
  have hw := cross ho _ _ A B G E _ (hLm.map g) hc' hd' H h3
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have red (R : ℤ[X]) : (R.map g).map π = R.map f := by
    rw [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  change ((L.map g).map π) ^ (p+4) ∣ ((F (b*p+t)).map g).map π at hw
  rw [red,red,hL,pow_add] at hw
  have hLucas := gl_lucas p b t hp ht F hf
  change (F (b*p+t)).map f = ((F b).map f)^p * (F t).map f at hLucas
  rw [hLucas,hT,mul_pow,mul_assoc] at hw
  have hft := (mul_dvd_mul_iff_left (pow_ne_zero p hm.ne_zero)).mp hw
  have hft' : D^4 ∣ (F t).map f := hs.isCoprime.pow.dvd_of_dvd_mul_left hft
  obtain ⟨mt,dt,ot⟩ := gm_sun F hf t
  obtain ⟨A',B',G',E',H'⟩ := ot p
  have hu (i : ℕ) (h : 0 < i) (h' : i < p) : IsUnit (i : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h h')).symm
  have htp := to_p (by omega : 4 ≤ p) hu _ _ A' B' G' E' _ hm hdc hds H' hft'
  have hdeg := natDegree_le_of_dvd htp (mt.map f).ne_zero
  have hb := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  rw [natDegree_pow,mt.natDegree_map,dt] at hdeg
  exact ht.not_ge (le_trans (Nat.le_mul_of_pos_right _ hb) hdeg)

theorem allocation (F : ℕ → ℤ[X]) (hf : F = ZF)
    (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hs : ((F b).map (Int.castRingHom (ZMod p))).Separable)
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 1)*X^4))
    (P Q : ℤ[X]) (he : F (b*p+t) = P*Q) :
    ∃ U V : (ZMod p)[X], U.Monic ∧ V.Monic ∧ IsCoprime U V ∧
      (F b).map (Int.castRingHom (ZMod p)) = U*V ∧
      U^(p-3) ∣ P.map (Int.castRingHom (ZMod p)) ∧
      V^(p-3) ∣ Q.map (Int.castRingHom (ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hL := gl_lucas p b t hp ht F hf
  rw [he, Polynomial.map_mul] at hL
  have hh (D : (ZMod p)[X]) (hm : D.Monic) (hi : Irreducible D)
      (hd : D ∣ (F b).map f) : D^(p-3) ∣ P.map f ∨ D^(p-3) ∣ Q.map f := by
    have H : D^p ∣ P.map f * Q.map f := by
      rw [hL]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
    by_cases h3 : D^4 ∣ P.map f
    · rw [mul_comm] at H
      exact Or.inl (gm_share hi (by omega) H
        (no_overlap F hf p b t hp ho ht hs hc P Q he D hm hi hd h3))
    exact Or.inr (gm_share hi (by omega) H h3)
  obtain ⟨U,V,hu,hv,heq,h1,h2⟩ := partition_powers (P.map f) (Q.map f) (p-3)
    ((F b).map f) ((gm_sun F hf b).1.map f) hs hh
  rw [heq] at hs
  exact ⟨U,V,hu,hv,hs.isCoprime,heq,h1,h2⟩

/-- Each factor selects a monic divisor of the upper block. Its degree j
determines a short interval for the original degree, without a splitting-field
extension or any irreducibility hypothesis on the upper block. -/
theorem degree_window (F : ℕ → ℤ[X]) (hf : F = ZF)
    (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hs : ((F b).map (Int.castRingHom (ZMod p))).Separable)
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 1)*X^4))
    (P : ℤ[X]) (hm : P.Monic) (hd : P ∣ F (b*p+t)) :
    ∃ U : (ZMod p)[X], U.Monic ∧ U ∣ (F b).map (Int.castRingHom (ZMod p)) ∧
      U.natDegree ≤ b ∧ U.natDegree*(p-3) ≤ P.natDegree ∧
      P.natDegree ≤ U.natDegree*(p-3)+t+3*b := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  obtain ⟨Q,hq⟩ := hd
  obtain ⟨mn,dn,_⟩ := gm_sun F hf (b*p+t)
  obtain ⟨mb,db,_⟩ := gm_sun F hf b
  rw [hq] at mn dn
  have mq := Monic.of_mul_monic_left hm mn
  rw [hm.natDegree_mul mq] at dn
  obtain ⟨U,V,hu,hv,_,he,h1,h2⟩ := allocation F hf p b t hp ho ht hs hc P Q hq
  have hUV : U.natDegree+V.natDegree = b := by
    rw [← hu.natDegree_mul hv, ← he, mb.natDegree_map, db]
  have hP := natDegree_le_of_dvd h1 (hm.map f).ne_zero
  have hQ := natDegree_le_of_dvd h2 (mq.map f).ne_zero
  rw [natDegree_pow,hm.natDegree_map,mul_comm] at hP
  rw [natDegree_pow,mq.natDegree_map,mul_comm] at hQ
  have hsum : U.natDegree*(p-3) + V.natDegree*(p-3) + 3*b = b*p := by
    rw [← add_mul, hUV, mul_comm 3 b, ← mul_add, Nat.sub_add_cancel (by omega)]
  exact ⟨U,hu,⟨V,he⟩,by omega,hP,by omega⟩

theorem small (F : ℕ → ℤ[X]) (hf : F = ZF)
    (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hs : ((F b).map (Int.castRingHom (ZMod p))).Separable)
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 1)*X^4))
    (P : ℤ[X]) (hm : P.Monic) (hd : P ∣ F (b*p+t))
    (hsmall : P.natDegree < p-3) : P.natDegree ≤ t+3*b := by
  obtain ⟨U,_,_,_,h1,h2⟩ := degree_window F hf p b t hp ho ht hs hc P hm hd
  have h0 : U.natDegree = 0 := by
    by_contra! h
    have := Nat.le_mul_of_pos_left (p-3) (Nat.pos_of_ne_zero h)
    omega
  simpa [h0] using h2

end ApLocal

open Polynomial Finset AperyCut
namespace ApReal

noncomputable def points (P : ℝ[X]) := P.roots.toFinset

lemma many (P : ℝ[X]) (n : ℕ) (T : Finset ℝ) (hne : derivative^[n] P ≠ 0)
    (ht : ∀ x ∈ T, (X-C x)^n ∣ P) (k : ℕ) (hk : k ≤ n) :
    (points P \ T).card + k*T.card ≤ (points (derivative^[k] P) \ T).card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let Q := derivative^[k] P
    have hQ : Q ≠ 0 := by
      intro he
      apply hne
      rw [← Nat.sub_add_cancel (by omega : k ≤ n),Function.iterate_add_apply,show derivative^[k] P = 0 from he,
        iterate_derivative_zero]
    have sub : T ⊆ points Q := by
      intro x hx
      have dvd (i : ℕ) (hi : i ≤ k) : (X-C x)^(n-i) ∣ derivative^[i] P := by
        induction i with
        | zero => simpa using ht x hx
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          apply ApLocal.wr_dvd_der
          rw [show n-(i+1)+1=n-i by omega]
          exact ih (by omega)
      have hd := (dvd_pow_self (X-C x) (by omega : n-k ≠ 0)).trans (dvd k le_rfl)
      exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (dvd_iff_isRoot.mp hd))
    have hr : (points Q).card ≤ (points (derivative Q) \ points Q).card + 1 :=
      Q.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
    have hle : (points (derivative Q) \ points Q).card ≤ (points (derivative Q) \ T).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)
    have hcard := card_sdiff_add_card_eq_card sub
    have h := ih (by omega)
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    change (points P \ T).card + _ ≤ (points (derivative Q) \ T).card + _
    change (points P \ T).card + _ ≤ (points Q \ T).card + _ at h
    omega

noncomputable def row (n j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), C ((n.choose k : ℝ)^2 * ((n+k).choose k : ℝ)^j) * X^k

lemma row_coeff (n j k : ℕ) : (row n j).coeff k =
    (n.choose k : ℝ)^2 * ((n+k).choose k : ℝ)^j := by
  simp only [row,finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases h : k ≤ n
  · simp [mem_range,h]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),mem_range, h]

lemma row_zero (n j : ℕ) : (row n j).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,row_coeff]
  simp

lemma row_ne (n j : ℕ) : row n j ≠ 0 := by
  intro h
  have := row_zero n j
  simp [h] at this

lemma row_step (n j : ℕ) :
    derivative^[n] (X^n * row n j) = C (n.factorial:ℝ) * row n (j+1) := by
  ext i
  rw [coeff_iterate_derivative,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,
    coeff_C_mul,row_coeff,row_coeff,Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul,Nat.cast_mul]
  have he := Nat.choose_symm (show i ≤ i+n by omega)
  rw [show i+n-i=n by omega] at he
  rw [he,add_comm i n]
  ring

lemma row_raise (n j : ℕ) (h : n ≤ (points (row n j)).card) :
    n ≤ (points (row n (j+1))).card := by
  let P := X^n * row n j
  have hp : P ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (row_ne _ _)
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hd : derivative^[n] P ≠ 0 := by
    unfold P
    rw [row_step]
    exact mul_ne_zero (by simp [Nat.factorial_ne_zero]) (row_ne _ _)
  have hh := many P n {0} hd (by intro x hx; simp at hx; simp [hx,P]) n le_rfl
  have sub : points (row n j) ⊆ points P \ {0} := by
    intro x hx
    have he := (mem_roots (row_ne _ _)).mp (Multiset.mem_toFinset.mp hx)
    refine mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ?_),?_⟩
    · simp [IsRoot,P,show eval x (row n j)=0 from he]
    · simp only [mem_singleton]
      intro h0
      subst x
      simp [IsRoot,row_zero] at he
  have sub' : points (derivative^[n] P) \ {0} ⊆ points (row n (j+1)) := by
    intro x hx
    have he := (mem_roots hd).mp (Multiset.mem_toFinset.mp (mem_sdiff.mp hx).1)
    exact Multiset.mem_toFinset.mpr ((mem_roots (row_ne _ _)).mpr (by
      simpa [IsRoot,P,row_step,hn] using he))
  simp only [card_singleton,mul_one] at hh
  have := card_le_card sub
  have := card_le_card sub'
  omega

end ApReal

open Polynomial Finset AperyCut
namespace ApReal

noncomputable def L (n : ℕ) : ℝ[X] := derivative^[n] (X^n * (X+C 1)^n : ℝ[X])

set_option maxHeartbeats 800000 in
lemma leg (n : ℕ) (x : ℝ) (hx : x+1 ≠ 0) :
    (L n).eval x = (n.factorial:ℝ)*(x+1)^n * (row n 0).eval (x/(x+1)) := by
  rw [L, iterate_derivative_mul, row,eval_finsetSum,eval_finsetSum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : n.descFactorial (n-k) * n.descFactorial k = n.factorial * n.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose n (n-k),Nat.choose_symm h]
    rw [mul_right_comm, Nat.factorial_mul_descFactorial h]
  rw [iterate_derivative_X_pow_eq_C_mul,iterate_derivative_X_add_pow,Nat.sub_sub_self h]
  simp only [nsmul_eq_mul, eval_mul,eval_pow,eval_X,eval_C,eval_add,eval_natCast,pow_zero,mul_one]
  have hw : (x+1)^n*(x/(x+1))^k = x^k * (x+1)^(n-k) := by
    rw [div_pow,show (x+1)^n = (x+1)^(n-k)*(x+1)^k by rw [← pow_add,Nat.sub_add_cancel h]]
    field_simp
  have ht := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  calc
    _ = ((n.descFactorial (n-k):ℝ)*n.descFactorial k) * n.choose k *
          (x^k * (x+1)^(n-k)) := by ring
    _ = _ := by rw [ht,← hw]; ring

lemma row_start (n : ℕ) : n ≤ (points (row n 0)).card := by
  let T : Finset ℝ := {0,-1}
  let P := (X^n * (X+C 1)^n : ℝ[X])
  have hn : L n ≠ 0 := by
    intro hz
    have hh := leg n 0 (by norm_num)
    simp [hz,row_zero] at hh
    exact n.factorial_ne_zero (by exact_mod_cast hh.symm)
  have ht (x : ℝ) (hx : x ∈ T) : (X-C x)^n ∣ P := by
    simp [T] at hx
    rcases hx with rfl|rfl <;> simp [P,sub_eq_add_neg]
  have h := many P n T hn ht n le_rfl
  rw [show T.card=2 by simp [T]] at h
  let S := points (L n) \ T
  have hs : n ≤ S.card := by
    change _ + n*2 ≤ S.card + n at h
    omega
  have hu {x : ℝ} (hx : x ∈ S) : x+1 ≠ 0 := by
    have h' := (mem_sdiff.mp hx).2
    simp [T] at h'
    exact fun h0 => h'.2 (by linarith)
  refine hs.trans (Finset.card_le_card_of_injOn (fun x : ℝ => x/(x+1)) ?_ ?_)
  · intro x hx
    have he := (mem_roots hn).mp (Multiset.mem_toFinset.mp (mem_sdiff.mp hx).1)
    change (L n).eval x = 0 at he
    rw [leg n x (hu hx)] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots (row_ne _ _)).mpr
      ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by exact_mod_cast n.factorial_ne_zero)
        (pow_ne_zero _ (hu hx)))))
  · intro x hx y hy he
    have h' := (div_eq_div_iff (hu hx) (hu hy)).mp he
    linarith

lemma sep (n : ℕ) : ((ZF n).map (algebraMap ℤ ℝ)).Separable := by
  let P := (ZF n).map (algebraMap ℤ ℝ)
  have hp : P ≠ 0 := ((zf_shape _).1.map _).ne_zero
  have hd : P.natDegree = n := ((zf_shape _).1.natDegree_map _).trans (zf_shape _).2
  have h2 := row_raise n 1 (row_raise n 0 (row_start n))
  have hc : n ≤ P.roots.toFinset.card := by
    refine h2.trans (Finset.card_le_card_of_injOn (fun x : ℝ => x⁻¹) ?_ (fun _ _ _ _ he => inv_injective he))
    intro x hx
    have he := (mem_roots (row_ne _ _)).mp (Multiset.mem_toFinset.mp hx)
    change eval x (row n 2) = 0 at he
    have hx0 : x ≠ 0 := by intro h; rw [h,row_zero] at he; exact one_ne_zero he
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    change P.eval x⁻¹ = 0
    rw [← mul_eq_zero_iff_left (pow_ne_zero n hx0),← he]
    simp only [P,ZF,F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,row, Finset.mul_sum,eval_mul,
      eval_C,eval_pow,eval_X,A]
    apply sum_congr rfl
    intro i hi
    have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hpow : x^n * (x⁻¹)^(n-i) = x^i := by
      rw [inv_pow,show x^n = x^i*x^(n-i) by rw [← pow_add,Nat.add_sub_of_le h]]
      field_simp
    rw [mul_left_comm,hpow]
    simp
  have hi := P.roots.toFinset_card_le
  have hj := P.card_roots'
  exact (nodup_roots_iff_of_splits hp (splits_iff_card_roots.mpr (by omega))).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega))
end ApReal

open Polynomial Finset AperyCut ApLocal
namespace ApBound

def Good (b p : ℕ) : Prop :=
  let Z := (ZF b).map (Int.castRingHom (ZMod p))
  Z.Separable ∧ IsCoprime Z ((X-C 1)*X^4)

def absHom : ℤ →* ℕ := ⟨⟨Int.natAbs, Int.natAbs_one⟩,Int.natAbs_mul⟩

lemma detBound {d H : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ i j, (M i j).natAbs ≤ H) :
    M.det.natAbs ≤ d.factorial * H^d := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), H^d := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change absHom (∏ i, M (σ i) i) ≤ H^d
      rw [map_prod]
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod' (s := univ) (f := fun i => absHom (M (σ i) i))
         (g := fun _ => H) (fun i _ => h _ _))
    _ = _ := by simp [Fintype.card_perm]

lemma resultantBound {B : ℕ} {A D : ℤ[X]} (ha : A.natDegree ≤ B)
    (hd : D.natDegree ≤ B)
    (hc : ∀ i, (A.coeff i).natAbs ≤ 2^(7*B))
    (he : ∀ i, (D.coeff i).natAbs ≤ 2^(7*B)) :
    (A.resultant D).natAbs ≤ 2^(18*B^2) := by
  let d := A.natDegree + D.natDegree
  have hh : d ≤ 2*B := by unfold d; omega
  have hs : ∀ i j, ((A.sylvester D A.natDegree D.natDegree) i j).natAbs ≤ 2^(7*B) := by
    intro i j
    induction j using Fin.addCases <;> simp only [sylvester,Matrix.of_apply,
      Fin.addCases_left,Fin.addCases_right]
    · split
      · exact he _
      simp
    · split
      · exact hc _
      simp
  have h2 : d ≤ 2^(2*B) := hh.trans (Nat.lt_two_pow_self.le)
  calc
    _ ≤ d.factorial * (2^(7*B))^d := detBound _ hs
    _ ≤ (2^(2*B))^d * (2^(7*B))^d :=
      Nat.mul_le_mul_right _ (d.factorial_le_pow.trans (Nat.pow_le_pow_left h2 d))
    _ ≤ 2^(18*B^2) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left B hh])

lemma revBound {b B : ℕ} (hb : b ≤ B) (i : ℕ) :
    ((ZF b).coeff i).natAbs ≤ 2^(6*B) := by
  rw [zf_coeff]
  split
  · rw [Int.natAbs_natCast,A]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.choose_le_two_pow b (b-i)) 2)
      (Nat.pow_le_pow_left (Nat.choose_le_two_pow (b+(b-i)) (b-i)) 2)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp

lemma derivBound {b B : ℕ} (hb : b ≤ B) (i : ℕ) :
    ((derivative (ZF b)).coeff i).natAbs ≤ 2^(7*B) := by
  rw [coeff_derivative]
  by_cases hh : i+1 ≤ b
  · rw [Int.natAbs_mul, ← Nat.cast_add_one, Int.natAbs_natCast]
    have hi : i+1 ≤ 2^B := (hh.trans hb).trans Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul (revBound hb (i+1)) hi).trans ?_
    rw [← pow_add, show 6*B+B = 7*B by omega]
  have hn := (gm_sun ZF rfl b).2.1
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (ZF b).natDegree < i+1),zero_mul]
  simp

lemma linearBound {B : ℕ} (hb : 2 ≤ B) {x : ℤ} (hx : x.natAbs ≤ 4) (i : ℕ) :
    (((X-C x : ℤ[X])).coeff i).natAbs ≤ 2^(7*B) := by
  have ht : 4 ≤ 2^(7*B) := by
    exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ 7*B)
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs <;> simp_all <;> omega

lemma coprimeResultant (A D : ℤ[X]) (ha : A.Monic)
    (p : ℕ) (hp : p.Prime) (hr : ¬ p ∣ (A.resultant D).natAbs) :
    IsCoprime (A.map (Int.castRingHom (ZMod p))) (D.map (Int.castRingHom (ZMod p))) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hn : f (A.resultant D) ≠ 0 := fun he =>
    hr (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
  apply (isUnit_resultant_iff_isCoprime (ha.map f)).mp
  have hd : (D.map f).natDegree ≤ D.natDegree := natDegree_map_le
  have he : (A.map f).resultant (D.map f) = f (A.resultant D) := by
    rw [← resultant_map_map, ← ha.natDegree_map f]
    conv_rhs =>
      arg 4
      rw [← Nat.add_sub_cancel' hd]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree,
      (ha.map f).leadingCoeff,one_pow,one_mul]
  rw [he]
  exact hn.isUnit

noncomputable def exceptional (b : ℕ) : ℕ :=
  ((ZF b).resultant (derivative (ZF b))).natAbs *
  ((ZF b).resultant (X-C 0)).natAbs *
  ((ZF b).resultant (X-C 1)).natAbs

set_option maxHeartbeats 1300000 in
lemma exceptional_pos (sep : ∀ b, ((ZF b).map (algebraMap ℤ ℝ)).Separable) (b : ℕ) : 0 < exceptional b := by
  let f := algebraMap ℤ ℝ
  have hm := (gm_sun ZF rfl b).1
  have hr : (ZF b).resultant (derivative (ZF b)) ≠ 0 := by
    have H := (isUnit_resultant_iff_isCoprime (hm.map f)).mpr
      (show IsCoprime ((ZF b).map f) (derivative ((ZF b).map f)) from
        sep b)
    rw [derivative_map, natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℝ) by exact Int.cast_injective (α:=ℝ)),
      natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℝ) by exact Int.cast_injective (α:=ℝ)), resultant_map_map] at H
    intro he
    exact H.ne_zero (by rw [he, map_zero])
  have hr' (x : ℤ) (hx : 0 ≤ x) : (ZF b).resultant (X-C x) ≠ 0 := by
    rw [natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl]
    apply mul_ne_zero (by simp)
    apply ne_of_gt
    unfold ZF F
    rw [Polynomial.map_sum,eval_finsetSum]
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_mul,eval_C,eval_pow,eval_X,
      Nat.coe_castRingHom]
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨b, by simp, ?_⟩
    simp [A, Nat.choose_pos (show b ≤ b+b by omega)]
  exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hr) (Int.natAbs_pos.mpr (hr' 0 le_rfl)))
    (Int.natAbs_pos.mpr (hr' 1 (by norm_num)))

lemma exceptional_le {b B : ℕ} (hB : 2 ≤ B) (hb : b ≤ B) :
    exceptional b ≤ 2^(54*B^2) := by
  have hd : (ZF b).natDegree ≤ B := (gm_sun ZF rfl b).2.1.le.trans hb
  have hc (i : ℕ) : ((ZF b).coeff i).natAbs ≤ 2^(7*B) :=
    (revBound hb i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hr := resultantBound hd ((natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans hd))
    hc (derivBound hb)
  have hr' (x : ℤ) (hx : x.natAbs ≤ 4) :=
    resultantBound hd (by rw [natDegree_X_sub_C]; omega : (X-C x : ℤ[X]).natDegree ≤ B)
      hc (linearBound hB hx)
  refine (Nat.mul_le_mul (Nat.mul_le_mul hr (hr' 0 (by decide))) (hr' 1 (by decide))).trans ?_
  rw [← pow_add, ← pow_add, show 18*B^2+18*B^2+18*B^2 = 54*B^2 by ring]

lemma exceptional_dvd (b p : ℕ) (hp : p.Prime) (h : ¬ Good b p) :
    p ∣ exceptional b := by
  by_contra hn
  apply h
  have hm := (gm_sun ZF rfl b).1
  have h0 := coprimeResultant (ZF b) (X-C 0) hm p hp
    (fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have h4 := coprimeResultant (ZF b) (X-C 1) hm p hp
    (fun h => hn (dvd_mul_of_dvd_right h _))
  simp at h0
  simp at h4
  refine ⟨?_,h4.mul_right (IsCoprime.pow_right h0)⟩
  unfold Polynomial.Separable
  rw [derivative_map]
  exact coprimeResultant (ZF b) (derivative (ZF b)) hm p hp
    (fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))

/-- A single positive integer of controlled size accounts for all primes at which
one of the first B reciprocal polynomials fails either local condition. -/
theorem bad (sep : ∀ b, ((ZF b).map (algebraMap ℤ ℝ)).Separable) (B : ℕ) (hb : 2 ≤ B) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2^(1000*B^3) ∧
      ∀ p b : ℕ, p.Prime → b ≤ B → ¬ Good b p → p ∣ T := by
  refine ⟨∏ b ∈ range (B+1), exceptional b, Finset.prod_pos (fun i _ => exceptional_pos sep i), ?_, ?_⟩
  · calc
      _ ≤ ∏ _b ∈ range (B+1), 2^(54*B^2) :=
        Finset.prod_le_prod' (fun i hi => exceptional_le hb (by simp at hi; omega))
      _ ≤ 2^(1000*B^3) := by
        rw [prod_const,card_range,← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.mul_le_mul_left (B^2) hb]
  intro p b hp hle h
  exact (exceptional_dvd b p hp h).trans (Finset.dvd_prod_of_mem _ (mem_range.mpr (by omega)))

end ApBound

open Polynomial Finset AperyCut ApBound
namespace ApCount
/- Adapted from the composite scout's binomial selection argument for GearoidDC.
   The prime factor estimates follow the Erdős proof in Mathlib's
   NumberTheory/Bertrand.lean by Patrick Stevens and Bolton Bailey, Apache 2.0. -/
theorem mod_lt_of_dvd_choose {n k p : ℕ} (hp : p.Prime) (hk : k < p)
    (hd : p ∣ n.choose k) : n % p < k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at hl
  have hm := Nat.modEq_zero_iff_dvd.mp (hl.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  by_contra! h
  exact (hp.factorization_pos_of_dvd (Nat.choose_ne_zero h) hm).ne'
    (Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt n hp.pos))

/-- Every prime divisor above k is charged to T. Multiplicities at most
sqrt n are charged entirely to the first factor, even for primes above k. -/
theorem upper (n k T : ℕ) (hn : 0 < n) (hk : k ≤ n/2) (ht : 0 < T)
    (h : ∀ p : ℕ, p.Prime → k < p → p ∣ n.choose k → p ∣ T) :
    n.choose k ≤ n^(Nat.sqrt n) * 4^(min k (n/3)) * T := by
  let S := (n.choose k).primeFactors
  let L := S.filter (fun p => ¬ p ≤ Nat.sqrt n)
  let f := fun p : ℕ => p ^ (n.choose k).factorization p
  have small : ∏ p ∈ S.filter (· ≤ Nat.sqrt n), f p ≤ n ^ Nat.sqrt n := by
    refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le hn : f p ≤ n)).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ hn
    have hc : (Icc 1 (Nat.sqrt n)).card = Nat.sqrt n := by simp
    refine (card_le_card fun p hp => ?_).trans hc.le
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hs).one_lt.le, he⟩
  have large : ∏ p ∈ L, f p ≤ ∏ p ∈ L, p := by
    refine prod_le_prod' fun p hp => ?_
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    refine (pow_right_mono₀ (Nat.prime_of_mem_primeFactors hs).one_lt.le ?_).trans (pow_one p).le
    exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp he))
  have medium : ∏ p ∈ L.filter (· ≤ k), p ≤ 4 ^ min k (n/3) := by
    refine le_trans ?_ (primorial_le_four_pow _)
    refine prod_le_prod_of_subset_of_one_le' ?_ (fun _ hp _ => (mem_filter.mp hp).2.one_lt.le)
    intro p hmem
    obtain ⟨hl, hpk⟩ := mem_filter.mp hmem
    obtain ⟨hs, he⟩ := mem_filter.mp hl
    obtain ⟨hp, hd, hz⟩ := Nat.mem_primeFactors.mp hs
    have hn' := Nat.sqrt_lt'.mp (not_le.mp he)
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_min hpk ?_)), hp⟩
    by_contra! hu
    exact (hp.factorization_pos_of_dvd hz hd).ne'
      (Nat.factorization_choose_of_lt_three_mul hp2 hpk (by omega) (by omega))
  have tail : ∏ p ∈ L.filter (fun p => ¬ p ≤ k), p ≤ T := by
    refine le_trans ?_ (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd T))
    refine prod_le_prod_of_subset_of_one_le' ?_ (fun _ hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    intro p hmem
    obtain ⟨hl, hpk⟩ := mem_filter.mp hmem
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hl).1
    exact Nat.mem_primeFactors.mpr ⟨hp, h p hp (not_le.mp hpk) hd, ht.ne'⟩
  calc
    n.choose k = ∏ p ∈ S, f p :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_ne_zero (by omega))
    _ = (∏ p ∈ S.filter (· ≤ Nat.sqrt n), f p) * ∏ p ∈ L, f p :=
      (prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt n) f).symm
    _ ≤ n ^ Nat.sqrt n * (4 ^ min k (n/3) * T) := by
      refine Nat.mul_le_mul small (large.trans ?_)
      rw [← prod_filter_mul_prod_filter_not L (· ≤ k)]
      exact Nat.mul_le_mul medium tail
    _ = _ := (mul_assoc _ _ _).symm

lemma ratio_lower {m n : ℕ} (h : 9*m ≤ 8*n) (j : ℕ) :
    9^j * m.choose j ≤ 8^j * n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    have hu : 9*(m-j) ≤ 8*(n-j) := by omega
    rw [mul_assoc,mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,pow_succ,pow_succ]
    convert Nat.mul_le_mul ih hu using 1 <;> ring

lemma gain (k : ℕ) : 2^(k/8) * 8^k ≤ 9^k := by
  have hh : 2*8^8 ≤ 9^8 := by decide
  have h := Nat.pow_le_pow_left hh (k/8)
  rw [mul_pow,← pow_mul,← pow_mul] at h
  have he : k = 8*(k/8)+k%8 := by omega
  calc
    _ = 2^(k/8) * 8^(8*(k/8)+k%8) := by rw [← he]
    _ ≤ 9^(8*(k/8)+k%8) := by
      rw [pow_add,pow_add,← mul_assoc]
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← he]

theorem lower (n k : ℕ) (hk : k ≤ n/2) (hk' : 4 ≤ k) :
    4^(min k (n/3))*2^(k/8) < k*n.choose k := by
  have h := Nat.four_pow_lt_mul_centralBinom k hk'
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  by_cases hn : 9*(2*k) ≤ 8*n
  · have H : 2^(k/8)*(2*k).choose k ≤ n.choose k := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^k)
      rw [← mul_assoc,mul_comm (8^k)]
      exact (Nat.mul_le_mul_right _ (gain k)).trans (ratio_lower hn k)
    calc
      _ ≤ 4^k * 2^(k/8) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
      _ < k * (2*k).choose k * 2^(k/8) := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = k * (2^(k/8)*(2*k).choose k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ H
  · have hh : 2*(min k (n/3)) + k/8 ≤ 2*k := by omega
    calc
      _ ≤ 4^k := by
        rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) hh
      _ < _ := h.trans_le (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega)))

lemma log_margin (l : ℕ) (hl : 48 ≤ l) : (64*(l+1))^4 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have h : 8*(64*(l+1+1)) ≤ 9*(64*(l+1)) := by omega
    have hh := Nat.pow_le_pow_left h 4
    rw [mul_pow 8,mul_pow 9] at hh
    rw [pow_succ 2 l]
    omega

lemma scale_margin (n B : ℕ) (hn : 2^48 ≤ n) (_hb : 2 ≤ B) (hs : 16384*B^4 ≤ n) :
    64 * B * (Nat.log 2 n + 1) ≤ Nat.sqrt n := by
  let l := Nat.log 2 n
  have hl : 48 ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have hx := (log_margin l hl).trans (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
  have hy : B^4 ≤ n := by omega
  apply Nat.le_sqrt.mpr
  have hh : (64*B*(l+1))^2 ≤ n := by
    by_contra! h
    have hc := Nat.mul_lt_mul_of_lt_of_lt h h
    rw [show (64*B*(l+1))^2*((64*B*(l+1))^2) = B^4*(64*(l+1))^4 by ring] at hc
    exact hc.not_ge (Nat.mul_le_mul hy hx)
  simpa only [pow_two] using hh

theorem room (n B d : ℕ) (hn : 2^48 ≤ n) (hb : 2 ≤ B) (hs : 16384*B^4 ≤ n)
    (hd : n ≤ B*d) :
    (Nat.sqrt n + (3*B+4))*(Nat.log 2 n + 1) + 1000*B^3 ≤ (d-(3*B+3))/8 := by
  let r := Nat.sqrt n
  let l := Nat.log 2 n + 1
  have ha : 64*B*l ≤ r := scale_margin n B hn hb hs
  have hb' : 64*B ≤ r := (Nat.le_mul_of_pos_right _ (by unfold l; omega)).trans ha
  have hr : r*r ≤ n := Nat.sqrt_le n
  have hw : 32*B*((r+(3*B+4))*l) ≤ n := by
    have h := Nat.mul_le_mul (by omega : r+(3*B+4) ≤ 2*r) ha
    calc
      _ ≤ (2*r*r) / 2 := by
        apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
        convert h using 1; ring
      _ ≤ n := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact hr
  have hc : 16*B*(1000*B^3) ≤ n := by
    rw [show 16*B*(1000*B^3) = 16000*B^4 by ring]; omega
  have he : 32*B*(3*B+3) ≤ n := by
    have h := Nat.mul_le_mul hb' (show 3*B+3 ≤ r by omega)
    have hh := Nat.mul_le_mul_right (3*B+3) (show 32*B ≤ 64*B by omega)
    exact hh.trans (h.trans hr)
  rw [mul_assoc] at hw hc he
  have h1 := Nat.le_of_mul_le_mul_left (show B*(32*((r+(3*B+4))*l)) ≤ B*d by
    rw [mul_left_comm]; exact hw.trans hd) (by omega : 0 < B)
  have h2 := Nat.le_of_mul_le_mul_left (show B*(16*(1000*B^3)) ≤ B*d by
    rw [mul_left_comm]; exact hc.trans hd) (by omega : 0 < B)
  have h3 := Nat.le_of_mul_le_mul_left (show B*(32*(3*B+3)) ≤ B*d by
    rw [mul_left_comm]; exact he.trans hd) (by omega : 0 < B)
  change (r+(3*B+4))*l + 1000*B^3 ≤ _
  omega

theorem limit (n B T : ℕ) (hn : 2^48 ≤ n) (hb : 2 ≤ B) (hs : 16384*B^4 ≤ n)
    (ht : 0 < T) (hu : T ≤ 2^(1000*B^3))
    (hbad : ∀ p b : ℕ, p.Prime → b ≤ B → ¬ Good b p → p ∣ T)
    (P : ℤ[X]) (hm : P.Monic) (hd : P ∣ ZF n) (hl : P.natDegree ≤ n/2) :
    B*P.natDegree < n := by
  by_contra! h
  let d := P.natDegree
  let k := d-3*B
  have hh : 16384*B ≤ d := by
    have h2 : B^2 ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B)
    rw [show B*(16384*B) = 16384*B^2 by ring]
    exact (Nat.mul_le_mul_left _ h2).trans (hs.trans h)
  change d ≤ n/2 at hl
  have hk : 4 ≤ k := by unfold k; omega
  have hk' : k ≤ n/2 := by unfold k; omega
  let D := ∏ j ∈ range (3*B+3), (k+j+1)
  have hD : 0 < D := Finset.prod_pos (fun _ _ => by omega)
  have hU : D ≤ n^(3*B+3) := by
    apply le_trans (b := ∏ _j ∈ range (3*B+3), n)
    · apply Finset.prod_le_prod' 
      intro j hj
      rw [mem_range] at hj
      unfold k
      omega
    · simp
  have hcover (p : ℕ) (hp : p.Prime) (hg : k < p) (hdiv : p ∣ n.choose k) :
      p ∣ D*T := by
    by_cases hclose : p ≤ d+3
    · apply dvd_mul_of_dvd_left
      have hx : p = k+(p-k-1)+1 := by omega
      exact hx.symm ▸ (show k+(p-k-1)+1 ∣ D from
        Finset.dvd_prod_of_mem (fun j => k+j+1) (show p-k-1 ∈ range (3*B+3) by
          rw [mem_range]; unfold k; omega))
    have ht' := mod_lt_of_dvd_choose hp hg hdiv
    let b := n/p
    let t := n%p
    have he : b*p+t=n := Nat.div_add_mod' n p
    have hbp : b ≤ B := by
      by_contra! hi
      have hh' := Nat.mul_le_mul_right p hi.le
      have hless := Nat.mul_lt_mul_of_pos_left (show d < p by omega) (by omega : 0 < B)
      change n ≤ B*d at h
      omega
    apply dvd_mul_of_dvd_right
    apply hbad p b hp hbp
    intro good
    have hdf : P ∣ ZF (b*p+t) := by rwa [he]
    have hlt : P.natDegree < p-3 := by change d < _; omega
    have hd' := ApLocal.small ZF rfl p b t hp (by omega)
      (Nat.mod_lt n hp.pos) good.1 good.2 P hm hdf hlt
    change d ≤ _ at hd'
    change t < d-3*B at ht'
    omega
  have htop := upper n k (D*T) (by omega) hk' (Nat.mul_pos hD ht) hcover
  have hc := lower n k hk' hk
  let W := 4^(min k (n/3))
  let s := Nat.sqrt n+(3*B+4)
  let l := Nat.log 2 n+1
  have hroom : s*l+1000*B^3 ≤ k/8 :=
    (room n B d hn hb hs h).trans (by unfold k; omega)
  have hlog : n ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  apply hc.not_ge
  calc
    _ ≤ n * (n^(Nat.sqrt n)*W*(n^(3*B+3)*2^(1000*B^3))) :=
      Nat.mul_le_mul (by omega) (htop.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hU hu)))
    _ = W * (n^s * 2^(1000*B^3)) := by
      unfold s
      rw [pow_add n (Nat.sqrt n),pow_succ n (3*B+3)]
      ring
    _ ≤ W * ((2^l)^s * 2^(1000*B^3)) :=
      Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog _))
    _ ≤ _ := by
      rw [← pow_mul, mul_comm l s,← pow_add]
      exact Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide) hroom)

end ApCount
namespace ApPratt
def fast (p a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | u+1,k => ((fast p a u (k/2))^2 * a^(k%2))%p

lemma fast_spec (p a u k : ℕ) (hk : k < 2^u) :
    (fast p a u k : ZMod p) = (a:ZMod p)^k := by
  induction u generalizing k with
  | zero =>
    rw [pow_zero] at hk
    simp [fast,show k=0 by omega]
  | succ u ih =>
    rw [pow_succ] at hk
    rw [fast,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,ih _ (by omega),
      ← pow_mul,← pow_add,show k/2*2+k%2 = k by omega]

lemma member {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (h : ∀ i ∈ l, Nat.Prime i) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons i l ih =>
    rw [List.prod_cons,hq.dvd_mul] at hd
    rcases hd with h1|h1
    · have he := (Nat.prime_dvd_prime_iff_eq hq (h i (by simp))).mp h1
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun a ha => h a (by simp [ha])) h1)

theorem cert (p a : ℕ) (l : List ℕ)
    (h : 1 < p ∧ p < 2^64 ∧ l.prod = p-1 ∧ fast p a 64 (p-1) = 1 ∧
        ∀ i ∈ l, Nat.Prime i ∧ fast p a 64 ((p-1)/i) % p ≠ 1) :
    Nat.Prime p := by
  obtain ⟨hp,hp',he,ha,hl⟩ := h
  apply lucas_primality p (a:ZMod p)
  · rw [← fast_spec p a 64 _ (by omega),ha,Nat.cast_one]
  intro q hq hd
  rw [← he] at hd
  have hh := (hl q (member hq l (fun i hi => (hl i hi).1) hd)).2
  rw [← fast_spec p a 64 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
  intro heq
  apply hh
  rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hp] at heq
  exact heq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem short3511 (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 4) :
    ∃ q : ℕ, q.Prime ∧ 3511^(r+1) < q ∧ q ≤ 3511^(r+1)+3511^r := by
  interval_cases r
  · exact ⟨12327421, cert 12327421 6 [2, 2, 3, 5, 7, 7, 7, 599] (by decide +kernel), by decide, by decide⟩
  · exact ⟨43280526001, cert 43280526001 7 [2, 2, 2, 2, 3, 5, 5, 5, 23, 31, 67, 151] (by decide +kernel), by decide, by decide⟩
  · exact ⟨151957912162541, cert 151957912162541 3 [2, 2, 5, 11, 11, 19, 61, 239, 397, 571] (by decide +kernel), by decide, by decide⟩
  · exact ⟨533524229554821881, cert 533524229554821881 6 [2, 2, 2, 5, 19, 31, 43, 89, 139, 277, 313, 491] (by decide +kernel), by decide, by decide⟩
end ApPratt
open Polynomial
namespace AperyCut

def Seed (p c : ℕ) : Prop :=
  (run p (p^3-4) (p^3) p).2.1 = c*p^2 ∧ ((p^3-4)^p + 4) % (p^2) = 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem seed3511 : Seed 3511 1078 := by unfold Seed; decide +kernel

def Test (p q : ℕ) : Prop :=
  (List.range q).all (fun i => (run p i q p).2.1 != 0) = true

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem root3511 : Test 3511 103 := by unfold Test; decide +kernel
end AperyCut
open Polynomial OMA.S_oeis_a005259
namespace AperyCut
theorem elementary {p a c q : ℕ} (hp : p.Prime) (hmin : 1024 ≤ p) (hq : 1 < q)
    (ha : ¬ (p:ℤ) ∣ (a:ℤ)) (hs : (p:ℤ)^2 ∣ (a:ℤ)^p-a)
    (hv : (run p a (p^3) p).2.1 = c*p^2)
    (hc : ¬ (p:ℤ)^3 ∣ ((c*p^2:ℕ):ℤ))
    (test : (List.range q).all (fun i => (run p i q p).2.1 != 0) = true)
    (r : ℕ) (win : 0 < r → r ≤ 4 → ∃ l : ℕ, l.Prime ∧ p^(r+1) < l ∧ l ≤ p^(r+1)+p^r) :
    Irreducible (aperyPoly (p^(r+1))) := by
  have h5 : 5 ≤ p := by omega
  by_contra hr
  obtain ⟨B,E,hb,he,hf,hj,hlt,_⟩ := reciprocal_factor (hp.odd_of_ne_two (by omega)).pow hr
  obtain ⟨P,hP,hF⟩ := compression hp (scaled_choose hp h5) r
  have ht := height_preserved hp hP hs r hF
  rw [correct p a (p^3) p (one_lt_pow₀ hp.one_lt (by decide))] at hv
  have h := int_rem (show (F p p).eval a % (p^3) = c*p^2 from hv)
  rw [Nat.cast_pow, ← eval_ZF] at h
  have heq : (p:ℤ)^3 ∣ (ZF (p^(r+1))).eval (a:ℤ) - ((c*p^2:ℕ):ℤ) := by
    simpa using dvd_add ht h
  have hi : ¬ (p:ℤ)^3 ∣ (ZF (p^(r+1))).eval (a:ℤ) := by
    intro ht'
    exact hc (by simpa using dvd_sub ht' heq)
  have hlo : (p:ℤ)^2 ∣ (ZF (p^(r+1))).eval (a:ℤ) := by
    have hu : (p:ℤ)^2 ∣ ((c*p^2:ℕ):ℤ) := by exact_mod_cast dvd_mul_left (p^2) c
    simpa using dvd_add ((pow_dvd_pow (p:ℤ) (by decide : 2 ≤ 3)).trans heq) hu
  have hd := shifted_cut hp h5 r hb he hf hj hlt ha hi hlo
  rcases Nat.eq_zero_or_pos r with rfl|hr'
  · simp only [pow_zero] at hd
    rw [pow_one] at hf
    apply noRoot hq test (-(B.coeff 0))
    rw [← hf,hb.eq_X_add_C hd]
    simp
  by_cases hu4 : r ≤ 4
  case neg =>
    have h6 : p^6 ≤ p^(r+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hn : 2^48 ≤ p^(r+1) :=
      (show 2^48 ≤ 1024^6 by decide).trans ((Nat.pow_le_pow_left hmin 6).trans h6)
    have hs' : 16384*p^4 ≤ p^(r+1) := by
      apply le_trans _ h6
      rw [show p^6=p^2*p^4 by ring]
      exact Nat.mul_le_mul_right _ ((show 16384 ≤ 1024^2 by decide).trans (Nat.pow_le_pow_left hmin 2))
    obtain ⟨T,ht,hu,hbad⟩ := ApBound.bad ApReal.sep p hp.two_le
    have hsm : B.natDegree ≤ p^(r+1)/2 := by
      rw [hd,pow_succ',Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm]
      exact Nat.mul_le_mul_right _ hp.two_le
    have hlim := ApCount.limit _ _ T hn hp.two_le hs' ht hu hbad B hb ⟨E,hf.symm⟩ hsm
    rw [hd,pow_succ'] at hlim
    exact (lt_irrefl _ hlim)
  obtain ⟨l,hl,hn,hu⟩ := win hr' hu4
  apply upper_cut hl hn hb he hf
  · rw [hd,pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  · rwa [hd]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem complete3511 (r : ℕ) : Irreducible (aperyPoly (3511^(r+1))) :=
  elementary (a:=3511^3-4) (q:=103) (c:=1078) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) seed3511.1 (by decide +kernel) root3511 r (ApPratt.short3511 r)
end AperyCut

theorem OMA.solution : OMA.R_oeis_a005259_R2_H2_R1.H2 := by
  exact AperyCut.complete3511
