import OMAStatements.S_mo_68595
import Mathlib

namespace OMA.MO68595
open Polynomial Finset

section modp
variable (p : ℕ) [hp : Fact p.Prime]

/-- `X^p - X` over `ZMod p`. -/
noncomputable abbrev vv : (ZMod p)[X] := X ^ p - X

/-- Falling factorial polynomials over `ZMod p`. -/
noncomputable abbrev Db (j : ℕ) : (ZMod p)[X] := descPochhammer (ZMod p) j

lemma Db_p : Db p p = vv p := by
  have hp1 : 1 < p := hp.out.one_lt
  by_contra hne
  have hq0 : vv p - Db p p ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
  have h1 : (vv p).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1
  have h2 : (Db p p).natDegree = p := descPochhammer_natDegree (ZMod p) p
  have hv0 : vv p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp1
  have hD0 : Db p p ≠ 0 := (monic_descPochhammer (ZMod p) p).ne_zero
  have hvm : (vv p).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hdeg : (vv p - Db p p).degree < (vv p).degree := by
    apply degree_sub_lt_left _ hv0
    · rw [hvm.leadingCoeff, (monic_descPochhammer (ZMod p) p).leadingCoeff]
    · rw [degree_eq_natDegree hv0, degree_eq_natDegree hD0, h1, h2]
  have hnat : (vv p - Db p p).natDegree < p := by
    rw [degree_eq_natDegree hv0, h1] at hdeg
    exact (natDegree_lt_iff_degree_lt hq0).2 hdeg
  apply hq0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Finset.univ : Finset (ZMod p))
  · intro a _
    have e1 : (Db p p).eval a = 0 := by
      have h := descPochhammer_eval_coe_nat_of_lt (R := ZMod p) (ZMod.val_lt a)
      rwa [ZMod.natCast_zmod_val] at h
    simp [e1, ZMod.pow_card]
  · rw [Finset.card_univ, ZMod.card]; exact hnat

lemma cast_p_mul (a : ℕ) : ((p * a : ℕ) : (ZMod p)[X]) = 0 := by
  push_cast
  rw [CharP.cast_eq_zero, zero_mul]

lemma Db_add (a b : ℕ) : Db p (p * a + b) = Db p (p * a) * Db p b := by
  have h := descPochhammer_mul (R := ZMod p) (p * a) b
  rw [cast_p_mul, sub_zero, comp_X] at h
  exact h.symm

lemma Db_mul (a : ℕ) : Db p (p * a) = vv p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Db_add, ih, pow_succ]
    congr 1
    have h := Db_add p 1 0
    exact Db_p p

/-- Span of the `v^t D_b'` with `t + b' ≤ b`. -/
noncomputable def G (b : ℕ) : Submodule (ZMod p) (ZMod p)[X] :=
  Submodule.span (ZMod p) {q | ∃ t b', t + b' ≤ b ∧ q = vv p ^ t * Db p b'}

lemma X_sub_pow (b : ℕ) : (X - (b : (ZMod p)[X])) ^ p = vv p + (X - (b : (ZMod p)[X])) := by
  rw [sub_pow_char]
  have e : (b : (ZMod p)[X]) ^ p = (b : (ZMod p)[X]) := by
    have h : (b : (ZMod p)[X]) = C (b : ZMod p) := by simp
    rw [h, ← C_pow, ZMod.pow_card]
  rw [e]; ring

lemma G_step (b : ℕ) (x : (ZMod p)[X]) (hx : x ∈ G p b) :
    x * (vv p + (X - (b : (ZMod p)[X]))) ∈ G p (b + 1) := by
  unfold G at hx
  induction hx using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨t, b', hle, rfl⟩ := hq
    have e : vv p ^ t * Db p b' * (vv p + (X - (b : (ZMod p)[X]))) =
        vv p ^ (t + 1) * Db p b' + vv p ^ t * Db p (b' + 1) +
          ((b' : ZMod p) - (b : ZMod p)) • (vv p ^ t * Db p b') := by
      have h1 : Db p (b' + 1) = Db p b' * (X - (b' : (ZMod p)[X])) := descPochhammer_succ_right _ b'
      rw [h1, smul_eq_C_mul]
      simp only [C_sub, map_natCast]
      ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨t + 1, b', by omega, rfl⟩
    · exact Submodule.subset_span ⟨t, b' + 1, by omega, rfl⟩
    · exact Submodule.subset_span ⟨t, b', by omega, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

lemma Db_pow_mem (b : ℕ) : Db p b ^ p ∈ G p b := by
  induction b with
  | zero =>
    refine Submodule.subset_span ⟨0, 0, le_rfl, ?_⟩
    simp
  | succ b ih =>
    have h1 : Db p (b + 1) = Db p b * (X - (b : (ZMod p)[X])) := descPochhammer_succ_right _ b
    rw [h1, mul_pow, X_sub_pow]
    exact G_step p b _ ih

/-- Span of the falling factorials of index different from `J`. -/
noncomputable def Wb (J : ℕ) : Submodule (ZMod p) (ZMod p)[X] :=
  Submodule.span (ZMod p) {q | ∃ i, i ≠ J ∧ q = Db p i}

omit hp in
lemma index_ne (hpp : p.Prime) {j k t b' : ℕ} (hj : j ≠ p - 1) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hle : t + b' ≤ j % p) : p * (p * (j / p) + t) + b' ≠ k * (p - 1) := by
  intro heq
  have hp0 : 0 < p := hpp.pos
  have hj0 : j % p < p := Nat.mod_lt _ hp0
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hA : (k' + 1) * (p - 1) + (k' + 1) = (k' + 1) * p := by
    have h1 : p - 1 + 1 = p := by omega
    calc (k' + 1) * (p - 1) + (k' + 1) = (k' + 1) * (p - 1 + 1) := by ring
      _ = (k' + 1) * p := by rw [h1]
  have hB : p - (k' + 1) + (k' + 1) = p := Nat.sub_add_cancel hkp
  have e : (k' + 1) * (p - 1) = p * k' + (p - (k' + 1)) := by nlinarith [hA, hB]
  rw [e] at heq
  have hc : p - (k' + 1) < p := by omega
  have hb : b' < p := by omega
  have hmod := congrArg (· % p) heq
  simp only [Nat.mul_add_mod] at hmod
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hmod
  rw [hmod] at heq
  have hdiv : p * (j / p) + t = k' :=
    Nat.eq_of_mul_eq_mul_left hp0 (Nat.add_right_cancel heq)
  have hj1 : j / p = 0 := by
    by_contra h
    have h3 : 1 ≤ j / p := Nat.one_le_iff_ne_zero.2 h
    have h4 : p * 1 ≤ p * (j / p) := Nat.mul_le_mul_left _ h3
    generalize p * (j / p) = y at hdiv h4
    omega
  rw [hj1, mul_zero, zero_add] at hdiv
  have hjj := Nat.div_add_mod j p
  rw [hj1, mul_zero, zero_add] at hjj
  omega

lemma key (j k : ℕ) (hj : j ≠ p - 1) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    Db p j ^ p ∈ Wb p (k * (p - 1)) := by
  have hjj : j = p * (j / p) + j % p := (Nat.div_add_mod j p).symm
  have e : Db p j ^ p = vv p ^ (p * (j / p)) * Db p (j % p) ^ p := by
    conv_lhs => rw [hjj]
    rw [Db_add, Db_mul, mul_pow, ← pow_mul, mul_comm (j / p) p]
  rw [e]
  have hmem := Db_pow_mem p (j % p)
  generalize Db p (j % p) ^ p = x at hmem
  unfold G at hmem
  induction hmem using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨t, b', hle, rfl⟩ := hq
    have e2 : vv p ^ (p * (j / p)) * (vv p ^ t * Db p b') = Db p (p * (p * (j / p) + t) + b') := by
      rw [Db_add, Db_mul, pow_add]; ring
    rw [e2]
    exact Submodule.subset_span ⟨_, index_ne p hp.out hj hk1 hkp hle, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

end modp

section intpoly
variable (p : ℕ) [hp : Fact p.Prime]

/-- Reduction of integer polynomials mod `p`. -/
noncomputable abbrev red : ℤ[X] →+* (ZMod p)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod p))

lemma red_zero {q : ℤ[X]} (h : red p q = 0) : ∃ R : ℤ[X], q = C (p : ℤ) * R := by
  have hd : C (p : ℤ) ∣ q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h1 := congrArg (fun r => coeff r i) h
    simp only [coe_mapRingHom, coeff_map, coeff_zero] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa using h1)
  exact hd

/-- Integer span of the falling factorials of index different from `J` and of the multiples of `p`. -/
noncomputable def W (J : ℕ) : Submodule ℤ ℤ[X] :=
  Submodule.span ℤ ({q | ∃ i, i ≠ J ∧ q = descPochhammer ℤ i} ∪
    {q | ∃ R : ℤ[X], q = C (p : ℤ) * R})

lemma lift_mem (J : ℕ) (x : (ZMod p)[X]) (hx : x ∈ Wb p J) : ∃ q ∈ W p J, red p q = x := by
  unfold Wb at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨descPochhammer ℤ i, Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩),
      descPochhammer_map (Int.castRingHom (ZMod p)) i⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q1, h1, rfl⟩ := hx
    obtain ⟨q2, h2, rfl⟩ := hy
    exact ⟨q1 + q2, Submodule.add_mem _ h1 h2, by simp⟩
  | smul a x _ hx =>
    obtain ⟨q1, h1, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨C n * q1, ?_, ?_⟩
    · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ n h1
    · rw [map_mul, smul_eq_C_mul]
      congr 1
      simp

lemma mem_W_of_red (J : ℕ) (q : ℤ[X]) (h : red p q ∈ Wb p J) : q ∈ W p J := by
  obtain ⟨q', hq', e⟩ := lift_mem p J _ h
  have h0 : red p (q - q') = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨R, hR⟩ := red_zero p h0
  have e2 : q = q' + C (p : ℤ) * R := by rw [← hR]; ring
  rw [e2]
  exact Submodule.add_mem _ hq' (Submodule.subset_span (Or.inr ⟨R, rfl⟩))

/-- If `p ∣ γ (p - 1)` then the `p`-th power of `∑ γ_j D_j` lies in `W`. -/
lemma pow_mem_W (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (s : Finset ℕ) (γ : ℕ → ℤ)
    (hγ : (p : ℤ) ∣ γ (p - 1)) :
    (∑ j ∈ s, C (γ j) * descPochhammer ℤ j) ^ p ∈ W p (k * (p - 1)) := by
  apply mem_W_of_red
  rw [map_pow, map_sum, sum_pow_char]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  have e : red p (C (γ j) * descPochhammer ℤ j) = ((γ j : ℤ) : ZMod p) • Db p j := by
    rw [map_mul, smul_eq_C_mul]
    congr 1
    · simp
    · exact descPochhammer_map (Int.castRingHom (ZMod p)) j
  rw [e, _root_.smul_pow]
  by_cases hj : j = p - 1
  · subst hj
    have h0 : ((γ (p - 1) : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hγ
    rw [h0, zero_pow hp.out.ne_zero, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (key p j k hj hk1 hkp)

end intpoly

/-- The functional `q ↦ Δ^J q (0)` on integer polynomials. -/
def lam (J : ℕ) (q : ℤ[X]) : ℤ :=
  ∑ m ∈ range (J + 1), ((-1) ^ (J - m) * (J.choose m : ℤ)) * q.eval (m : ℤ)

lemma lam_add (J : ℕ) (q r : ℤ[X]) : lam J (q + r) = lam J q + lam J r := by
  unfold lam
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => by rw [eval_add]; ring)

lemma lam_C_mul (J : ℕ) (c : ℤ) (q : ℤ[X]) : lam J (C c * q) = c * lam J q := by
  unfold lam
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => by rw [eval_mul, eval_C]; ring)

lemma lam_desc (J i : ℕ) :
    lam J (descPochhammer ℤ i) = if J = i then (i.factorial : ℤ) else 0 := by
  have h := fwdDiff_iter_choose_zero i J
  rw [fwdDiff_iter_eq_sum_shift] at h
  have e : lam J (descPochhammer ℤ i) = (i.factorial : ℤ) *
      ∑ m ∈ range (J + 1), ((-1 : ℤ) ^ (J - m) * (J.choose m : ℤ)) •
        (((0 + m • 1 : ℕ).choose i : ℕ) : ℤ) := by
    unfold lam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have h1 : (descPochhammer ℤ i).eval ((m : ℕ) : ℤ) = (m.descFactorial i : ℤ) :=
      descPochhammer_eval_eq_descFactorial ℤ m i
    rw [h1, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    simp
    ring
  rw [e, h]
  split_ifs <;> simp

lemma span_desc : ∀ n : ℕ, ∀ q : ℤ[X], q.degree < n →
    q ∈ Submodule.span ℤ (Set.range (descPochhammer ℤ)) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0]; exact Submodule.zero_mem _
    · exact absurd ((natDegree_lt_iff_degree_lt hq0).2 hq) (Nat.not_lt_zero _)
  | succ n ih =>
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0]; exact Submodule.zero_mem _
    by_cases hlt : q.degree < n
    · exact ih q hlt
    have h1 : q.natDegree < n + 1 := (natDegree_lt_iff_degree_lt hq0).2 hq
    have h2 : ¬ q.natDegree < n := fun h => hlt ((natDegree_lt_iff_degree_lt hq0).1 h)
    have hn : q.natDegree = n := by omega
    have ha : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
    have hDm := monic_descPochhammer ℤ n
    have hDd : (descPochhammer ℤ n).degree = n := by
      rw [degree_eq_natDegree hDm.ne_zero, descPochhammer_natDegree ℤ n]
    have hr : (q - C q.leadingCoeff * descPochhammer ℤ n).degree < n := by
      have h3 : (q - C q.leadingCoeff * descPochhammer ℤ n).degree < q.degree := by
        apply degree_sub_lt_left _ hq0
        · rw [leadingCoeff_mul, leadingCoeff_C, hDm.leadingCoeff, mul_one]
        · rw [degree_C_mul ha, hDd, degree_eq_natDegree hq0, hn]
      rwa [degree_eq_natDegree hq0, hn] at h3
    have e : q = (q - C q.leadingCoeff * descPochhammer ℤ n) +
        q.leadingCoeff • descPochhammer ℤ n := by
      rw [smul_eq_C_mul]; ring
    rw [e]
    exact Submodule.add_mem _ (ih _ hr)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

lemma lam_dvd (J : ℕ) (q : ℤ[X]) : (J.factorial : ℤ) ∣ lam J q := by
  have hq := span_desc (q.natDegree + 1) q
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _))
  induction hq using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [lam_desc]
    split_ifs with h
    · subst h; exact dvd_rfl
    · exact dvd_zero _
  | zero => simp [lam]
  | add x y _ _ hx hy => rw [lam_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [smul_eq_C_mul, lam_C_mul]; exact Dvd.dvd.mul_left hx a

lemma lam_W (p J : ℕ) (q : ℤ[X]) (hq : q ∈ W p J) : ((p : ℤ) * (J.factorial : ℤ)) ∣ lam J q := by
  unfold W at hq
  induction hq using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩ | ⟨R, rfl⟩
    · rw [lam_desc, if_neg (Ne.symm hi)]; exact dvd_zero _
    · rw [lam_C_mul]; exact mul_dvd_mul_left _ (lam_dvd J R)
  | zero => simp [lam]
  | add x y _ _ hx hy => rw [lam_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [smul_eq_C_mul, lam_C_mul]; exact Dvd.dvd.mul_left hx a

/-- Core divisibility: if `p ∣ γ (p - 1)`, `1 ≤ k ≤ p`, `J = k (p - 1)`, then `p * J!` divides
`Δ^J (ψ^p)(0)` for `ψ = ∑ γ_j D_j`. -/
lemma core (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (s : Finset ℕ)
    (γ : ℕ → ℤ) (hγ : (p : ℤ) ∣ γ (p - 1)) :
    ((p : ℤ) * ((k * (p - 1)).factorial : ℤ)) ∣
      lam (k * (p - 1)) ((∑ j ∈ s, C (γ j) * descPochhammer ℤ j) ^ p) :=
  lam_W p _ _ (pow_mem_W p k hk1 hkp s γ hγ)

lemma dvd_fwdDiff_iter (d : ℤ) (g : ℤ → ℤ) (hg : ∀ n, d ∣ g n) (m : ℕ) (n : ℤ) :
    d ∣ (fwdDiff (1 : ℤ))^[m] g n := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact Finset.dvd_sum (fun i _ => by rw [smul_eq_mul]; exact Dvd.dvd.mul_left (hg _) _)

lemma pow_dvd_fact (p : ℕ) (hp0 : 0 < p) (m : ℕ) : p ^ m ∣ (p * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p * (m + 1) = (p * m + (p - 1)) + 1 := by
      rw [Nat.mul_succ]; generalize p * m = y; omega
    rw [h1, Nat.factorial_succ, pow_succ, mul_comm (p ^ m) p]
    apply mul_dvd_mul
    · exact ⟨m + 1, by rw [← h1]⟩
    · exact ih.trans (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))

lemma mul_le_aux (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) : p * (k - 1) ≤ k * (p - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : p - 1 + 1 = p := by omega
  have hA : (k' + 1) * (p - 1) + (k' + 1) = (k' + 1) * p := by
    calc (k' + 1) * (p - 1) + (k' + 1) = (k' + 1) * (p - 1 + 1) := by ring
      _ = (k' + 1) * p := by rw [h1]
  have h2 : k' + 1 - 1 = k' := by omega
  rw [h2]; nlinarith

/-- The statement in terms of forward differences, at one base point. -/
lemma window (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (f : ℤ → ℤ)
    (hf : ∀ i ≤ k, ∀ n, (p : ℤ) ^ i ∣ (fwdDiff (1 : ℤ))^[i * (p - 1)] f n) (n0 : ℤ) :
    (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] (fun n => f n ^ p) n0 := by
  have hpp := hp.out
  have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
  obtain ⟨J, hJ⟩ : ∃ J, J = k * (p - 1) := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, a = fun j => (fwdDiff (1 : ℤ))^[j] f n0 := ⟨_, rfl⟩
  have hval : ∀ j ≤ J, (p : ℤ) ^ ((j.factorial).factorization p) ∣ a j := by
    intro j hj
    have hi : j / (p - 1) ≤ k := Nat.div_le_of_le_mul (by rw [mul_comm, ← hJ]; exact hj)
    have e : (fwdDiff (1 : ℤ))^[j] f =
        (fwdDiff (1 : ℤ))^[j - j / (p - 1) * (p - 1)] ((fwdDiff (1 : ℤ))^[j / (p - 1) * (p - 1)] f) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.div_mul_le_self j (p - 1))]
    have h1 : (p : ℤ) ^ (j / (p - 1)) ∣ a j := by
      rw [ha]
      show (p : ℤ) ^ (j / (p - 1)) ∣ (fwdDiff (1 : ℤ))^[j] f n0
      rw [e]
      exact dvd_fwdDiff_iter _ _ (hf _ hi) _ _
    have h2 : (j.factorial).factorization p ≤ j / (p - 1) := by
      rw [Nat.factorization_def _ hpp, Nat.le_div_iff_mul_le hp1, mul_comm]
      have h3 := sub_one_mul_padicValNat_factorial (p := p) j
      rw [h3]; exact Nat.sub_le _ _
    exact (pow_dvd_pow _ h2).trans h1
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ordCompl[p] J.factorial := ⟨_, rfl⟩
  have hcop : Nat.Coprime p c := by
    rw [hc]; exact Nat.coprime_ordCompl hpp (Nat.factorial_ne_zero J)
  have hdiv : ∀ j ≤ J, (j.factorial : ℤ) ∣ (c : ℤ) * a j := by
    intro j hj
    have h1 : ordCompl[p] j.factorial ∣ c := by
      rw [hc]; exact Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial hj) p
    have h2 := Nat.ordProj_mul_ordCompl_eq_self j.factorial p
    have h3 : ((ordCompl[p] j.factorial : ℕ) : ℤ) * ((p : ℤ) ^ ((j.factorial).factorization p)) ∣
        (c : ℤ) * a j := mul_dvd_mul (Int.natCast_dvd_natCast.2 h1) (hval j hj)
    have h4 : (j.factorial : ℤ) =
        ((ordCompl[p] j.factorial : ℕ) : ℤ) * ((p : ℤ) ^ ((j.factorial).factorization p)) := by
      have h5 : j.factorial = ordCompl[p] j.factorial * p ^ ((j.factorial).factorization p) := by
        rw [mul_comm]; exact h2.symm
      exact_mod_cast h5
    rw [h4]; exact h3
  obtain ⟨γ, hγd⟩ : ∃ γ : ℕ → ℤ, γ = fun j => (c : ℤ) * a j / (j.factorial : ℤ) := ⟨_, rfl⟩
  have hγ : ∀ j ≤ J, γ j * (j.factorial : ℤ) = (c : ℤ) * a j := by
    intro j hj
    rw [hγd]
    exact Int.ediv_mul_cancel (hdiv j hj)
  have hJp : p - 1 ≤ J := by rw [hJ]; exact Nat.le_mul_of_pos_left _ hk1
  have hγp : (p : ℤ) ∣ γ (p - 1) := by
    have h1 : (p : ℤ) ∣ a (p - 1) := by
      have h := hf 1 hk1 n0
      rw [ha]
      simpa using h
    have h2 : (p : ℤ) ∣ γ (p - 1) * ((p - 1).factorial : ℤ) := by
      rw [hγ _ hJp]; exact Dvd.dvd.mul_left h1 _
    rcases (Nat.prime_iff_prime_int.1 hpp).dvd_or_dvd h2 with h | h
    · exact h
    · exfalso
      have h3 : p ∣ (p - 1).factorial := Int.natCast_dvd_natCast.1 h
      have h4 := (hpp.dvd_factorial).1 h3
      omega
  have heval : ∀ m ≤ J, (∑ j ∈ range (J + 1), C (γ j) * descPochhammer ℤ j).eval (m : ℤ) =
      (c : ℤ) * f (n0 + m) := by
    intro m hm
    have hN := shift_eq_sum_fwdDiff_iter (h := (1 : ℤ)) f m n0
    have hN1 : f (n0 + m) = ∑ j ∈ range (m + 1), (m.choose j : ℤ) * a j := by
      rw [ha]
      simpa [nsmul_eq_mul] using hN
    have hN' : f (n0 + m) = ∑ j ∈ range (J + 1), (m.choose j : ℤ) * a j := by
      rw [hN1]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hmj : m < j := by
        have h := Finset.mem_range.not.1 hj
        omega
      rw [Nat.choose_eq_zero_of_lt hmj]; simp
    rw [eval_finsetSum, hN', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : (descPochhammer ℤ j).eval ((m : ℕ) : ℤ) = (m.descFactorial j : ℤ) :=
      descPochhammer_eval_eq_descFactorial ℤ m j
    rw [eval_mul, eval_C, h1, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [← mul_assoc, hγ j hjJ]; ring
  have hlam : lam J ((∑ j ∈ range (J + 1), C (γ j) * descPochhammer ℤ j) ^ p) =
      (c : ℤ) ^ p * (fwdDiff (1 : ℤ))^[J] (fun n => f n ^ p) n0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    unfold lam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmJ : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [eval_pow, heval m hmJ]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
    ring
  have hcore := core p k hk1 hkp (range (J + 1)) γ hγp
  rw [← hJ, hlam] at hcore
  have hfac : (p : ℤ) ^ (k - 1) ∣ (J.factorial : ℤ) := by
    have h := (pow_dvd_fact p hpp.pos (k - 1)).trans
      (Nat.factorial_dvd_factorial (mul_le_aux p k hk1 hkp))
    rw [← hJ] at h
    exact_mod_cast h
  have hpk : (p : ℤ) ^ k ∣ (c : ℤ) ^ p * (fwdDiff (1 : ℤ))^[J] (fun n => f n ^ p) n0 := by
    have e : (p : ℤ) ^ k = p * p ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; exact (mul_dvd_mul_left _ hfac).trans hcore
  have hco : IsCoprime ((p : ℤ) ^ k) ((c : ℤ) ^ p) := (Nat.isCoprime_iff_coprime.2 hcop).pow
  exact hco.dvd_of_dvd_mul_left hpk

section ops
open OMA.S_mo_68595
open fwdDiff_aux

/-- The shift endomorphism of integer sequences. -/
noncomputable abbrev Sh : Module.End ℤ (ℤ → ℤ) := shiftₗ ℤ ℤ (1 : ℤ)

/-- Action of integer polynomials in the shift. -/
noncomputable abbrev act (q : ℤ[X]) : Module.End ℤ (ℤ → ℤ) := Polynomial.aeval Sh q

/-- The polynomial `1 + X + ... + X^(p-1)`. -/
noncomputable abbrev geo (p : ℕ) : ℤ[X] := ∑ i ∈ range p, X ^ i

lemma act_add (a b : ℤ[X]) : act (a + b) = act a + act b := map_add _ _ _

lemma act_mul (a b : ℤ[X]) : act (a * b) = act a * act b := map_mul _ _ _

lemma act_sum (s : Finset ℕ) (F : ℕ → ℤ[X]) : act (∑ i ∈ s, F i) = ∑ i ∈ s, act (F i) :=
  map_sum _ _ _

lemma act_smul (c : ℤ) (a : ℤ[X]) : act (c • a) = c • act a := map_smul _ _ _

lemma act_X_sub_one_pow (m : ℕ) (g : ℤ → ℤ) :
    act ((X - 1) ^ m) g = (fwdDiff (1 : ℤ))^[m] g := by
  have h : act ((X - 1 : ℤ[X]) ^ m) = fwdDiffₗ ℤ ℤ (1 : ℤ) ^ m := by
    simp [act, Sh, shiftₗ]
  rw [h, coe_fwdDiffₗ_pow]

lemma act_geo (p : ℕ) (g : ℤ → ℤ) (n : ℤ) : act (geo p) g n = ∑ i ∈ range p, g (n + i) := by
  simp only [act, geo, map_sum, map_pow, aeval_X, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [shiftₗ_pow_apply]; simp

lemma geo_eq (p : ℕ) [hp : Fact p.Prime] :
    ∃ U : ℤ[X], geo p = (X - 1) ^ (p - 1) + C (p : ℤ) * U := by
  have h : red p (geo p - (X - 1) ^ (p - 1)) = 0 := by
    have hX : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
    apply mul_left_cancel₀ hX
    rw [mul_zero]
    simp only [geo, map_sub, map_sum, map_pow, coe_mapRingHom, map_X, Polynomial.map_one]
    rw [mul_sub, mul_geom_sum, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, sub_pow_char,
      one_pow, sub_self]
  obtain ⟨U, hU⟩ := red_zero p h
  exact ⟨U, by rw [← hU]; ring⟩

lemma dv_map (T : Module.End ℤ (ℤ → ℤ)) (d : ℤ) (g : ℤ → ℤ) (h : ∀ n, d ∣ g n) (n : ℤ) :
    d ∣ T g n := by
  have e : g = d • (fun n => g n / d) := by
    funext n
    simp [Int.mul_ediv_cancel' (h n)]
  rw [e, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

lemma term_dv (p k i : ℕ) (hi : i ≤ k) (U : ℤ[X]) (g : ℤ → ℤ)
    (h : ∀ n, (p : ℤ) ^ i ∣ (fwdDiff (1 : ℤ))^[i * (p - 1)] g n) (n : ℤ) :
    (p : ℤ) ^ k ∣
      act (((X - 1) ^ (p - 1)) ^ i * (C (p : ℤ) * U) ^ (k - i) * (k.choose i : ℤ[X])) g n := by
  have e : ((X - 1 : ℤ[X]) ^ (p - 1)) ^ i * (C (p : ℤ) * U) ^ (k - i) * (k.choose i : ℤ[X]) =
      ((p : ℤ) ^ (k - i)) • ((U ^ (k - i) * (k.choose i : ℤ[X])) * (X - 1) ^ (i * (p - 1))) := by
    rw [smul_eq_C_mul, mul_pow, ← pow_mul, C_pow, mul_comm (p - 1) i]; ring
  rw [e]
  have e2 : act (((p : ℤ) ^ (k - i)) •
      ((U ^ (k - i) * (k.choose i : ℤ[X])) * (X - 1) ^ (i * (p - 1)))) g =
      ((p : ℤ) ^ (k - i)) • (act (U ^ (k - i) * (k.choose i : ℤ[X]))
        (act ((X - 1) ^ (i * (p - 1))) g)) := by
    rw [act_smul, act_mul, LinearMap.smul_apply, Module.End.mul_apply]
  rw [e2, act_X_sub_one_pow]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e3 : (p : ℤ) ^ k = (p : ℤ) ^ (k - i) * (p : ℤ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [e3]
  exact mul_dvd_mul_left _ (dv_map _ _ _ h n)

lemma dvd_P_of_D (p : ℕ) [hp : Fact p.Prime] (l : ℕ) (g : ℤ → ℤ)
    (h : ∀ i ≤ l, ∀ n, (p : ℤ) ^ i ∣ (fwdDiff (1 : ℤ))^[i * (p - 1)] g n) :
    ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ act (geo p ^ k) g n := by
  obtain ⟨U, hU⟩ := geo_eq p
  intro k hk n
  rw [hU, add_pow, act_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.dvd_sum (fun i hi =>
    term_dv p k i (Nat.lt_succ_iff.1 (mem_range.1 hi)) U g
      (h i ((Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hk)) n)

lemma dvd_D_of_P (p : ℕ) [hp : Fact p.Prime] (l : ℕ) (g : ℤ → ℤ)
    (h : ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ act (geo p ^ k) g n) :
    ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] g n := by
  obtain ⟨U, hU⟩ := geo_eq p
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk n
    have hexp : act (geo p ^ k) g n =
        (∑ i ∈ range k, act (((X - 1) ^ (p - 1)) ^ i * (C (p : ℤ) * U) ^ (k - i) *
          (k.choose i : ℤ[X])) g n) + (fwdDiff (1 : ℤ))^[k * (p - 1)] g n := by
      rw [hU, add_pow, Finset.sum_range_succ, act_add, act_sum, LinearMap.add_apply,
        LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, ← pow_mul,
        mul_comm (p - 1) k, act_X_sub_one_pow]
    have hsum : (p : ℤ) ^ k ∣ ∑ i ∈ range k, act (((X - 1) ^ (p - 1)) ^ i *
        (C (p : ℤ) * U) ^ (k - i) * (k.choose i : ℤ[X])) g n :=
      Finset.dvd_sum (fun i hi => term_dv p k i (le_of_lt (mem_range.1 hi)) U g
        (fun n' => ih i (mem_range.1 hi) ((le_of_lt (mem_range.1 hi)).trans hk) n') n)
    have h1 := h k hk n
    rw [hexp] at h1
    exact (dvd_add_right hsum).1 h1

lemma avg_iter (p : ℕ) (g : ℤ → ℤ) (k : ℕ) :
    (avg p)^[k] (fun m => (g m : ℚ)) =
      fun n => ((act (geo p ^ k) g n : ℤ) : ℚ) / (p : ℚ) ^ k := by
  induction k with
  | zero => funext n; simp [act]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext n
    have e : act (geo p ^ (k + 1)) g n = ∑ i ∈ range p, act (geo p ^ k) g (n + i) := by
      rw [pow_succ', act_mul, Module.End.mul_apply, act_geo]
    rw [e]
    unfold avg
    push_cast
    rw [← Finset.sum_div, div_div, pow_succ]

lemma avgInt_iff (p : ℕ) (hp0 : p ≠ 0) (l : ℕ) (g : ℤ → ℤ) :
    AvgIntegral p l g ↔ ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ act (geo p ^ k) g n := by
  unfold AvgIntegral
  refine forall_congr' (fun k => forall_congr' (fun _ => forall_congr' (fun n => ?_)))
  rw [avg_iter]
  beta_reduce
  have hpk : ((p : ℚ) ^ k) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    rw [div_eq_iff hpk] at hz
    refine ⟨z, ?_⟩
    have h2 : ((act (geo p ^ k) g n : ℤ) : ℚ) = (((p : ℤ) ^ k * z : ℤ) : ℚ) := by
      push_cast; rw [hz]; ring
    exact_mod_cast h2
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]; push_cast; field_simp⟩

end ops

end OMA.MO68595

theorem OMA.solution : type_of% @OMA.S_mo_68595.main := by
  intro p hp l hl f hf
  have : Fact p.Prime := ⟨hp⟩
  rw [OMA.MO68595.avgInt_iff p hp.ne_zero] at hf ⊢
  have hD := OMA.MO68595.dvd_D_of_P p l f hf
  apply OMA.MO68595.dvd_P_of_D p l
  intro i hi n
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · exact OMA.MO68595.window p i hi0 (hi.trans hl) f
      (fun i' hi' n' => hD i' (hi'.trans hi) n') n
