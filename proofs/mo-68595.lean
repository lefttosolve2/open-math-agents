import OMAStatements.S_mo_68595

/-!
Iterated p-averages and pointwise p-th powers (MathOverflow 68595).

The argument follows the proof in D. Grinberg's note on integrality of iterated averages
(linked from the MathOverflow answer):
* `crit1`, `crit2`: the averages `F^k g` are integral for `k ≤ l` iff `p^k` divides the
  difference `Δ^(k(p-1)) g` for `k ≤ l`, because `1 + X + ... + X^(p-1) = (X-1)^(p-1) + p B(X)`.
* `core`: on a window of length `m = k(p-1)` the function `f` is interpolated by an integer
  polynomial `G` (after multiplying by the prime-to-p part of `m!`, using Legendre's formula);
  modulo `p`, `G^p` has no falling factorial of index `m` (`frob_mem`: Frobenius,
  `x^p - x = x(x-1)...(x-p+1)`, and the vanishing of the window sum mod `p`), so the
  `m`-th difference of `G^p` is divisible by `p * m!`, hence by `p^k`.
-/

open Polynomial

namespace OMA.X_mo_68595

open fwdDiff_aux

theorem mul_span {R : Type*} [CommRing R] (c : R[X]) (S T : Set ℕ)
    (h : ∀ t ∈ S, c * descPochhammer R t ∈ Submodule.span R ((fun i => descPochhammer R i) '' T)) :
    ∀ s ∈ Submodule.span R ((fun i => descPochhammer R i) '' S),
      c * s ∈ Submodule.span R ((fun i => descPochhammer R i) '' T) := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact h t ht
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem X_mul_dp {R : Type*} [CommRing R] (t : ℕ) :
    (X : R[X]) * descPochhammer R t = descPochhammer R (t + 1) + (t : R) • descPochhammer R t := by
  rw [descPochhammer_succ_right, Polynomial.smul_eq_C_mul]
  simp only [map_natCast]
  ring

theorem X_pow_mem_span {R : Type*} [CommRing R] (b : ℕ) :
    (X : R[X]) ^ b ∈ Submodule.span R ((fun i => descPochhammer R i) '' Set.Iic b) := by
  induction b with
  | zero => exact Submodule.subset_span ⟨0, by simp, by simp⟩
  | succ b ih =>
    rw [pow_succ']
    refine mul_span X (Set.Iic b) (Set.Iic (b + 1)) ?_ _ ih
    intro t ht
    rw [X_mul_dp]
    simp only [Set.mem_Iic] at ht
    refine Submodule.add_mem _ (Submodule.subset_span ⟨t + 1, by simp; omega, rfl⟩) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by simp; omega, rfl⟩)

theorem mem_span_univ {R : Type*} [CommRing R] (H : R[X]) :
    H ∈ Submodule.span R ((fun i => descPochhammer R i) '' Set.univ) := by
  rw [H.as_sum_range' (H.natDegree + 1) (Nat.lt_succ_self _)]
  refine Submodule.sum_mem _ (fun e _ => ?_)
  rw [← smul_X_eq_monomial]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.span_mono (Set.image_mono (Set.subset_univ _)) (X_pow_mem_span e)

section Fp

variable (p : ℕ) [hp : Fact p.Prime]

/-- `x^p - x` over `ZMod p`. -/
noncomputable def yy : (ZMod p)[X] := X ^ p - X

theorem dp_p : descPochhammer (ZMod p) p = yy p := by
  have h2 : 2 ≤ p := hp.out.two_le
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ : Finset (ZMod p))
  · rw [Finset.card_univ, ZMod.card]
    have hm1 : (descPochhammer (ZMod p) p).Monic := monic_descPochhammer _ p
    have hm2 : (yy p).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < p))
    have hd1 : (descPochhammer (ZMod p) p).natDegree = p := descPochhammer_natDegree _ p
    have hd2 : (yy p).natDegree = p := by
      unfold yy; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
    have := degree_sub_lt (p := descPochhammer (ZMod p) p) (q := yy p)
      (by rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hm2.ne_zero, hd1, hd2])
      hm1.ne_zero (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
    rw [degree_eq_natDegree hm1.ne_zero, hd1] at this
    exact this
  · intro a _
    have e1 : (descPochhammer (ZMod p) p).eval a = 0 := by
      have := descPochhammer_eval_eq_descFactorial (ZMod p) a.val p
      rw [ZMod.natCast_zmod_val] at this
      rw [this, Nat.descFactorial_eq_zero_iff_lt.mpr (ZMod.val_lt a), Nat.cast_zero]
    rw [e1]; simp [yy, ZMod.pow_card]

theorem dp_add_p (i : ℕ) : descPochhammer (ZMod p) (p + i) = yy p * descPochhammer (ZMod p) i := by
  rw [← descPochhammer_mul, dp_p]
  simp

theorem dp_mul_y_pow (a t : ℕ) :
    yy p ^ a * descPochhammer (ZMod p) t = descPochhammer (ZMod p) (a * p + t) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, ← dp_add_p]
    congr 1; ring



/-- Indices whose falling factorials can occur in `H ^ p` below `p ^ 2`. -/
def Sgood : Set ℕ := {i | (∃ a t, i = a * p + t ∧ a + t + 2 ≤ p) ∨ p * p ≤ i}

theorem yy_monic : (yy p).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)

theorem yy_natDegree : (yy p).natDegree = p := by
  have h2 : 2 ≤ p := hp.out.two_le
  unfold yy; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega

theorem y_pow_X_pow_mem (a m : ℕ) (h : a + m + 2 ≤ p) :
    yy p ^ a * X ^ m ∈ Submodule.span (ZMod p) ((fun i => descPochhammer (ZMod p) i) '' Sgood p) := by
  refine mul_span _ (Set.Iic m) (Sgood p) ?_ _ (X_pow_mem_span m)
  intro t ht
  rw [dp_mul_y_pow]
  simp only [Set.mem_Iic] at ht
  exact Submodule.subset_span ⟨a * p + t, Or.inl ⟨a, t, rfl, by omega⟩, rfl⟩

theorem comp_mem (Q : (ZMod p)[X]) (hQ : Q.natDegree + 2 ≤ p) :
    Q.comp (X + yy p) ∈ Submodule.span (ZMod p) ((fun i => descPochhammer (ZMod p) i) '' Sgood p) := by
  have hq := Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self _)
  rw [hq, Polynomial.sum_comp]
  refine Submodule.sum_mem _ (fun e he => ?_)
  rw [monomial_comp, add_pow, Finset.mul_sum]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  simp only [Finset.mem_range] at he hj
  have : C (Q.coeff e) * (X ^ j * yy p ^ (e - j) * (e.choose j : (ZMod p)[X])) =
      (Q.coeff e * (e.choose j : ZMod p)) • (yy p ^ (e - j) * X ^ j) := by
    rw [Polynomial.smul_eq_C_mul]; simp only [map_mul, map_natCast]; ring
  rw [this]
  exact Submodule.smul_mem _ _ (y_pow_X_pow_mem p _ _ (by omega))

theorem ypT_mem (T : (ZMod p)[X]) :
    yy p ^ p * T ∈ Submodule.span (ZMod p) ((fun i => descPochhammer (ZMod p) i) '' Sgood p) := by
  refine mul_span _ Set.univ (Sgood p) (fun t _ => ?_) T (mem_span_univ T)
  rw [dp_mul_y_pow]
  exact Submodule.subset_span ⟨p * p + t, Or.inr (by omega), rfl⟩

theorem sum_pow_p_sub_one : ∑ a : ZMod p, a ^ (p - 1) = -1 := by
  simp_rw [ZMod.pow_card_sub_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [this, Nat.cast_sub hp.out.one_le, ZMod.natCast_self]; simp

theorem coeff_top_eq_zero (Q : (ZMod p)[X]) (hQ : Q.natDegree < p)
    (hs : ∑ a : ZMod p, Q.eval a = 0) : Q.coeff (p - 1) = 0 := by
  have h2 : 2 ≤ p := hp.out.two_le
  have e1 : ∑ a : ZMod p, Q.eval a = ∑ e ∈ Finset.range p, Q.coeff e * ∑ a : ZMod p, a ^ e := by
    simp_rw [eval_eq_sum_range' hQ, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e1, Finset.sum_eq_single (p - 1)] at hs
  · rw [sum_pow_p_sub_one] at hs; simpa using hs
  · intro e he hne
    simp only [Finset.mem_range] at he
    rw [FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) e (by rw [ZMod.card]; omega), mul_zero]
  · intro h; simp at h; omega

theorem frob_mem (H : (ZMod p)[X]) (hs : ∑ a : ZMod p, H.eval a = 0) :
    H ^ p ∈ Submodule.span (ZMod p) ((fun i => descPochhammer (ZMod p) i) '' Sgood p) := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hmon := yy_monic p
  have hHQ : H = H %ₘ yy p + yy p * (H /ₘ yy p) := (modByMonic_add_div H (yy p)).symm
  generalize hQ : H %ₘ yy p = Q at hHQ
  generalize H /ₘ yy p = T at hHQ
  have hQdeg : Q.natDegree < p := by
    by_cases hQ0 : Q = 0
    · rw [hQ0]; simp; omega
    have := degree_modByMonic_lt H hmon
    rw [hQ, degree_eq_natDegree hmon.ne_zero, yy_natDegree, degree_eq_natDegree hQ0] at this
    exact_mod_cast this
  have hev : ∀ a : ZMod p, H.eval a = Q.eval a := by
    intro a; rw [hHQ]; simp [yy, ZMod.pow_card]
  have hQs : ∑ a : ZMod p, Q.eval a = 0 := by simp_rw [← hev]; exact hs
  have hc := coeff_top_eq_zero p Q hQdeg hQs
  have hQd : Q.natDegree + 2 ≤ p := by
    by_contra hcon
    have : Q.natDegree = p - 1 := by omega
    by_cases hQ0 : Q = 0
    · rw [hQ0] at this; simp at this; omega
    have := leadingCoeff_ne_zero.mpr hQ0
    rw [leadingCoeff, ‹Q.natDegree = p - 1›] at this
    exact this hc
  have key : H ^ p = Q.comp (X + yy p) + yy p ^ p * T ^ p := by
    rw [hHQ, add_pow_char, mul_pow, ← ZMod.expand_card, expand_eq_comp_X_pow]
    congr 2; simp [yy]
  rw [key]
  exact Submodule.add_mem _ (comp_mem p Q hQd) (ypT_mem p _)

end Fp



/-- The `m`-th forward difference at `0` of an integer polynomial, as an explicit sum. -/
def fd (m : ℕ) (H : ℤ[X]) : ℤ :=
  ∑ r ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - r) * m.choose r) * H.eval (r : ℤ)

theorem fd_add (m : ℕ) (A B : ℤ[X]) : fd m (A + B) = fd m A + fd m B := by
  simp [fd, mul_add, Finset.sum_add_distrib]

theorem fd_smul (m : ℕ) (c : ℤ) (A : ℤ[X]) : fd m (c • A) = c * fd m A := by
  simp only [fd, eval_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => by ring)

theorem fd_zero (m : ℕ) : fd m 0 = 0 := by simp [fd]


theorem fd_dp (m e : ℕ) : fd m (descPochhammer ℤ e) = if m = e then (m.factorial : ℤ) else 0 := by
  have h1 := fwdDiff_iter_choose_zero e m
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have hev : ∀ r : ℕ, (descPochhammer ℤ e).eval (r : ℤ) = (e.factorial : ℤ) * (r.choose e : ℤ) := by
    intro r
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  unfold fd
  simp_rw [hev]
  have : ∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) *
      ((e.factorial : ℤ) * (r.choose e : ℤ)) = (e.factorial : ℤ) * (if m = e then 1 else 0) := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [zero_add, smul_eq_mul, mul_one]
    ring
  rw [this]
  split_ifs with h
  · subst h; ring
  · ring

theorem fd_factorial_dvd (m : ℕ) (H : ℤ[X]) : (m.factorial : ℤ) ∣ fd m H := by
  have hH := mem_span_univ H
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, _, rfl⟩ := hx
    rw [fd_dp]; split_ifs <;> simp
  | zero => simp [fd_zero]
  | add x y _ _ hx hy => rw [fd_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [fd_smul]; exact Dvd.dvd.mul_left hx a

theorem fd_vanish (m : ℕ) (S : Set ℕ) (hm : m ∉ S) (H : ℤ[X])
    (hH : H ∈ Submodule.span ℤ ((fun i => descPochhammer ℤ i) '' S)) : fd m H = 0 := by
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    rw [fd_dp, if_neg]; rintro rfl; exact hm he
  | zero => exact fd_zero m
  | add x y _ _ hx hy => rw [fd_add, hx, hy, add_zero]
  | smul a x _ hx => rw [fd_smul, hx, mul_zero]

section Fp2

variable (p : ℕ) [hp : Fact p.Prime]

theorem lift_span (S : Set ℕ) (h : (ZMod p)[X])
    (hh : h ∈ Submodule.span (ZMod p) ((fun i => descPochhammer (ZMod p) i) '' S)) :
    ∃ E ∈ Submodule.span ℤ ((fun i => descPochhammer ℤ i) '' S),
      E.map (Int.castRingHom (ZMod p)) = h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨descPochhammer ℤ e, Submodule.subset_span ⟨e, he, rfl⟩, descPochhammer_map _ e⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨E1, h1, e1⟩ := hx
    obtain ⟨E2, h2, e2⟩ := hy
    exact ⟨E1 + E2, Submodule.add_mem _ h1 h2, by rw [Polynomial.map_add, e1, e2]⟩
  | smul a x _ hx =>
    obtain ⟨E1, h1, e1⟩ := hx
    refine ⟨(a.val : ℤ) • E1, Submodule.smul_mem _ _ h1, ?_⟩
    rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, e1, Polynomial.map_C, Polynomial.smul_eq_C_mul]
    simp

theorem pow_dvd_fact (a : ℕ) : p ^ a ∣ (a * p).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp1 := hp.out.one_le
    have e : (a + 1) * p = (a * p + p - 1) + 1 := by rw [add_mul, one_mul]; omega
    rw [e, Nat.factorial_succ, pow_succ']
    refine mul_dvd_mul ⟨a + 1, by rw [← e]; ring⟩ (ih.trans (Nat.factorial_dvd_factorial (by omega)))

theorem sum_zmod_eq_range (f : ZMod p → ZMod p) :
    ∑ a : ZMod p, f a = ∑ r ∈ Finset.range p, f (r : ZMod p) := by
  symm
  refine Finset.sum_nbij' (fun r => (r : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro a _; simp [ZMod.val_lt a]
  · intro r hr; exact ZMod.val_cast_of_lt (by simpa using hr)
  · intro a _; simp
  · intro r _; rfl

theorem not_mem_Sgood (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) : k * (p - 1) ∉ Sgood p := by
  have hp1 := hp.out.one_le
  have hm : k * (p - 1) = (p - k) + p * (k - 1) := by
    zify [hp1, hk1, hkp]; ring
  rintro (⟨a, t, h, hat⟩ | h)
  · have h1 : k * (p - 1) / p = a ∧ k * (p - 1) % p = t :=
      (Nat.div_mod_unique hp.out.pos).mpr ⟨by rw [h]; ring, by omega⟩
    have h2 : k * (p - 1) / p = k - 1 ∧ k * (p - 1) % p = p - k :=
      (Nat.div_mod_unique hp.out.pos).mpr ⟨hm.symm, by omega⟩
    omega
  · have : k * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ hkp
    have : p * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
    omega

theorem core_poly (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (G : ℤ[X])
    (hs : (p : ℤ) ∣ ∑ r ∈ Finset.range p, G.eval (r : ℤ)) :
    (p : ℤ) ^ k ∣ fd (k * (p - 1)) (G ^ p) := by
  set φ := Int.castRingHom (ZMod p)
  have hsum : ∑ a : ZMod p, (G.map φ).eval a = 0 := by
    rw [sum_zmod_eq_range]
    have : ∀ r : ℕ, (G.map φ).eval (r : ZMod p) = φ (G.eval (r : ℤ)) := by
      intro r
      rw [← Polynomial.eval₂_hom, Polynomial.eval_map]; simp [φ]
    simp_rw [this, ← map_sum]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  have hW := frob_mem p (G.map φ) hsum
  rw [← Polynomial.map_pow] at hW
  obtain ⟨E, hE, hEmap⟩ := lift_span p (Sgood p) _ hW
  have hdvd : Polynomial.C (p : ℤ) ∣ G ^ p - E := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have : ((G ^ p - E).map φ).coeff i = 0 := by
      rw [Polynomial.map_sub, hEmap, sub_self, coeff_zero]
    rw [Polynomial.coeff_map] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  obtain ⟨K, hK⟩ := hdvd
  have hGE : G ^ p = E + (p : ℤ) • K := by
    rw [Polynomial.smul_eq_C_mul, ← hK]; ring
  rw [hGE, fd_add, fd_vanish _ _ (not_mem_Sgood p k hk1 hkp) E hE, zero_add, fd_smul]
  have h1 : (p : ℤ) ^ (k - 1) ∣ ((k * (p - 1)).factorial : ℤ) := by
    have hp1 := hp.out.one_le
    have hle : (k - 1) * p ≤ k * (p - 1) := by
      have : k * (p - 1) = (p - k) + p * (k - 1) := by zify [hp1, hk1, hkp]; ring
      rw [this, mul_comm]; omega
    exact_mod_cast (pow_dvd_fact p (k - 1)).trans (Nat.factorial_dvd_factorial hle)
  have : (p : ℤ) ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  exact mul_dvd_mul_left _ (h1.trans (fd_factorial_dvd _ K))




theorem iter_eq_sum (g : ℤ → ℤ) (m : ℕ) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[m] g n = ∑ r ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - r) * m.choose r) * g (n + r) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp


theorem newton (g : ℤ → ℤ) (n : ℤ) (r m : ℕ) (hr : r ≤ m) :
    g (n + r) = ∑ j ∈ Finset.range (m + 1), (r.choose j : ℤ) * (fwdDiff (1 : ℤ))^[j] g n := by
  have := shift_eq_sum_fwdDiff_iter (1 : ℤ) g r n
  simp only [nsmul_eq_mul, mul_one] at this
  rw [this]
  have hsub := Finset.range_subset_range.mpr (by omega : r + 1 ≤ m + 1)
  symm
  rw [← Finset.sum_subset hsub (f := fun j => (r.choose j : ℤ) * (fwdDiff (1 : ℤ))^[j] g n) ?_]
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [Nat.choose_eq_zero_of_lt (by omega : r < j)]

theorem fact_dvd (j : ℕ) (d : ℤ) (hd : (p : ℤ) ^ (j / (p - 1)) ∣ d) (L : ℕ)
    (hL : j.factorial / p ^ (j.factorial.factorization p) ∣ L) :
    (j.factorial : ℤ) ∣ L * d := by
  have hv : j.factorial.factorization p ≤ j / (p - 1) := by
    rw [Nat.factorization_def _ hp.out]
    have := sub_one_mul_padicValNat_factorial (p := p) j
    rw [Nat.le_div_iff_mul_le (by have := hp.out.two_le; omega), mul_comm]
    omega
  have h1 : ((p ^ (j.factorial.factorization p) : ℕ) : ℤ) ∣ d := by
    push_cast
    exact (pow_dvd_pow _ hv).trans hd
  have h2 : ((j.factorial / p ^ (j.factorial.factorization p) : ℕ) : ℤ) ∣ (L : ℤ) := by
    exact_mod_cast hL
  have e := Nat.ordProj_mul_ordCompl_eq_self j.factorial p
  have : (j.factorial : ℤ) = ((p ^ (j.factorial.factorization p) : ℕ) : ℤ) *
      ((j.factorial / p ^ (j.factorial.factorization p) : ℕ) : ℤ) := by
    exact_mod_cast e.symm
  rw [this, mul_comm (L : ℤ)]
  exact mul_dvd_mul h1 h2


theorem core (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (f : ℤ → ℤ) (n : ℤ)
    (hd : ∀ j ≤ k * (p - 1), (p : ℤ) ^ (j / (p - 1)) ∣ (fwdDiff (1 : ℤ))^[j] f n)
    (hs : (p : ℤ) ∣ ∑ r ∈ Finset.range p, f (n + r)) :
    (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] (fun x => f x ^ p) n := by
  set m := k * (p - 1) with hm
  have hp1 := hp.out.one_le
  have hpm : p - 1 ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ hk1
  set L : ℕ := m.factorial / p ^ (m.factorial.factorization p) with hLdef
  have hLcop : Nat.Coprime p L := Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero m)
  have hdiv : ∀ j ∈ Finset.range (m + 1), (j.factorial : ℤ) ∣ L * (fwdDiff (1 : ℤ))^[j] f n := by
    intro j hj
    simp only [Finset.mem_range] at hj
    exact fact_dvd p j _ (hd j (by omega)) L
      (Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial (by omega)) p)
  set G : ℤ[X] := ∑ j ∈ Finset.range (m + 1),
    C ((L * (fwdDiff (1 : ℤ))^[j] f n) / (j.factorial : ℤ)) * descPochhammer ℤ j with hG
  have hGe : ∀ r : ℕ, r ≤ m → G.eval (r : ℤ) = L * f (n + r) := by
    intro r hr
    rw [hG, eval_finset_sum, newton f n r m hr, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have := Int.ediv_mul_cancel (hdiv j hj)
    calc L * (fwdDiff (1 : ℤ))^[j] f n / (j.factorial : ℤ) * ((j.factorial : ℤ) * (r.choose j : ℤ))
        = (L * (fwdDiff (1 : ℤ))^[j] f n / (j.factorial : ℤ) * (j.factorial : ℤ)) * (r.choose j : ℤ) := by ring
      _ = _ := by rw [this]; ring
  have hsG : (p : ℤ) ∣ ∑ r ∈ Finset.range p, G.eval (r : ℤ) := by
    rw [Finset.sum_congr rfl (fun r hr => hGe r (by simp at hr; omega)), ← Finset.mul_sum]
    exact Dvd.dvd.mul_left hs _
  have hc := core_poly p k hk1 hkp G hsG
  have hfd : fd m (G ^ p) = (fwdDiff (1 : ℤ))^[m] (fun x => f x ^ p) n * (L : ℤ) ^ p := by
    rw [iter_eq_sum, fd, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    simp only [Finset.mem_range] at hr
    rw [eval_pow, hGe r (by omega), mul_pow]; ring
  rw [hfd] at hc
  have hcop : IsCoprime ((p : ℤ) ^ k) ((L : ℤ) ^ p) := by
    have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow k p hLcop)
    push_cast at this; exact this
  exact hcop.dvd_of_dvd_mul_right hc



end Fp2

/-- Polynomials in the shift operator acting on rational sequences. -/
noncomputable def T (A : ℤ[X]) : Module.End ℤ (ℤ → ℚ) := Polynomial.aeval (shiftₗ ℤ ℚ (1 : ℤ)) A

theorem T_apply (A : ℤ[X]) (g : ℤ → ℚ) (n : ℤ) :
    T A g n = ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i : ℚ) * g (n + i) := by
  have hA := A.as_sum_range' (A.natDegree + 1) (Nat.lt_succ_self _)
  have hT : T A g n = T (∑ i ∈ Finset.range (A.natDegree + 1), monomial i (A.coeff i)) g n :=
    congrArg (fun B => T B g n) hA
  rw [hT, T, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [aeval_monomial, Module.End.mul_apply]
  simp [Algebra.algebraMap_eq_smul_one, shiftₗ_pow_apply, zsmul_eq_mul]

theorem T_mul (A B : ℤ[X]) (g : ℤ → ℚ) : T (A * B) g = T A (T B g) := by
  rw [T, map_mul, Module.End.mul_apply]; rfl

theorem T_comm (A B : ℤ[X]) (g : ℤ → ℚ) : T A (T B g) = T B (T A g) := by
  rw [← T_mul, mul_comm, T_mul]

theorem T_one (g : ℤ → ℚ) : T 1 g = g := by simp [T]

theorem T_X_pow (i : ℕ) (g : ℤ → ℚ) (n : ℤ) : T (X ^ i) g n = g (n + i) := by
  rw [T, map_pow, aeval_X, shiftₗ_pow_apply]; simp

theorem T_diff (j : ℕ) (g : ℤ → ℚ) : T ((X - 1) ^ j) g = (fwdDiff (1 : ℤ))^[j] g := by
  rw [T, map_pow, map_sub, aeval_X, map_one, shiftₗ, add_sub_cancel_right, ← coe_fwdDiffₗ_pow]

theorem T_smul (A : ℤ[X]) (q : ℚ) (g : ℤ → ℚ) : T A (fun n => q * g n) = fun n => q * T A g n := by
  funext n; simp only [T_apply, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)

theorem T_sub (A : ℤ[X]) (g h : ℤ → ℚ) : T A (g - h) = T A g - T A h := map_sub _ _ _

/-- `g` takes values in `c ℤ`. -/
def PI (c : ℤ) (g : ℤ → ℚ) : Prop := ∀ n, ∃ z : ℤ, g n = c * z

theorem PI_T (c : ℤ) (A : ℤ[X]) (g : ℤ → ℚ) (hg : PI c g) : PI c (T A g) := by
  intro n
  choose z hz using hg
  refine ⟨∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * z (n + i), ?_⟩
  rw [T_apply]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hz]; ring

theorem PI_sub (c : ℤ) (g h : ℤ → ℚ) (hg : PI c g) (hh : PI c h) : PI c (g - h) := by
  intro n; obtain ⟨a, ha⟩ := hg n; obtain ⟨b, hb⟩ := hh n
  exact ⟨a - b, by simp [ha, hb]; ring⟩

theorem PI_add (c : ℤ) (g h : ℤ → ℚ) (hg : PI c g) (hh : PI c h) : PI c (g + h) := by
  intro n; obtain ⟨a, ha⟩ := hg n; obtain ⟨b, hb⟩ := hh n
  exact ⟨a + b, by simp [ha, hb]; ring⟩

section Crit

variable (p : ℕ) [hp : Fact p.Prime]

theorem geom_decomp : ∃ B : ℤ[X],
    ∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i = (X - 1) ^ (p - 1) + C (p : ℤ) * B := by
  set φ := Int.castRingHom (ZMod p)
  have hz : (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i - (X - 1) ^ (p - 1)).map φ = 0 := by
    have h1 : (X - 1 : (ZMod p)[X]) * ((∑ i ∈ Finset.range p, (X : (ZMod p)[X]) ^ i)
        - (X - 1) ^ (p - 1)) = 0 := by
      rw [mul_sub, mul_comm, geom_sum_mul, ← pow_succ', Nat.sub_add_cancel hp.out.one_le,
        sub_pow_char, one_pow, sub_self]
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
    have := (mul_eq_zero.mp h1).resolve_left hne
    simpa [Polynomial.map_sub, Polynomial.map_sum] using this
  have hdvd : C (p : ℤ) ∣ ∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i - (X - 1) ^ (p - 1) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have : ((∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i - (X - 1) ^ (p - 1)).map φ).coeff i = 0 := by
      rw [hz, coeff_zero]
    rw [Polynomial.coeff_map] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  obtain ⟨B, hB⟩ := hdvd
  exact ⟨B, by rw [← hB]; ring⟩

theorem T_geom (g : ℤ → ℚ) (n : ℤ) :
    T (∑ i ∈ Finset.range p, X ^ i) g n = ∑ i ∈ Finset.range p, g (n + i) := by
  rw [T, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_pow, aeval_X, shiftₗ_pow_apply]; simp

theorem avg_eq (g : ℤ → ℚ) : OMA.S_mo_68595.avg p g =
    fun n => (1 / (p : ℚ)) * T (∑ i ∈ Finset.range p, X ^ i) g n := by
  funext n
  rw [OMA.S_mo_68595.avg, T_geom]
  ring

theorem T_Phi (g : ℤ → ℚ) (n : ℤ) :
    T (∑ i ∈ Finset.range p, X ^ i) g n = p * OMA.S_mo_68595.avg p g n := by
  rw [avg_eq]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp

/-- Integrality of averages gives divisibility of differences. -/
theorem crit1 (l : ℕ) (g : ℤ → ℚ)
    (hg : ∀ i ≤ l, PI 1 ((OMA.S_mo_68595.avg p)^[i] g)) :
    ∀ k i, i + k ≤ l → PI ((p : ℤ) ^ k) (T (((X - 1) ^ (p - 1)) ^ k) ((OMA.S_mo_68595.avg p)^[i] g)) := by
  obtain ⟨B, hB⟩ := geom_decomp p
  intro k
  induction k with
  | zero =>
    intro i hi; simp only [pow_zero, T_one]; exact hg i (by omega)
  | succ k ih =>
    intro i hi
    set gi := (OMA.S_mo_68595.avg p)^[i] g
    set gi1 := (OMA.S_mo_68595.avg p)^[i + 1] g
    have hstep : T ((X - 1) ^ (p - 1)) gi = fun n => (p : ℚ) * (gi1 - T B gi) n := by
      funext n
      have e1 := T_Phi p gi n
      rw [hB] at e1
      have e2 : T ((X - 1) ^ (p - 1) + C (p : ℤ) * B) gi n =
          T ((X - 1) ^ (p - 1)) gi n + p * T B gi n := by
        rw [T, map_add]
        simp only [LinearMap.add_apply, Pi.add_apply]
        rw [← T, ← T, T_mul]
        simp [T, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul]
      have e3 : gi1 n = OMA.S_mo_68595.avg p gi n := by
        simp only [gi1, gi, Function.iterate_succ_apply']
      rw [e2] at e1
      simp only [Pi.sub_apply]
      rw [e3]; linarith
    rw [show ((X - 1 : ℤ[X]) ^ (p - 1)) ^ (k + 1) = ((X - 1) ^ (p - 1)) ^ k * (X - 1) ^ (p - 1)
      from pow_succ _ _, T_mul, hstep, T_smul, T_sub, T_comm _ B]
    have h1 := ih (i + 1) (by omega)
    have h2 := PI_T _ B _ (ih i (by omega))
    have h3 := PI_sub _ _ _ h1 h2
    intro n
    obtain ⟨z, hz⟩ := h3 n
    refine ⟨z, ?_⟩
    beta_reduce
    rw [hz]; push_cast; ring

/-- Divisibility of differences gives integrality of averages. -/
theorem crit2 (l : ℕ) (g : ℤ → ℚ)
    (hg : ∀ j ≤ l, PI ((p : ℤ) ^ j) (T (((X - 1) ^ (p - 1)) ^ j) g)) :
    ∀ k j, j + k ≤ l → PI ((p : ℤ) ^ j) (T (((X - 1) ^ (p - 1)) ^ j) ((OMA.S_mo_68595.avg p)^[k] g)) := by
  obtain ⟨B, hB⟩ := geom_decomp p
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro k
  induction k with
  | zero => intro j hj; exact hg j (by omega)
  | succ k ih =>
    intro j hj
    set gk := (OMA.S_mo_68595.avg p)^[k] g
    have hstep : (OMA.S_mo_68595.avg p)^[k + 1] g =
        (fun n => (1 / (p : ℚ)) * T ((X - 1) ^ (p - 1)) gk n) + T B gk := by
      funext n
      rw [Function.iterate_succ_apply', avg_eq, hB]
      simp only [Pi.add_apply]
      have e2 : T ((X - 1) ^ (p - 1) + C (p : ℤ) * B) gk n =
          T ((X - 1) ^ (p - 1)) gk n + p * T B gk n := by
        rw [T, map_add]
        simp only [LinearMap.add_apply, Pi.add_apply]
        rw [← T, ← T, T_mul]
        simp [T, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul]
      rw [e2]; field_simp
    rw [hstep, map_add, T_smul]
    refine PI_add _ _ _ ?_ ?_
    · intro n
      obtain ⟨z, hz⟩ := ih (j + 1) (by omega) n
      refine ⟨z, ?_⟩
      beta_reduce
      rw [← T_mul, ← pow_succ, hz]; push_cast; field_simp; ring
    · rw [T_comm]; exact PI_T _ B _ (ih j (by omega))

end Crit

theorem cast_iter (f : ℤ → ℤ) (j : ℕ) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[j] (fun x => (f x : ℚ)) n = (((fwdDiff (1 : ℤ))^[j] f n : ℤ) : ℚ) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : fwdDiff (1 : ℤ) (fun x => (f x : ℚ)) = fun x => ((fwdDiff (1 : ℤ) f x : ℤ) : ℚ) := by
      funext x; simp [fwdDiff]
    rw [this, ih]

end OMA.X_mo_68595

open OMA.X_mo_68595 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_68595.main := by
  intro p hp l hl f hf
  have : Fact p.Prime := ⟨hp⟩
  have hp1 := hp.one_le
  -- integrality of the averages of f, as `PI 1`
  have hfI : ∀ i ≤ l, PI 1 ((OMA.S_mo_68595.avg p)^[i] (fun m => (f m : ℚ))) := by
    intro i hi n
    obtain ⟨z, hz⟩ := hf i hi n
    exact ⟨z, by rw [hz]; simp⟩
  have c1 := crit1 p l _ hfI
  -- divisibility of the differences of f
  have hd : ∀ j ≤ l * (p - 1), ∀ n, (p : ℤ) ^ (j / (p - 1)) ∣ (fwdDiff (1 : ℤ))^[j] f n := by
    intro j hj n
    have hp2 : 0 < p - 1 := by have := hp.two_le; omega
    have hk : j / (p - 1) ≤ l := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hj)
    have h0 := c1 (j / (p - 1)) 0 (by omega)
    simp only [Function.iterate_zero, id] at h0
    have hsplit : j = j % (p - 1) + (p - 1) * (j / (p - 1)) := (Nat.mod_add_div j (p - 1)).symm
    have hT : T ((X - 1) ^ j) (fun m => (f m : ℚ)) =
        T ((X - 1) ^ (j % (p - 1))) (T (((X - 1) ^ (p - 1)) ^ (j / (p - 1))) (fun m => (f m : ℚ))) := by
      rw [← T_mul, ← pow_mul, ← pow_add, ← hsplit]
    have h1 := PI_T _ ((X - 1) ^ (j % (p - 1))) _ h0
    rw [← hT, T_diff] at h1
    obtain ⟨z, hz⟩ := h1 n
    rw [cast_iter] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  -- the sums of f over windows of length p
  have hs : ∀ n, 1 ≤ l → (p : ℤ) ∣ ∑ r ∈ Finset.range p, f (n + r) := by
    intro n hl1
    obtain ⟨z, hz⟩ := hf 1 hl1 n
    simp only [Function.iterate_one, OMA.S_mo_68595.avg] at hz
    refine ⟨z, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [div_eq_iff hp0] at hz
    have : ((∑ r ∈ Finset.range p, f (n + r) : ℤ) : ℚ) = ((p * z : ℤ) : ℚ) := by
      push_cast; rw [hz]; ring
    exact_mod_cast this
  -- divisibility of the differences of f ^ p
  have hdp : ∀ k ≤ l, PI ((p : ℤ) ^ k) (T (((X - 1) ^ (p - 1)) ^ k) (fun m => ((f m ^ p : ℤ) : ℚ))) := by
    intro k hk n
    rw [← pow_mul, T_diff, cast_iter]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact ⟨f n ^ p, by simp⟩
    have := core p k hk1 (hk.trans hl) f n
      (fun j hj => hd j (hj.trans (Nat.mul_le_mul_right _ hk)) n) (hs n (by omega))
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    rw [mul_comm (p - 1) k]
    exact_mod_cast hz
  have c2 := crit2 p l _ hdp
  intro k hk n
  obtain ⟨z, hz⟩ := c2 k 0 (by omega) n
  refine ⟨z, ?_⟩
  simpa [T_one] using hz
