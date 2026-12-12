import OMAStatements.S_mo_226691
import Mathlib.Tactic

/-
Crux. For every commutative ring K, every m r n : ℕ, and every
F : MvPolynomial (Fin 6) K with IsBihomog m r F, let D := eulerPolar and let
U G := X 0 * pderiv 3 G + X 1 * pderiv 4 G + X 2 * pderiv 5 G
for every G : MvPolynomial (Fin 6) K. With powers denoting iteration,
D (U^[n+1] F) = U^[n+1] (D F) + (((n : K) + 1) * ((r : K) - m - n)) • U^[n] F.
-/

open OMA.S_mo_226691 MvPolynomial

private abbrev P (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

private def idx (s : Bool) (i : Fin 3) : Fin 6 :=
  ⟨i.val + if s then 3 else 0, by cases s <;> simp <;> omega⟩

private def deg (s : Bool) (e : Fin 6 →₀ ℕ) : ℕ :=
  e (idx s 0) + e (idx s 1) + e (idx s 2)

private def graded {K : Type*} [CommRing K] (s : Bool) (m r : ℕ) (F : P K) : Prop :=
  ∀ e ∈ F.support, deg s e = m ∧ deg (!s) e = r

private theorem graded_swap {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (h : graded s m r F) : graded (!s) r m F := by
  intro e he
  simpa using (h e he).symm

private theorem graded_zero {K : Type*} [CommRing K] (s : Bool) (m r : ℕ) :
    graded s m r (0 : P K) := by
  simp [graded]

private theorem graded_add {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F G : P K} (hF : graded s m r F) (hG : graded s m r G) :
    graded s m r (F + G) := by
  intro e he
  rcases Finset.mem_union.mp (support_add he) with he | he
  · exact hF e he
  · exact hG e he

private theorem graded_smul {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) (c : K) : graded s m r (c • F) := by
  intro e he
  apply hF e
  contrapose! he
  simp [mem_support_iff] at he ⊢
  simp [he]

private theorem graded_sum {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {ι : Type*} {S : Finset ι} {f : ι → P K} (hf : ∀ i ∈ S, graded s m r (f i)) :
    graded s m r (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (graded_zero (K := K) s m r)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact graded_add (hf i (by simp)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private noncomputable def move {K : Type*} [CommRing K] (j i : Fin 6) :
    Derivation K (P K) (P K) := (X j : P K) • pderiv i

private theorem move_apply {K : Type*} [CommRing K] (j i : Fin 6) (F : P K) :
    move j i F = X j * pderiv i F := by
  rw [move, Derivation.smul_apply, smul_eq_mul]

private noncomputable def E {K : Type*} [CommRing K] (s : Bool) : Derivation K (P K) (P K) :=
  move (idx (!s) 0) (idx s 0) + move (idx (!s) 1) (idx s 1) +
    move (idx (!s) 2) (idx s 2)

private theorem euler_eq {K : Type*} [CommRing K] (F : P K) :
    eulerPolar F = E false F := by
  simp only [E, Derivation.add_apply, move_apply]
  rfl

private theorem idx_le_deg (s : Bool) (i : Fin 3) (e : Fin 6 →₀ ℕ) :
    e (idx s i) ≤ deg s e := by
  fin_cases i
  · change e (idx s 0) ≤ deg s e
    unfold deg
    omega
  · change e (idx s 1) ≤ deg s e
    unfold deg
    omega
  · change e (idx s 2) ≤ deg s e
    unfold deg
    omega

private theorem moved_deg (s : Bool) (i : Fin 3) (e : Fin 6 →₀ ℕ)
    (hi : e (idx s i) ≠ 0) :
    let e' := Finsupp.single (idx (!s) i) 1 + (e - Finsupp.single (idx s i) 1)
    deg s e' = deg s e - 1 ∧ deg (!s) e' = deg (!s) e + 1 := by
  cases s <;> fin_cases i <;>
    simp [deg, idx, Finsupp.add_apply, Finsupp.tsub_apply] at * <;> omega

private theorem move_shift_monomial {K : Type*} [CommRing K] (s : Bool) (i : Fin 3)
    (e : Fin 6 →₀ ℕ) (c : K) :
    graded s (deg s e - 1) (deg (!s) e + 1)
      (move (idx (!s) i) (idx s i) (monomial e c)) := by
  rw [move_apply, pderiv_monomial]
  by_cases hi : e (idx s i) = 0
  · simpa [hi] using graded_zero (K := K) s (deg s e - 1) (deg (!s) e + 1)
  · rw [X, monomial_mul]
    intro f hf
    have he := Finset.mem_singleton.mp (support_monomial_subset hf)
    rw [he]
    exact moved_deg s i e hi

private theorem E_shift {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) : graded s (m - 1) (r + 1) (E s F) := by
  have hsum : E s F = ∑ e ∈ F.support, E s (monomial e (coeff e F)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  apply graded_sum
  intro e he
  obtain ⟨hm, hr⟩ := hF e he
  rw [← hm, ← hr]
  simp only [E, Derivation.add_apply]
  exact graded_add (graded_add (move_shift_monomial s 0 e _) (move_shift_monomial s 1 e _))
    (move_shift_monomial s 2 e _)

private theorem E_zero {K : Type*} [CommRing K] {s : Bool} {r : ℕ}
    {F : P K} (hF : graded s 0 r F) : E s F = 0 := by
  calc
    E s F = E s (∑ e ∈ F.support, monomial e (coeff e F)) := by rw [← F.as_sum]
    _ = ∑ e ∈ F.support, E s (monomial e (coeff e F)) := by rw [map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hz (i : Fin 3) : e (idx s i) = 0 :=
        Nat.eq_zero_of_le_zero ((idx_le_deg s i e).trans (le_of_eq (hF e he).1))
      simp [E, Derivation.add_apply, move_apply, pderiv_monomial, hz]

private noncomputable def diag {K : Type*} [CommRing K] (s : Bool) :
    Derivation K (P K) (P K) :=
  move (idx s 0) (idx s 0) + move (idx s 1) (idx s 1) + move (idx s 2) (idx s 2)

private theorem diag_act {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) : diag s F = (m : K) • F := by
  have hm (e : Fin 6 →₀ ℕ) (he : e ∈ F.support) :
      diag s (monomial e (coeff e F)) = (m : K) • monomial e (coeff e F) := by
    simp only [diag, Derivation.add_apply, move_apply, X_mul_pderiv_monomial,
      ← add_nsmul, Nat.cast_smul_eq_nsmul]
    change deg s e • _ = _
    rw [(hF e he).1]
  calc
    diag s F = diag s (∑ e ∈ F.support, monomial e (coeff e F)) := by rw [← F.as_sum]
    _ = ∑ e ∈ F.support, (m : K) • monomial e (coeff e F) := by
      rw [map_sum]
      exact Finset.sum_congr rfl hm
    _ = (m : K) • F := by rw [← Finset.smul_sum, ← F.as_sum]

private theorem comm_on_X {K : Type*} [CommRing K] (s : Bool) (i : Fin 6) :
    E s (E (!s) (X i : P K)) - E (!s) (E s (X i)) =
      diag (!s) (X i) - diag s (X i) := by
  cases s <;> fin_cases i <;>
    simp [E, diag, idx, Derivation.add_apply, move_apply, pderiv_X]

private theorem comm_diag {K : Type*} [CommRing K] (s : Bool) (F : P K) :
    E s (E (!s) F) - E (!s) (E s F) = diag (!s) F - diag s F := by
  let D : Derivation K (P K) (P K) := E s
  let U : Derivation K (P K) (P K) := E (!s)
  let H : Derivation K (P K) (P K) := diag (!s) - diag s
  change D (U F) - U (D F) = H F
  induction F using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add] at *
    linear_combination hp + hq
  | mul_X p i hp =>
    have hi : D (U (X i)) - U (D (X i)) = H (X i) := comm_on_X s i
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    linear_combination p * hi + X i * hp

private theorem comm_weight {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) :
    E s (E (!s) F) = E (!s) (E s F) + ((r : K) - (m : K)) • F := by
  have h := comm_diag s F
  rw [diag_act (graded_swap hF), diag_act hF, ← sub_smul] at h
  exact eq_add_of_sub_eq' h

private noncomputable def epow {K : Type*} [CommRing K] (s : Bool) : ℕ → P K → P K
  | 0, F => F
  | n + 1, F => E s (epow s n F)

private theorem epow_zero {K : Type*} [CommRing K] (s : Bool) (F : P K) :
    epow s 0 F = F := rfl

private theorem epow_succ {K : Type*} [CommRing K] (s : Bool) (n : ℕ) (F : P K) :
    epow s (n + 1) F = E s (epow s n F) :=
  rfl

private theorem epow_apply_zero {K : Type*} [CommRing K] (s : Bool) (n : ℕ) :
    epow s n (0 : P K) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epow_succ, ih, map_zero]

private theorem epow_shift {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) (n : ℕ) :
    graded s (m - n) (r + n) (epow s n F) := by
  induction n with
  | zero => simpa [epow_zero] using hF
  | succ n ih =>
    rw [epow_succ, show m - (n + 1) = (m - n) - 1 by omega]
    exact E_shift ih

private theorem epow_nil {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) {n : ℕ} (hn : m < n) :
    epow s n F = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [epow_succ]
    apply E_zero
    simpa [show m - n = 0 by omega] using epow_shift hF n

private theorem comm_epow_step {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) (n : ℕ) :
    E s (E (!s) (epow (!s) n F)) =
      E (!s) (E s (epow (!s) n F)) + ((r : K) - m - 2 * n) • epow (!s) n F := by
  by_cases hn : n ≤ r
  · have h := comm_weight (graded_swap (epow_shift (graded_swap hF) n))
    simp only [Bool.not_not] at h
    rw [h]
    congr 1
    congr 1
    push_cast [Nat.cast_sub hn]
    ring
  · rw [epow_nil (graded_swap hF) (by omega), map_zero, map_zero, map_zero, smul_zero,
      add_zero]

private theorem comm_epow {K : Type*} [CommRing K] {s : Bool} {m r : ℕ}
    {F : P K} (hF : graded s m r F) (n : ℕ) :
    E s (epow (!s) (n + 1) F) =
      epow (!s) (n + 1) (E s F) +
        (((n : K) + 1) * ((r : K) - m - n)) • epow (!s) n F := by
  induction n with
  | zero => simpa [epow_succ, epow_zero] using comm_weight hF
  | succ n ih =>
    rw [epow_succ (!s) (n + 1) F, comm_epow_step hF (n + 1), ih,
      map_add, Derivation.map_smul, ← epow_succ, ← epow_succ, add_assoc, ← add_smul]
    congr 1
    congr 1
    push_cast
    ring

private theorem comm_factor_ne {K : Type*} [Field K] [CharZero K] {m r n : ℕ}
    (h : r ≠ m + n) : ((n : K) + 1) * ((r : K) - m - n) ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero n
  · intro hz
    have he : (r : K) = ((m + n : ℕ) : K) := by
      apply sub_eq_zero.mp
      simpa only [Nat.cast_add, sub_sub] using hz
    exact h (Nat.cast_injective he)

private theorem polar_inj {K : Type*} [Field K] [CharZero K] {m r : ℕ} {F : P K}
    (hF : graded false m r F) (hlt : r < m) (h : E false F = 0) : F = 0 := by
  have descend (n : ℕ) : epow true n F = 0 → F = 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hz
      apply ih
      have hc := comm_epow hF n
      change E false (epow true (n + 1) F) =
        epow true (n + 1) (E false F) +
          (((n : K) + 1) * ((r : K) - m - n)) • epow true n F at hc
      rw [hz, h, epow_apply_zero, map_zero, zero_add] at hc
      exact (smul_eq_zero.mp hc.symm).resolve_left (comm_factor_ne (by omega))
  exact descend (r + 1) (epow_nil (graded_swap hF) (by omega))

private theorem polar_lift_iter {K : Type*} [Field K] [CharZero K] {m r n : ℕ}
    {F : P K} (hF : graded false m r F) (hlt : m + n < r) :
    ∃ H : P K, graded false (m + n + 1) (r - (n + 1)) H ∧
      E false H = epow true n F := by
  induction m using Nat.strong_induction_on generalizing r n F with
  | h m ih =>
    have hU : graded false (m + n + 1) (r - (n + 1)) (epow true (n + 1) F) := by
      have h := graded_swap (epow_shift (graded_swap hF) (n + 1))
      simpa [Nat.add_assoc] using h
    have aux : ∃ H : P K, graded false (m + n + 1) (r - (n + 1)) H ∧
        E false H = epow true (n + 1) (E false F) := by
      by_cases hm : m = 0
      · subst m
        exact ⟨0, graded_zero _ _ _, by rw [E_zero hF, epow_apply_zero, map_zero]⟩
      · obtain ⟨H, hH, h⟩ := ih (m - 1) (by omega) (E_shift hF) (by omega : m - 1 + (n + 1) < r + 1)
        refine ⟨H, ?_, h⟩
        rwa [show m - 1 + (n + 1) + 1 = m + n + 1 by omega,
          show r + 1 - (n + 1 + 1) = r - (n + 1) by omega] at hH
    obtain ⟨H, hH, hHE⟩ := aux
    let c : K := ((n : K) + 1) * ((r : K) - m - n)
    have hc : c ≠ 0 := comm_factor_ne (by omega)
    let U := epow true (n + 1) F
    refine ⟨c⁻¹ • (U + (-1 : K) • H),
      graded_smul (graded_add hU (graded_smul hH _)) _, ?_⟩
    have hcomm : E false U = E false H + c • epow true n F := by
      rw [hHE]
      exact comm_epow hF n
    rw [Derivation.map_smul, map_add, Derivation.map_smul, hcomm, neg_smul, one_smul]
    rw [add_comm (E false H), add_assoc, add_neg_cancel, add_zero, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

private theorem polar_bihom {K : Type*} [CommRing K] {m r : ℕ} {F : P K}
    (hF : IsBihomog m r F) : IsBihomog (m - 1) (r + 1) (eulerPolar F) := by
  rw [euler_eq]
  exact E_shift (s := false) hF

private theorem polar_injective {K : Type*} [Field K] [CharZero K] {m r : ℕ}
    (hlt : r < m) (F : P K) (hF : IsBihomog m r F) (h : eulerPolar F = 0) : F = 0 := by
  rw [euler_eq] at h
  exact polar_inj hF hlt h

private theorem polar_surjective {K : Type*} [Field K] [CharZero K] {m r : ℕ}
    (hm : 1 ≤ m) (hr : m ≤ r) (G : P K) (hG : IsBihomog (m - 1) (r + 1) G) :
    ∃ F : P K, IsBihomog m r F ∧ eulerPolar F = G := by
  have hG' : graded false (m - 1) (r + 1) G := hG
  obtain ⟨F, hF, h⟩ := polar_lift_iter (n := 0) hG' (by omega)
  refine ⟨F, ?_, ?_⟩
  · have h' : graded false m r F := by
      simpa [show m - 1 + 1 = m by omega] using hF
    exact h'
  · rwa [euler_eq, ← epow_zero true G]

private theorem h2_cons {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    hom2 (n + 1) x y = x * hom2 n x y + y ^ (n + 1) := by
  unfold hom2
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ']
  ring

private theorem h3_cons {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    hom3 (n + 1) x y z = x * hom3 n x y z + hom2 (n + 1) y z := by
  unfold hom3
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ']
  ring

private theorem h3_mid {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    hom3 (n + 1) x y z = y * hom3 n x y z + hom2 (n + 1) x z := by
  induction n with
  | zero => simp [hom3, hom2, Finset.sum_range_succ]; ring
  | succ n ih =>
    rw [h3_cons (n + 1) x y z, h2_cons (n + 1) y z, h2_cons (n + 1) x z]
    nth_rewrite 1 [ih]
    rw [h3_cons n x y z]
    ring

private theorem h2_even {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    hom2 (2 * (n + 1)) u v = hom2 (n + 1) (u ^ 2) (v ^ 2) +
      (u * v) * hom2 n (u ^ 2) (v ^ 2) := by
  induction n with
  | zero => norm_num [hom2, Finset.sum_range_succ]; ring
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = (2 * (n + 1) + 1) + 1 by omega, h2_cons,
      h2_cons (2 * (n + 1)) u v, ih,
      h2_cons (n + 1) (u ^ 2) (v ^ 2), h2_cons n (u ^ 2) (v ^ 2)]
    ring

private theorem pleth_step {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    hom3 (n + 2) (u ^ 2) (u * v) (v ^ 2) =
      hom2 (2 * (n + 2)) u v + (u * v) ^ 2 * hom3 n (u ^ 2) (u * v) (v ^ 2) := by
  rw [h3_mid (n + 1), h3_mid n, h2_even (n + 1)]
  ring

private theorem pleth_formula {R : Type*} [CommRing R] (a : ℕ) (u v : R) :
    hom3 a (u ^ 2) (u * v) (v ^ 2) =
      ∑ k ∈ Finset.range (a / 2 + 1), (u * v) ^ (2 * k) * hom2 (2 * a - 4 * k) u v := by
  induction a using Nat.twoStepInduction with
  | zero => simp [hom3, hom2]
  | one => norm_num [hom3, hom2, Finset.sum_range_succ]
  | more a ih _ =>
    rw [pleth_step, show (a + 2) / 2 + 1 = (a / 2 + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, Nat.sub_zero, one_mul]
    rw [ih, Finset.mul_sum, add_comm (hom2 (2 * (a + 2)) u v)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [show 2 * (a + 2) - 4 * (k + 1) = 2 * a - 4 * k by omega,
      show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
    ring

private theorem h2_tel {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    (x - y) * hom2 n x y = x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp [hom2]
  | succ n ih =>
    rw [h2_cons, mul_add, mul_left_comm (x - y) x, ih]
    ring

private theorem h3_diff {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    (y - z) * hom3 n x y z = hom2 (n + 1) x y - hom2 (n + 1) x z := by
  induction n with
  | zero => simp [hom3, hom2, Finset.sum_range_succ]
  | succ n ih =>
    rw [h3_cons n, h2_cons (n + 1) x y, h2_cons (n + 1) x z,
      mul_add, mul_left_comm (y - z) x, ih, h2_tel]
    ring

private theorem vand_hom {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    vandermonde3 x y z * hom3 n x y z =
      x ^ (n + 2) * (y - z) - y ^ (n + 2) * (x - z) + z ^ (n + 2) * (x - y) := by
  calc
    _ = (x - z) * ((x - y) * hom2 (n + 1) x y) -
        (x - y) * ((x - z) * hom2 (n + 1) x z) := by
      unfold vandermonde3
      rw [← mul_assoc (x - z), mul_comm (x - z) (x - y), ← mul_assoc (x - y),
        ← mul_sub, ← h3_diff]
      ring
    _ = _ := by
      rw [h2_tel, h2_tel]
      ring

private theorem ker_vand_of_ne {R : Type*} [CommRing R] [IsDomain R]
    (m r : ℕ) (hm : m ≤ r) (x y z : R) (hv : vandermonde3 x y z ≠ 0) :
    vandermonde3 x y z * eulerKerChar m r x y z = weylAlt3 r m 0 x y z := by
  cases m with
  | zero => simpa [eulerKerChar, weylAlt3] using vand_hom r x y z
  | succ m =>
    apply mul_left_cancel₀ hv
    let V := vandermonde3 x y z
    change V * (V * eulerKerChar (m + 1) r x y z) = V * weylAlt3 r (m + 1) 0 x y z
    calc
      _ = (V * hom3 r x y z) * (V * hom3 (m + 1) x y z) -
          (V * hom3 (r + 1) x y z) * (V * hom3 m x y z) := by
        rw [eulerKerChar, if_neg (not_lt_of_ge hm)]
        ring
      _ = _ := by
        dsimp only [V]
        simp only [vand_hom]
        simp only [weylAlt3, vandermonde3, pow_zero, mul_one]
        ring

private theorem map_h2 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (n : ℕ) (x y : A) : f (hom2 n x y) = hom2 n (f x) (f y) := by
  simp [hom2]

private theorem map_h3 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (n : ℕ) (x y z : A) : f (hom3 n x y z) = hom3 n (f x) (f y) (f z) := by
  simp [hom3, map_h2]

private theorem map_ker {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (m r : ℕ) (x y z : A) :
    f (eulerKerChar m r x y z) = eulerKerChar m r (f x) (f y) (f z) := by
  by_cases hn : r < m
  · simp only [eulerKerChar, if_pos hn, map_zero]
  · cases m <;> simp only [eulerKerChar, if_neg hn, map_mul, map_sub, map_h3]

private theorem ker_vand {R : Type*} [CommRing R] (m r : ℕ) (hm : m ≤ r) (x y z : R) :
    vandermonde3 x y z * eulerKerChar m r x y z = weylAlt3 r m 0 x y z := by
  let X₀ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let X₂ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have xne {i j : Fin 3} (h : i ≠ j) :
      (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) - MvPolynomial.X j ≠ 0 :=
    sub_ne_zero.mpr (fun he => h (MvPolynomial.X_injective he))
  have hv : vandermonde3 X₀ X₁ X₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (xne (i := 0) (j := 1) (by decide))
      (xne (i := 0) (j := 2) (by decide))) (xne (i := 1) (j := 2) (by decide))
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y, z]
  have h := congrArg f (ker_vand_of_ne m r hm X₀ X₁ X₂ hv)
  change f (vandermonde3 X₀ X₁ X₂ * eulerKerChar m r X₀ X₁ X₂) =
    f (weylAlt3 r m 0 X₀ X₁ X₂) at h
  simp only [vandermonde3, weylAlt3, map_ker, map_mul, map_sub, map_pow, map_add] at h
  simpa [f, vandermonde3, weylAlt3, X₀, X₁, X₂] using h

private theorem h2_ones (n : ℕ) : hom2 n (1 : ℤ) 1 = (n : ℤ) + 1 := by
  simp [hom2, Nat.cast_add]

private theorem h3_ones (n : ℕ) :
    (2 : ℤ) * hom3 n 1 1 1 = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero => norm_num [hom3, hom2]
  | succ n ih =>
    rw [h3_cons, one_mul, mul_add, ih, h2_ones]
    push_cast
    ring

private theorem ker_dim_double (m r : ℕ) (hm : m ≤ r) :
    (2 : ℤ) * eulerKerChar m r 1 1 1 =
      ((r : ℤ) - m + 1) * ((m : ℤ) + 1) * ((r : ℤ) + 2) := by
  unfold eulerKerChar
  rw [if_neg (not_lt_of_ge hm)]
  cases m with
  | zero => simpa using h3_ones r
  | succ m =>
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    calc
      _ = ((2 : ℤ) * hom3 r 1 1 1) * (2 * hom3 (m + 1) 1 1 1) -
          (2 * hom3 (r + 1) 1 1 1) * (2 * hom3 m 1 1 1) := by ring
      _ = _ := by
        simp only [h3_ones, Nat.cast_add, Nat.cast_one]
        ring

private theorem ker_dim (m r : ℕ) (hm : m ≤ r) :
    eulerKerChar m r (1 : ℤ) 1 1 = (weylDim3 r m 0 : ℤ) := by
  unfold weylDim3
  rw [Int.natCast_ediv]
  push_cast [Nat.cast_sub hm]
  simp only [Nat.sub_zero]
  symm
  apply Int.ediv_eq_of_eq_mul_right (by norm_num : (2 : ℤ) ≠ 0)
  exact (ker_dim_double m r hm).symm

private theorem pleth_restrict {R : Type*} [CommRing R] (a d : ℕ) (x y z : R) :
    h0PlethysmChar a d x y z =
      ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
        (x * y * z) ^ (2 * k) * eulerKerChar (2 * a - 4 * k) (d - 2 * k) x y z := by
  unfold h0PlethysmChar
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hka := Finset.mem_range.mp hk
  by_cases hkd : 2 * a - 2 * k ≤ d
  · have hk' : 2 * k ≤ d := by omega
    rw [if_pos hkd, if_pos hk']
  · rw [if_neg hkd]
    by_cases hk' : 2 * k ≤ d
    · simp only [if_pos hk', eulerKerChar, if_pos (show d - 2 * k < 2 * a - 4 * k by omega), mul_zero]
    · rw [if_neg hk']

private theorem alt_shift {R : Type*} [CommRing R] (r m p : ℕ) (x y z : R) :
    (x * y * z) ^ p * weylAlt3 r m 0 x y z = weylAlt3 (r + p) (m + p) p x y z := by
  simp only [weylAlt3, pow_zero, mul_one, mul_pow, pow_add]
  ring

private theorem pleth_vand {R : Type*} [CommRing R] (a d : ℕ) (x y z : R) :
    vandermonde3 x y z * h0PlethysmChar a d x y z =
      ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
        weylAlt3 d (2 * a - 2 * k) (2 * k) x y z := by
  rw [pleth_restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hka, hkd⟩ := Finset.mem_filter.mp hk
  have hk' := Finset.mem_range.mp hka
  rw [mul_left_comm, ker_vand _ _ (by omega), alt_shift,
    show d - 2 * k + 2 * k = d by omega,
    show 2 * a - 4 * k + 2 * k = 2 * a - 2 * k by omega]

private theorem pleth_dim (a d : ℕ) :
    h0PlethysmChar a d (1 : ℤ) 1 1 =
      ↑(∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
        weylDim3 d (2 * a - 2 * k) (2 * k)) := by
  rw [pleth_restrict, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hka, hkd⟩ := Finset.mem_filter.mp hk
  have hk' := Finset.mem_range.mp hka
  simp only [mul_one, one_pow, one_mul]
  rw [ker_dim _ _ (by omega)]
  congr 1
  simp only [weylDim3, Nat.sub_zero]
  rw [show d - 2 * k - (2 * a - 4 * k) = d - (2 * a - 2 * k) by omega,
    show 2 * a - 4 * k = 2 * a - 2 * k - 2 * k by omega]

private theorem example_indices :
    (Finset.range (1 / 2 + 1)).filter (fun k => 2 * 1 - 2 * k ≤ 4) = {0} := by
  decide

private theorem pleth_example {R : Type*} [CommRing R] (x y z : R) :
    vandermonde3 x y z * h0PlethysmChar 1 4 x y z = weylAlt3 4 2 0 x y z := by
  simpa only [example_indices, Finset.sum_singleton] using pleth_vand 1 4 x y z

private theorem dim_example : h0PlethysmChar 1 4 (1 : ℤ) 1 1 = 27 := by
  rw [pleth_dim, example_indices, Finset.sum_singleton]
  norm_num [weylDim3]

theorem OMA.solution : type_of% @OMA.S_mo_226691.main := by
  refine ⟨?_, ?_, ?_, ?_, pleth_dim, ?_, dim_example⟩
  · intro R _ a u v
    exact pleth_formula a u v
  · intro K _ _ m r
    exact ⟨fun _ hF _ => polar_bihom hF, polar_injective, polar_surjective⟩
  · intro R _ m r hm x y z
    exact ker_vand m r hm x y z
  · intro R _ a d x y z
    exact pleth_vand a d x y z
  · intro R _ x y z
    exact pleth_example x y z
