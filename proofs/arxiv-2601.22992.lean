import OMAStatements.S_arxiv_2601_22992

open scoped BigOperators
open OMA.S_arxiv_2601_22992

namespace Arxiv260122992Proof

/-! ### Part 1: Iterated discrete sums, polynomials, and least periods -/

def iterSum : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, K => f K
  | d + 1, f, K => ∑ m ∈ Finset.range (K + 1), iterSum d f m

lemma iterSum_add (d : ℕ) (f g : ℕ → ℚ) :
    ∀ K : ℕ, iterSum d (fun m => f m + g m) K = iterSum d f K + iterSum d g K := by
  induction d with
  | zero => intro K; rfl
  | succ d ih =>
    intro K
    simp only [iterSum, ih, Finset.sum_add_distrib]

lemma iterSum_const_mul (d : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    ∀ K : ℕ, iterSum d (fun m => a * f m) K = a * iterSum d f K := by
  induction d with
  | zero => intro K; rfl
  | succ d ih =>
    intro K
    simp only [iterSum, ih, Finset.mul_sum]

lemma iterSum_congr {d : ℕ} {f g : ℕ → ℚ} (h : ∀ m, f m = g m) :
    ∀ K : ℕ, iterSum d f K = iterSum d g K := by
  induction d with
  | zero => intro K; exact h K
  | succ d ih =>
    intro K
    simp only [iterSum]
    refine Finset.sum_congr rfl fun m _ => ih m

lemma sum_range_pow_is_poly (r : ℕ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ r + 1 ∧
      ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), (m : ℚ) ^ r = Q.eval (K : ℚ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    choose Q hdeg hval using fun j (hj : j < r) => ih j hj
    let S : Polynomial ℚ :=
      ∑ j ∈ Finset.range r,
        if hj : j < r then Polynomial.C (((r + 1).choose j : ℕ) : ℚ) * Q j hj else 0
    let Qr : Polynomial ℚ :=
      Polynomial.C (1 / ((r + 1 : ℕ) : ℚ)) * ((Polynomial.X + 1) ^ (r + 1) - S)
    refine ⟨Qr, ?_, ?_⟩
    · have hSdeg : S.natDegree ≤ r := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        simp only [hjr, ↓reduceDIte]
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg j hjr).trans (by omega))
      have hXdeg : ((Polynomial.X + (1 : Polynomial ℚ)) ^ (r + 1)).natDegree ≤ r + 1 := by
        have h1 : (Polynomial.X + (1 : Polynomial ℚ)).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        exact (Polynomial.natDegree_pow_le).trans (by nlinarith)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hXdeg (hSdeg.trans (by omega))))
    · intro K
      have htelesc :
          ((K : ℚ) + 1) ^ (r + 1) =
            ∑ m ∈ Finset.range (K + 1), (((m : ℚ) + 1) ^ (r + 1) - (m : ℚ) ^ (r + 1)) := by
        induction K with
        | zero => simp
        | succ K ihK =>
          rw [Finset.sum_range_succ, ← ihK]
          push_cast
          ring
      have hexp : ∀ m : ℕ,
          ((m : ℚ) + 1) ^ (r + 1) - (m : ℚ) ^ (r + 1) =
            ((r + 1 : ℕ) : ℚ) * (m : ℚ) ^ r +
              ∑ j ∈ Finset.range r, (((r + 1).choose j : ℕ) : ℚ) * (m : ℚ) ^ j := by
        intro m
        rw [add_pow]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right]
        have h1 : ∑ x ∈ Finset.range r, (m : ℚ) ^ x * (((r + 1).choose x : ℕ) : ℚ) =
            ∑ x ∈ Finset.range r, (((r + 1).choose x : ℕ) : ℚ) * (m : ℚ) ^ x :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [h1]
        ring
      have hsum :
          ((K : ℚ) + 1) ^ (r + 1) =
            ((r + 1 : ℕ) : ℚ) * (∑ m ∈ Finset.range (K + 1), (m : ℚ) ^ r) + S.eval (K : ℚ) := by
        rw [htelesc]
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp only [S, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        simp only [hjr, ↓reduceDIte, Polynomial.eval_mul, Polynomial.eval_C, ← Finset.mul_sum,
          hval j hjr]
      have hr0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      simp only [Qr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [hsum]
      field_simp [hr0]
      ring

lemma sum_range_poly (P : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ P.natDegree + 1 ∧
      ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), P.eval (m : ℚ) = Q.eval (K : ℚ) := by
  choose Qr hdeg hval using sum_range_pow_is_poly
  let Q : Polynomial ℚ :=
    ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Qr r
  refine ⟨Q, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    have hle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg r).trans (by omega))
  · intro K
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    calc
      ∑ m ∈ Finset.range (K + 1), P.eval (m : ℚ)
          = ∑ m ∈ Finset.range (K + 1),
              ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * (m : ℚ) ^ r := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Polynomial.eval_eq_sum_range]
      _ = ∑ r ∈ Finset.range (P.natDegree + 1),
            P.coeff r * ∑ m ∈ Finset.range (K + 1), (m : ℚ) ^ r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * (Qr r).eval (K : ℚ) := by
            refine Finset.sum_congr rfl fun r _ => by rw [hval r K]

lemma iterSum_poly (d : ℕ) (P : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ P.natDegree + d ∧
      ∀ K : ℕ, iterSum d (fun m => P.eval (m : ℚ)) K = Q.eval (K : ℚ) := by
  induction d with
  | zero => exact ⟨P, by simp, fun _ => rfl⟩
  | succ d ih =>
    rcases ih with ⟨Q, hdeg, hval⟩
    rcases sum_range_poly Q with ⟨Q', hdeg', hval'⟩
    refine ⟨Q', by omega, fun K => ?_⟩
    simp only [iterSum, hval, hval']

lemma hasLeastPeriod_const (c : ℚ) : HasLeastPeriod (fun _ : ℤ => c) 1 := by
  refine ⟨⟨by omega, fun _ => rfl⟩, fun q hq => hq.1⟩

lemma hasLeastPeriod_add_const_mul {f : ℤ → ℚ} {p : ℕ} (a b : ℚ) (hb : b ≠ 0)
    (hf : HasLeastPeriod f p) : HasLeastPeriod (fun k => a + b * f k) p := by
  refine ⟨⟨hf.1.1, fun k => by simp [hf.1.2 k]⟩, ?_⟩
  intro q ⟨hq0, hqper⟩
  refine hf.2 ⟨hq0, fun k => ?_⟩
  have h := hqper k
  have h1 : b * f (k + (q : ℤ)) = b * f k := by linarith
  exact mul_left_cancel₀ hb h1

lemma periodic_int_mul {f : ℤ → ℚ} {p : ℕ} (hf : Function.Periodic f (p : ℤ)) (n k : ℤ) :
    f (k + n * (p : ℤ)) = f k := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : k + ((n : ℤ) + 1) * (p : ℤ) = (k + (n : ℤ) * (p : ℤ)) + (p : ℤ) := by ring
    rw [h1, hf, ih]
  | pred n ih =>
    have h1 : k + (-(n : ℤ) - 1) * (p : ℤ) + (p : ℤ) = k + (-(n : ℤ)) * (p : ℤ) := by ring
    have h2 := hf (k + (-(n : ℤ) - 1) * (p : ℤ))
    rw [h1, ih] at h2
    exact h2.symm

lemma periodic_mod {f : ℤ → ℚ} {p : ℕ} (hf : Function.Periodic f (p : ℤ)) (k : ℤ) :
    f (k % (p : ℤ)) = f k := by
  have h := periodic_int_mul hf (k / (p : ℤ)) (k % (p : ℤ))
  have hdiv : k % (p : ℤ) + k / (p : ℤ) * (p : ℤ) = k := by
    have := Int.mul_ediv_add_emod k (p : ℤ)
    linarith
  rw [hdiv] at h
  exact h.symm

lemma iterSum_ehrEll (p : ℕ) (hp : 1 ≤ p) (d : ℕ) :
    ∃ (P : Polynomial ℚ) (g : ℤ → ℚ),
      P.natDegree ≤ d + 1 ∧ HasLeastPeriod g p ∧
      ∀ K : ℕ, iterSum d (fun m => ((m / p + 1 : ℕ) : ℚ)) K = P.eval (K : ℚ) + g (K : ℤ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  induction d with
  | zero =>
    let P : Polynomial ℚ := Polynomial.C (1 / (p : ℚ)) * Polynomial.X
    let g : ℤ → ℚ := fun k => 1 - ((k % (p : ℤ) : ℤ) : ℚ) / (p : ℚ)
    refine ⟨P, g, ?_, ?_, ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine ⟨⟨hp, fun k => by simp [g, Int.add_emod_right]⟩, ?_⟩
      intro t ⟨ht0, htper⟩
      by_contra hlt
      push Not at hlt
      have h0 := htper 0
      simp only [zero_add, g] at h0
      have hmod0 : (0 : ℤ) % (p : ℤ) = 0 := Int.zero_emod _
      have hmodt : (t : ℤ) % (p : ℤ) = (t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod0, hmodt] at h0
      simp only [Int.cast_zero, zero_div, sub_zero] at h0
      have htq : ((t : ℤ) : ℚ) = 0 := by
        have h1 : ((t : ℤ) : ℚ) / (p : ℚ) = 0 := by linarith
        exact (div_eq_zero_iff.mp h1).resolve_right hp0
      have htq' : (t : ℚ) = 0 := by simpa using htq
      exact (Nat.cast_ne_zero.mpr (by omega)) htq'
    · intro K
      simp only [iterSum, P, g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hmod : ((K : ℤ) % (p : ℤ)) = ((K % p : ℕ) : ℤ) := (Int.natCast_emod K p).symm
      rw [hmod]
      have hdm : p * (K / p) + K % p = K := Nat.div_add_mod K p
      have hdmQ : (p : ℚ) * ((K / p : ℕ) : ℚ) + ((K % p : ℕ) : ℚ) = (K : ℚ) := by exact_mod_cast hdm
      simp only [Nat.cast_add, Nat.cast_one, Int.cast_natCast]
      field_simp [hp0]
      linarith
  | succ d ih =>
    rcases ih with ⟨Pd, gd, hdegd, hperd, hvald⟩
    rcases sum_range_poly Pd with ⟨Pd', hdegd', hvald'⟩
    let S : ℚ := ∑ j ∈ Finset.range p, gd (j : ℤ)
    let g' : ℤ → ℚ := fun k =>
      (∑ j ∈ Finset.range ((k % (p : ℤ)).toNat + 1), gd (j : ℤ)) -
        ((k % (p : ℤ) : ℤ) : ℚ) / (p : ℚ) * S
    have hg'_per : Function.Periodic g' (p : ℤ) := fun k => by
      simp only [g', Int.add_emod_right]
    have hg'_diff : ∀ k : ℤ, g' k - g' (k - 1) = gd k - S / (p : ℚ) := by
      intro k
      have hr_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
      have hr_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hpZ
      set r : ℕ := (k % (p : ℤ)).toNat
      have hr_cast : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hr_nn
      have hr_lt_p : r < p := by omega
      have hgd_k : gd (r : ℤ) = gd k := by rw [hr_cast]; exact periodic_mod hperd.1.2 k
      by_cases hr0 : r = 0
      · have hkmod : k % (p : ℤ) = 0 := by omega
        have hk1mod : (k - 1) % (p : ℤ) = (p : ℤ) - 1 := by
          have h1 : (k - 1) % (p : ℤ) = (k % (p : ℤ) - 1) % (p : ℤ) :=
            calc (k - 1) % (p : ℤ)
                = (k % (p : ℤ) - 1 % (p : ℤ)) % (p : ℤ) := Int.sub_emod _ _ _
              _ = (k % (p : ℤ) % (p : ℤ) - 1 % (p : ℤ)) % (p : ℤ) := by rw [Int.emod_emod]
              _ = (k % (p : ℤ) - 1) % (p : ℤ) := (Int.sub_emod _ _ _).symm
          rw [hkmod] at h1
          have h2 : (0 - 1 : ℤ) = (-1 : ℤ) := by ring
          rw [h2] at h1
          have h3 : (-1 : ℤ) % (p : ℤ) = (p : ℤ) - 1 := by
            have := Int.add_emod_right (-1 : ℤ) (p : ℤ)
            rw [← this]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [h1, h3]
        have hk1_toNat : ((p : ℤ) - 1).toNat + 1 = p := by omega
        simp only [g', hkmod, hk1mod, hk1_toNat]
        simp only [Int.toNat_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, Int.cast_zero,
          zero_div, zero_mul, sub_zero]
        have hgd0 : gd 0 = gd k := by simpa [hr0] using hgd_k
        rw [hgd0]
        change gd k - (S - (((p : ℤ) - 1 : ℤ) : ℚ) / (p : ℚ) * S) = gd k - S / (p : ℚ)
        push_cast
        field_simp [hp0]
        ring
      · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hk1mod : (k - 1) % (p : ℤ) = ((r - 1 : ℕ) : ℤ) := by
          have h1 : (k - 1) % (p : ℤ) = (k % (p : ℤ) - 1) % (p : ℤ) :=
            calc (k - 1) % (p : ℤ)
                = (k % (p : ℤ) - 1 % (p : ℤ)) % (p : ℤ) := Int.sub_emod _ _ _
              _ = (k % (p : ℤ) % (p : ℤ) - 1 % (p : ℤ)) % (p : ℤ) := by rw [Int.emod_emod]
              _ = (k % (p : ℤ) - 1) % (p : ℤ) := (Int.sub_emod _ _ _).symm
          rw [← hr_cast] at h1
          have h2 : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
          rw [h2] at h1
          rw [h1]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hk1_toNat : (((r - 1 : ℕ) : ℤ)).toNat + 1 = r := by omega
        simp only [g']
        have hr_eq : (k % (p : ℤ)).toNat = r := rfl
        rw [hr_eq, hk1mod, hk1_toNat, ← hr_cast]
        have hsum_step :
            ∑ j ∈ Finset.range (r + 1), gd (j : ℤ) -
              ∑ j ∈ Finset.range r, gd (j : ℤ) = gd (r : ℤ) := by
          rw [Finset.sum_range_succ]
          ring
        have hsub :
            ((r : ℤ) : ℚ) / (p : ℚ) * S - (((r - 1 : ℕ) : ℤ) : ℚ) / (p : ℚ) * S =
              S / (p : ℚ) := by
          have hrc : ((r : ℤ) : ℚ) - (((r - 1 : ℕ) : ℤ) : ℚ) = 1 := by
            have : (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 := by omega
            exact_mod_cast this
          calc
            ((r : ℤ) : ℚ) / (p : ℚ) * S - (((r - 1 : ℕ) : ℤ) : ℚ) / (p : ℚ) * S
                = (((r : ℤ) : ℚ) - (((r - 1 : ℕ) : ℤ) : ℚ)) / (p : ℚ) * S := by ring
            _ = 1 / (p : ℚ) * S := by rw [hrc]
            _ = S / (p : ℚ) := by ring
        linarith
    have hg'_least : HasLeastPeriod g' p := by
      refine ⟨⟨hp, hg'_per⟩, ?_⟩
      intro t ⟨ht0, htper⟩
      refine hperd.2 ⟨ht0, fun k => ?_⟩
      have h1 := hg'_diff (k + (t : ℤ))
      have h2 := hg'_diff k
      have h3 : g' (k + (t : ℤ)) = g' k := htper k
      have h4 : g' (k + (t : ℤ) - 1) = g' (k - 1) := by
        have : k + (t : ℤ) - 1 = (k - 1) + (t : ℤ) := by ring
        rw [this, htper (k - 1)]
      linarith
    have hg'_sum : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), gd (m : ℤ) =
        (S / (p : ℚ)) * (K : ℚ) + g' (K : ℤ) := by
      intro K
      induction K with
      | zero =>
        simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, g', Int.zero_emod,
          Int.toNat_zero, zero_add, Int.cast_zero, zero_div, zero_mul, sub_zero]
      | succ K ihK =>
        rw [Finset.sum_range_succ, ihK]
        have hd := hg'_diff ((K : ℤ) + 1)
        have hsub : ((K : ℤ) + 1) - 1 = (K : ℤ) := by ring
        rw [hsub] at hd
        have hcast : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; rfl
        rw [hcast, Nat.cast_add, Nat.cast_one]
        linarith
    let Pnew : Polynomial ℚ := Pd' + Polynomial.C (S / (p : ℚ)) * Polynomial.X
    refine ⟨Pnew, g', ?_, hg'_least, ?_⟩
    · have hlin : (Polynomial.C (S / (p : ℚ)) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    · intro K
      simp only [iterSum, hvald, Finset.sum_add_distrib, hvald', hg'_sum, Pnew,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring

/-! ### Part 2: Exact 2D pentagon lattice point count -/

def qOf (p : ℕ) : ℕ := p ^ 2 - p + 1

def ehrEll (p m : ℕ) : ℕ := m / p + 1

def ehrP (p m : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (qOf p * m / p + 1),
    (2 * min (qOf p * m - y) ((p * qOf p * m - p ^ 2 * y) / (p - 1)) + 1)

lemma sum_range_id_two (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_Icc_one_id_two (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [h1, Finset.sum_insert h2, mul_add, ih]
    ring

lemma nat_div_sub_ceil (d N j : ℕ) (hd : 1 ≤ d) (hj : j ≤ d * N) :
    (d * N - j) / d = N - (j + d - 1) / d := by
  set a := j / d
  set b := j % d
  have hjb : d * a + b = j := Nat.div_add_mod j d
  have hb : b < d := Nat.mod_lt j (by omega)
  by_cases hb0 : b = 0
  · have hja : j = d * a := by omega
    have haN : a ≤ N := by nlinarith
    have h1 : d * N - j = d * (N - a) := by
      rw [hja, ← Nat.mul_sub_left_distrib]
    have h2 : (d * (N - a)) / d = N - a := Nat.mul_div_cancel_left (N - a) (by omega)
    have h3 : (j + d - 1) / d = a := by
      have h4 : j + d - 1 = (d - 1) + d * a := by omega
      rw [h4, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [h1, h2, h3]
  · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have haN : a + 1 ≤ N := by nlinarith
    have hda1 : d * (a + 1) = d * a + d := by ring
    have h1 : d * N - j = (d - b) + d * (N - (a + 1)) := by
      have h2 : d * N = d * (N - (a + 1)) + d * (a + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel haN]
      omega
    have h2 : (d * N - j) / d = N - (a + 1) := by
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have h3 : (j + d - 1) / d = a + 1 := by
      have h4 : j + d - 1 = (b - 1) + d * (a + 1) := by omega
      rw [h4, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [h2, h3]

lemma sum_Icc_ceilDiv (d A B : ℕ) (hd : 1 ≤ d) (hB : B < d) :
    2 * ∑ j ∈ Finset.Icc 1 (d * A + B), ((j + d - 1) / d) =
      d * A * (A + 1) + 2 * B * (A + 1) := by
  induction B with
  | zero =>
    simp only [add_zero, mul_zero, zero_mul]
    induction A with
    | zero => simp
    | succ A ihA =>
      have hda1 : d * (A + 1) = d * A + d := by ring
      have hda2 : d * (A + 2) = d * A + 2 * d := by ring
      have hsplit : Finset.Icc 1 (d * (A + 1)) =
          Finset.Icc 1 (d * A) ∪ Finset.Icc (d * A + 1) (d * (A + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (d * A)) (Finset.Icc (d * A + 1) (d * (A + 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, mul_add, ihA]
      have hconst : ∀ j ∈ Finset.Icc (d * A + 1) (d * (A + 1)), (j + d - 1) / d = A + 1 := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have hlo : d * (A + 1) ≤ j + d - 1 := by omega
        have hhi : j + d - 1 < d * (A + 2) := by omega
        have h1 : j + d - 1 = (j + d - 1 - d * (A + 1)) + d * (A + 1) := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc]
      have hcard : d * (A + 1) + 1 - (d * A + 1) = d := by
        have : d * (A + 1) = d * A + d := by ring
        omega
      rw [hcard, smul_eq_mul]
      ring
  | succ B ihB =>
    have hsplit : Finset.Icc 1 (d * A + (B + 1)) =
        insert (d * A + (B + 1)) (Finset.Icc 1 (d * A + B)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d * A + (B + 1) ∉ Finset.Icc 1 (d * A + B) := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ihB (by omega)]
    have hval : (d * A + (B + 1) + d - 1) / d = A + 1 := by
      have h1 : d * A + (B + 1) + d - 1 = B + d * (A + 1) := by
        have : d * (A + 1) = d * A + d := by ring
        omega
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hval]
    ring

lemma ehrP_top_term (p m j : ℕ) (hp : 2 ≤ p) (hj1 : 1 ≤ j)
    (hpy : p * (m + j) ≤ qOf p * m) :
    min (qOf p * m - (m + j)) ((p * qOf p * m - p ^ 2 * (m + j)) / (p - 1)) =
      p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) := by
  set q := qOf p
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
    simp only [q, qOf]; zify [hp_le_sq]
  have hq_ge_p : p ≤ q := by zify; linarith [show (p : ℤ) ^ 2 ≥ 2 * p by nlinarith]
  have hpyZ : (p : ℤ) * ((m : ℤ) + (j : ℤ)) ≤ (q : ℤ) * (m : ℤ) := by exact_mod_cast hpy
  have h2 : p ^ 2 * (m + j) ≤ p * q * m := by nlinarith
  have h3 : m + j ≤ q * m := by nlinarith
  have hmin : min (q * m - (m + j)) ((p * q * m - p ^ 2 * (m + j)) / (p - 1)) =
      (p * q * m - p ^ 2 * (m + j)) / (p - 1) := by
    refine min_eq_right ?_
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h1 : p * q * m - p ^ 2 * (m + j) ≤ (p - 1) * (q * m - (m + j)) := by
      zify [show 1 ≤ p by omega, h2, h3]
      nlinarith
    exact le_trans h1 (Nat.le_add_right _ _)
  rw [hmin]
  have h3' : (p + 1) * j ≤ p * (p - 1) * m := by
    zify [show 1 ≤ p by omega]
    nlinarith
  have hjle : j ≤ (p - 1) * (p * (p - 1) * m - (p + 1) * j) := by
    zify [show 1 ≤ p by omega, h3']
    nlinarith
  have hnum : p * q * m - p ^ 2 * (m + j) = (p - 1) * (p * (p - 1) * m - (p + 1) * j) - j := by
    zify [show 1 ≤ p by omega, h2, h3', hjle]
    rw [hqZ]; ring
  rw [hnum, nat_div_sub_ceil (p - 1) _ j (by omega) hjle]

lemma ehrP_top_eval (p m mt : ℕ) (hp : 2 ≤ p) (hmt : m + mt ≤ qOf p * m / p) :
    ((∑ j ∈ Finset.Icc 1 mt,
        (2 * (p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1)) + 1) : ℕ) : ℚ) =
      (mt : ℚ) + 2 * (p : ℚ) * ((p : ℚ) - 1) * (m : ℚ) * (mt : ℚ) -
        ((p : ℚ) + 1) * (mt : ℚ) * ((mt : ℚ) + 1) -
        2 * ((∑ j ∈ Finset.Icc 1 mt, ((j + (p - 1) - 1) / (p - 1)) : ℕ) : ℚ) := by
  set q := qOf p
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by simp only [q, qOf]; zify [hp_le_sq]
  have hterm : ∀ j ∈ Finset.Icc 1 mt,
      ((2 * (p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1)) + 1 : ℕ) : ℚ) =
        (2 * (p : ℚ) * ((p : ℚ) - 1) * (m : ℚ) + 1) -
          2 * ((p : ℚ) + 1) * (j : ℚ) -
          2 * (((j + (p - 1) - 1) / (p - 1) : ℕ) : ℚ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hpy : p * (m + j) ≤ q * m := by
      have : m + j ≤ q * m / p := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).mp this
      linarith
    have hpyZ : (p : ℤ) * ((m : ℤ) + (j : ℤ)) ≤ (q : ℤ) * (m : ℤ) := by exact_mod_cast hpy
    rw [hqZ] at hpyZ
    have h3 : (p + 1) * j ≤ p * (p - 1) * m := by
      zify [show 1 ≤ p by omega]; nlinarith
    have h4 : (j + (p - 1) - 1) / (p - 1) ≤ p * (p - 1) * m - (p + 1) * j := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hjle : j ≤ (p - 1) * (p * (p - 1) * m - (p + 1) * j) := by
        zify [show 1 ≤ p by omega, h3]; nlinarith
      omega
    have h1 : ((p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1) : ℕ) : ℚ) =
        (p : ℚ) * ((p : ℚ) - 1) * (m : ℚ) - ((p : ℚ) + 1) * (j : ℚ) -
          (((j + (p - 1) - 1) / (p - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub h4, Nat.cast_sub h3]
      have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
      push_cast [hp1]; ring
    rw [Nat.cast_add, Nat.cast_mul, h1]
    push_cast; ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hidQ : 2 * ∑ j ∈ Finset.Icc 1 mt, (j : ℚ) = (mt : ℚ) * ((mt : ℚ) + 1) := by
    have := congrArg (Nat.cast (R := ℚ)) (sum_Icc_one_id_two mt)
    simpa [Nat.cast_sum] using this
  have hmul : ∑ j ∈ Finset.Icc 1 mt, 2 * ((p : ℚ) + 1) * (j : ℚ) =
      ((p : ℚ) + 1) * ((mt : ℚ) * ((mt : ℚ) + 1)) := by
    calc
      ∑ j ∈ Finset.Icc 1 mt, 2 * ((p : ℚ) + 1) * (j : ℚ)
          = ((p : ℚ) + 1) * (2 * ∑ j ∈ Finset.Icc 1 mt, (j : ℚ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ((p : ℚ) + 1) * ((mt : ℚ) * ((mt : ℚ) + 1)) := by rw [hidQ]
  have hmul2 : ∑ j ∈ Finset.Icc 1 mt, 2 * (((j + (p - 1) - 1) / (p - 1) : ℕ) : ℚ) =
      2 * ((∑ j ∈ Finset.Icc 1 mt, ((j + (p - 1) - 1) / (p - 1)) : ℕ) : ℚ) := by
    rw [Nat.cast_sum, ← Finset.mul_sum]
  rw [nsmul_eq_mul, hmul, hmul2]; ring

lemma ehrP_bot (p m : ℕ) (hp : 2 ≤ p) :
    ∑ y ∈ Finset.range (m + 1),
      (2 * min (qOf p * m - y) ((p * qOf p * m - p ^ 2 * y) / (p - 1)) + 1) =
      (2 * qOf p - 1) * m ^ 2 + 2 * qOf p * m + 1 := by
  set q := qOf p
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hq_eq : q + p = p ^ 2 + 1 := by simp only [q, qOf]; omega
  have hq_ge_3 : 3 ≤ q := by nlinarith
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by zify at hq_eq; linarith
  have hmin : ∀ y ∈ Finset.range (m + 1),
      min (q * m - y) ((p * q * m - p ^ 2 * y) / (p - 1)) = q * m - y := by
    intro y hy
    have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    refine min_eq_left ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (q * m - y) * (p - 1) + p ^ 2 * y ≤ p * q * m := by
      zify [show 1 ≤ p by omega, show y ≤ q * m by nlinarith]
      nlinarith
    omega
  rw [Finset.sum_congr rfl fun y hy => by rw [hmin y hy]]
  have hsumZ :
      ((∑ y ∈ Finset.range (m + 1), (2 * (q * m - y) + 1) : ℕ) : ℤ) =
        ((2 * q - 1) * m ^ 2 + 2 * q * m + 1 : ℕ) := by
    have h1 : ∑ y ∈ Finset.range (m + 1), ((2 * (q * m - y) + 1 : ℕ) : ℤ) =
        ∑ y ∈ Finset.range (m + 1), ((2 * (q : ℤ) * m + 1) - 2 * (y : ℤ)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have hyqm : y ≤ q * m := by nlinarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hyqm]
      push_cast; ring
    rw [Nat.cast_sum, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Finset.mul_sum]
    have hid : (2 : ℤ) * ∑ y ∈ Finset.range (m + 1), (y : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
      have := congrArg (Nat.cast (R := ℤ)) (sum_range_id_two m)
      simpa [Nat.cast_sum] using this
    rw [nsmul_eq_mul, hid]
    have h2q : 1 ≤ 2 * q := by omega
    zify [h2q]
    ring
  exact_mod_cast hsumZ

lemma sum_Icc_ceilDiv_Q (d A B : ℕ) (hd : 1 ≤ d) (hB : B < d) :
    2 * ((∑ j ∈ Finset.Icc 1 (d * A + B), ((j + d - 1) / d) : ℕ) : ℚ) =
      (d : ℚ) * (A : ℚ) * ((A : ℚ) + 1) + 2 * (B : ℚ) * ((A : ℚ) + 1) := by
  have h := congrArg (Nat.cast (R := ℚ)) (sum_Icc_ceilDiv d A B hd hB)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

lemma ehrP_top_sum (p m : ℕ) (hp : 2 ≤ p) :
    ∑ y ∈ Finset.Icc (m + 1) (qOf p * m / p),
      (2 * min (qOf p * m - y) ((p * qOf p * m - p ^ 2 * y) / (p - 1)) + 1) =
      ∑ j ∈ Finset.Icc 1 (qOf p * m / p - m),
        (2 * (p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1)) + 1) := by
  refine Finset.sum_bij (fun y _ => y - m) ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro y1 hy1 y2 hy2 h; simp only [Finset.mem_Icc] at hy1 hy2; omega
  · intro j hj; refine ⟨m + j, ?_, by omega⟩
    simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro y hy
    simp only [Finset.mem_Icc] at hy
    set j := y - m
    have hyj : y = m + j := by omega
    have hpy : p * (m + j) ≤ qOf p * m := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hy.2
      rw [← hyj]; linarith
    rw [hyj, ehrP_top_term p m j hp (by omega) hpy]

lemma ehrP_ceil_sum_Q (p Q r mt : ℕ) (hp : 2 ≤ p) (hr_lt : r < p)
    (hmt_eq : mt = (p - 1) ^ 2 * Q + (p - 2) * r) :
    2 * ((∑ j ∈ Finset.Icc 1 mt, ((j + (p - 1) - 1) / (p - 1)) : ℕ) : ℚ) =
      ((p : ℚ) - 1) * (((p : ℚ) - 1) * (Q : ℚ) + (r : ℚ) - 1) *
        (((p : ℚ) - 1) * (Q : ℚ) + (r : ℚ)) +
        2 * ((p : ℚ) - 1 - (r : ℚ)) * (((p : ℚ) - 1) * (Q : ℚ) + (r : ℚ)) := by
  have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    have hmt_ab : mt = (p - 1) * ((p - 1) * Q) + 0 := by rw [hmt_eq]; ring
    rw [hmt_ab, sum_Icc_ceilDiv_Q (p - 1) ((p - 1) * Q) 0 (by omega) (by omega)]
    rw [Nat.cast_mul, hp1, Nat.cast_zero]
    ring
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let A : ℕ := (p - 1) * Q + r - 1
    let B : ℕ := p - 1 - r
    have hmt_ab : mt = (p - 1) * A + B := by
      rw [hmt_eq]
      have hA_ge : 1 ≤ (p - 1) * Q + r := by omega
      have hr_le : r ≤ p - 1 := by omega
      change (p - 1) ^ 2 * Q + (p - 2) * r = (p - 1) * ((p - 1) * Q + r - 1) + (p - 1 - r)
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega, hA_ge, hr_le]
      ring
    have hAQ : (A : ℚ) = ((p : ℚ) - 1) * (Q : ℚ) + (r : ℚ) - 1 := by
      change (((p - 1) * Q + r - 1 : ℕ) : ℚ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, hp1]
      push_cast; ring
    have hBQ : (B : ℚ) = (p : ℚ) - 1 - (r : ℚ) := by
      change ((p - 1 - r : ℕ) : ℚ) = _
      rw [Nat.cast_sub (by omega), hp1]
    rw [hmt_ab, sum_Icc_ceilDiv_Q (p - 1) A B (by omega) (by omega), hp1, hAQ, hBQ]
    ring

lemma ehrP_add_ehrEll (p : ℕ) (hp : 2 ≤ p) (m : ℕ) :
    ((ehrP p m + ehrEll p m : ℕ) : ℚ) =
      (p : ℚ) * (qOf p : ℚ) * (m : ℚ) ^ 2 + ((qOf p : ℚ) + 2) * (m : ℚ) + 2 := by
  set q := qOf p
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hq_eq : q + p = p ^ 2 + 1 := by simp only [q, qOf]; omega
  have hq_ge_p : p ≤ q := by
    have : 2 * p ≤ p ^ 2 := by nlinarith
    omega
  have hq_ge_3 : 3 ≤ q := by nlinarith
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by zify at hq_eq; linarith
  set Q := m / p
  set r := m % p
  have hQr : p * Q + r = m := Nat.div_add_mod m p
  have hr_lt : r < p := Nat.mod_lt m (by omega)
  have hqm_div : q * m / p = q * Q + (p - 1) * r := by
    have h1 : q * m = r + p * (q * Q + (p - 1) * r) := by
      have hq1 : q = p * (p - 1) + 1 := by
        zify [show 1 ≤ p by omega]; rw [hqZ]; ring
      calc
        q * m = q * (p * Q + r) := by rw [hQr]
        _ = p * (q * Q) + q * r := by ring
        _ = p * (q * Q) + (p * (p - 1) + 1) * r := by rw [hq1]
        _ = r + p * (q * Q + (p - 1) * r) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
  have hm_le_top : m ≤ q * m / p := by
    have hp1 : 1 ≤ p - 1 := by omega
    rw [hqm_div, ← hQr]
    nlinarith
  set mt : ℕ := q * m / p - m
  have hmt_eq : mt = (p - 1) ^ 2 * Q + (p - 2) * r := by
    have h1 : q * m / p = m + ((p - 1) ^ 2 * Q + (p - 2) * r) := by
      rw [hqm_div, ← hQr]
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
      rw [hqZ]; ring
    omega
  have hsplit : Finset.range (q * m / p + 1) =
      Finset.range (m + 1) ∪ Finset.Icc (m + 1) (q * m / p) := by
    ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (q * m / p)) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    simp only [Finset.mem_range, Finset.mem_Icc] at hy1 hy2; omega
  have hbot := ehrP_bot p m hp
  have htop := ehrP_top_sum p m hp
  have htop_eval := ehrP_top_eval p m mt hp (show m + mt ≤ q * m / p by omega)
  have hqQ : (q : ℚ) = (p : ℚ) ^ 2 - (p : ℚ) + 1 := by
    simp only [q, qOf]
    rw [Nat.cast_add, Nat.cast_sub hp_le_sq]
    push_cast; ring
  have hmQ : (m : ℚ) = (p : ℚ) * (Q : ℚ) + (r : ℚ) := by exact_mod_cast hQr.symm
  have hmtQ : (mt : ℚ) = ((p : ℚ) - 1) ^ 2 * (Q : ℚ) + ((p : ℚ) - 2) * (r : ℚ) := by
    rw [hmt_eq]
    have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
    have hp2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := Nat.cast_sub (by omega)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hp1, hp2]
  have hehrP : ehrP p m =
      (2 * q - 1) * m ^ 2 + 2 * q * m + 1 +
        ∑ j ∈ Finset.Icc 1 mt,
          (2 * (p * (p - 1) * m - (p + 1) * j - (j + (p - 1) - 1) / (p - 1)) + 1) := by
    simp only [ehrP]
    rw [hsplit, Finset.sum_union hdisj, hbot, htop]
  rw [hehrP]
  have hbotQ : (((2 * q - 1) * m ^ 2 + 2 * q * m + 1 : ℕ) : ℚ) =
      (2 * (q : ℚ) - 1) * (m : ℚ) ^ 2 + 2 * (q : ℚ) * (m : ℚ) + 1 := by
    have h2q : 1 ≤ 2 * q := by omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2q]
    push_cast; ring
  have hellQ : ((ehrEll p m : ℕ) : ℚ) = (Q : ℚ) + 1 := by
    simp only [ehrEll, Q]; push_cast; ring
  rw [Nat.cast_add, Nat.cast_add, hbotQ, htop_eval, hellQ]
  have hceilQ := ehrP_ceil_sum_Q p Q r mt hp hr_lt hmt_eq
  rw [hceilQ, hmtQ, hmQ, hqQ]
  ring

/-! ### Part 3: Tail tuple counting via `iterSum` -/

def tailTuples (d K : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (K + 1)).filter fun t => ∑ j, t j ≤ K

lemma sum_tailTuples (d : ℕ) (f : ℕ → ℚ) :
    ∀ K : ℕ, ∑ t ∈ tailTuples d K, f (K - ∑ j, t j) = iterSum d f K := by
  induction d with
  | zero =>
    intro K
    have huniq : tailTuples 0 K = {Fin.elim0} := by
      ext t
      simp only [tailTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro ht; subst ht; exact ⟨fun i => Fin.elim0 i, by simp⟩
    rw [huniq, Finset.sum_singleton]
    simp [iterSum]
  | succ d ih =>
    intro K
    let sigmaSet : Finset (Σ a : ℕ, Fin d → ℕ) :=
      (Finset.range (K + 1)).sigma fun a => tailTuples d (K - a)
    have hbij :
        ∑ t ∈ tailTuples (d + 1) K, f (K - ∑ j, t j) =
          ∑ x ∈ sigmaSet, f ((K - x.1) - ∑ j, x.2 j) := by
      refine Finset.sum_bij (fun t _ => ⟨t 0, fun j => t j.succ⟩) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [tailTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
        simp only [sigmaSet, Finset.mem_sigma, Finset.mem_range, tailTuples, Finset.mem_filter,
          Fintype.mem_piFinset]
        have hsum : t 0 + ∑ j : Fin d, t j.succ ≤ K := by
          simpa [Fin.sum_univ_succ] using ht.2
        refine ⟨by omega, fun j => ?_, by omega⟩
        have hle : t j.succ ≤ ∑ i : Fin d, t i.succ :=
          Finset.single_le_sum (f := fun i : Fin d => t i.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      · intro t1 _ t2 _ h
        have h0 : t1 0 = t2 0 := congrArg Sigma.fst h
        have hs : (fun j : Fin d => t1 j.succ) = (fun j : Fin d => t2 j.succ) := by
          have := eq_of_heq (Sigma.ext_iff.mp h).2
          exact this
        ext i
        refine Fin.cases h0 (fun j => congrFun hs j) i
      · intro x hx
        simp only [sigmaSet, Finset.mem_sigma, Finset.mem_range, tailTuples, Finset.mem_filter,
          Fintype.mem_piFinset] at hx
        refine ⟨Fin.cons x.1 x.2, ?_, ?_⟩
        · simp only [tailTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]; omega
            · simp only [Fin.cons_succ]; have := hx.2.1 j; omega
          · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega
        · ext
          · simp
          · refine heq_of_eq ?_
            ext j; simp
      · intro t _
        simp only [Fin.sum_univ_succ]
        congr 1
        omega
    rw [hbij, Finset.sum_sigma]
    have hinner :
        ∑ a ∈ Finset.range (K + 1), ∑ t ∈ tailTuples d (K - a), f (K - a - ∑ j, t j) =
          ∑ a ∈ Finset.range (K + 1), iterSum d f (K - a) :=
      Finset.sum_congr rfl fun a _ => ih (K - a)
    rw [hinner]
    simpa [iterSum] using Finset.sum_range_reflect (fun m => iterSum d f m) (K + 1)

/-! ### Part 4: Helper for full-dimensional affineSpan -/

lemma affineSpan_eq_top_of_zero_and_single {n : ℕ} {S : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ S)
    (hs : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ S) :
    affineSpan ℝ S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h0a : (0 : Fin n → ℝ) ∈ affineSpan ℝ S := subset_affineSpan ℝ S h0
  have hdir : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ (affineSpan ℝ S).direction := by
    intro i
    rw [direction_affineSpan]
    have hsub : Pi.single i (1 : ℝ) -ᵥ (0 : Fin n → ℝ) = Pi.single i (1 : ℝ) := by simp
    rw [← hsub]
    exact vsub_mem_vectorSpan ℝ (hs i) h0
  have hxdir : x ∈ (affineSpan ℝ S).direction := by
    have hdecomp : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) (hdir i)
  have hvadd : x +ᵥ (0 : Fin n → ℝ) = x := by simp
  rw [← hvadd]
  exact AffineSubspace.vadd_mem_of_mem_direction hxdir h0a

/-! ### Part 5: Case p = 1 (unit hypercube [0, 1]^n) -/

def cubeVerts (n : ℕ) : Finset (Fin n → ℚ) :=
  (Finset.univ : Finset (Fin n → Bool)).image (fun b i => cond (b i) (1 : ℚ) 0)

lemma rationalHull_cubeVerts (n : ℕ) :
    rationalHull (cubeVerts n) = {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  ext x
  constructor
  · intro hx
    have hconv : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
      intro u hu v hv a b ha hb hab i
      have hui := hu i; have hvi := hv i
      constructor
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
    have hsub : (fun y : Fin n → ℚ => fun i : Fin n => (y i : ℝ)) '' (cubeVerts n : Set (Fin n → ℚ)) ⊆
        {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
      rintro _ ⟨y, hy, rfl⟩ i
      simp only [Finset.mem_coe, cubeVerts, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨b, rfl⟩
      cases h : b i <;> simp [h]
    exact convexHull_min hsub hconv hx
  · intro hx
    let w : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, cond (b i) (x i) (1 - x i)
    let z : (Fin n → Bool) → (Fin n → ℝ) := fun b i => cond (b i) 1 0
    have hw_nn : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ w b := by
      intro b _
      refine Finset.prod_nonneg fun i _ => ?_
      have := hx i
      cases h : b i <;> simp [h] <;> linarith
    have hw_sum : ∑ b : Fin n → Bool, w b = 1 := by
      have h1 : (∏ i : Fin n, ∑ c : Bool, cond c (x i) (1 - x i)) =
          ∑ b : Fin n → Bool, ∏ i : Fin n, cond (b i) (x i) (1 - x i) :=
        Fintype.prod_sum (fun i c => cond c (x i) (1 - x i))
      rw [← h1]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [Fintype.sum_bool]
    have hz_mem : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)), z b ∈ rationalHull (cubeVerts n) := by
      intro b _
      refine subset_convexHull ℝ _ ?_
      refine ⟨fun i => cond (b i) (1 : ℚ) 0, ?_, ?_⟩
      · simp only [Finset.mem_coe, cubeVerts, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨b, rfl⟩
      · ext i; cases h : b i <;> simp [z, h]
    have hsum_eq : ∑ b : Fin n → Bool, w b • z b = x := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, z]
      let f : Fin n → Bool → ℝ := fun i c =>
        if i = j then cond c (x i) 0 else cond c (x i) (1 - x i)
      have hfactor : ∀ b : Fin n → Bool,
          (∏ i : Fin n, cond (b i) (x i) (1 - x i)) * cond (b j) (1 : ℝ) 0 =
            ∏ i : Fin n, f i (b i) := by
        intro b
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∏ i ∈ Finset.univ.erase j, f i (b i) =
              ∏ i ∈ Finset.univ.erase j, cond (b i) (x i) (1 - x i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          simp [f, hne]
        rw [hrest]
        cases h : b j <;> simp [f, h]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have h1 : (∑ c : Bool, f j c) = x j := by simp [f, Fintype.sum_bool]
      have h2 : ∏ i ∈ Finset.univ.erase j, (∑ c : Bool, f i c) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [f, hne, Fintype.sum_bool]
      rw [h1, h2, mul_one]
    rw [← hsum_eq]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum hz_mem

lemma solve_p_eq_one (n : ℕ) :
    ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
      affineSpan ℝ (rationalHull v) = ⊤ ∧
      (∀ k : ℤ, 1 ≤ k →
        (latticeCount (rationalHull v) k : ℚ) = ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
      (∀ i : Fin (n + 1), HasLeastPeriod (c i) (if i.val = 1 then 1 else 1)) := by
  refine ⟨cubeVerts n, fun i _ => ((n.choose i.val : ℕ) : ℚ), ?_, ?_, ?_⟩
  · rw [rationalHull_cubeVerts]
    refine affineSpan_eq_top_of_zero_and_single (fun _ => ⟨le_rfl, zero_le_one⟩) fun i j => ?_
    by_cases hij : j = i <;> simp [Pi.single_apply, hij]
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
    let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc 0 k
    have hset : {z : Fin n → ℤ | ∃ x ∈ rationalHull (cubeVerts n), (k : ℝ) • x = fun i => (z i : ℝ)} =
        (box : Set (Fin n → ℤ)) := by
      ext z
      rw [rationalHull_cubeVerts]
      simp only [Set.mem_setOf, Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · rintro ⟨x, hx, hkx⟩ i
        have hxi := hx i
        have hi : (k : ℝ) * x i = (z i : ℝ) := congrFun hkx i
        constructor
        · have : (0 : ℝ) ≤ (z i : ℝ) := by nlinarith
          exact_mod_cast this
        · have : (z i : ℝ) ≤ (k : ℝ) := by nlinarith
          exact_mod_cast this
      · intro hz
        refine ⟨fun i => (z i : ℝ) / (k : ℝ), fun i => ?_, ?_⟩
        · have hzi := hz i
          have h0 : (0 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hzi.1
          have h1 : (z i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hzi.2
          exact ⟨div_nonneg h0 hk_pos.le, (div_le_one hk_pos).mpr h1⟩
        · ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_div_cancel₀ _ hk_pos.ne'
    simp only [latticeCount, hset, Set.ncard_coe_finset]
    have hcard : box.card = (k.toNat + 1) ^ n := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [hcard]
    have hk_eq : ((k.toNat + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      push_cast
      exact_mod_cast congrArg (· + 1) this
    rw [Nat.cast_pow, hk_eq, add_pow]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · intro i
    split_ifs <;> exact hasLeastPeriod_const _

/-! ### Part 6: Case p ≥ 2 — Polytope H_n, exact inequalities, and lattice count -/

section CasePGe2

def tailIdx (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => 2 ≤ j.val)

def tailSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j ∈ tailIdx n, x j

def mkVecQ {n : ℕ} (hn : 2 ≤ n) (a b : ℚ) (extra : Option (Fin n)) : Fin n → ℚ :=
  fun i =>
    if i.val = 0 then a
    else if i.val = 1 then b
    else if extra = some i then 1 else 0

def mkVecR {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (extra : Option (Fin n)) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then a
    else if i.val = 1 then b
    else if extra = some i then 1 else 0

def Hverts (n p : ℕ) (hn : 2 ≤ n) : Finset (Fin n → ℚ) :=
  let q : ℚ := (qOf p : ℚ)
  let base : Finset (Fin n → ℚ) :=
    { mkVecQ hn q 0 none,
      mkVecQ hn (-q) 0 none,
      mkVecQ hn (q - 1) 1 none,
      mkVecQ hn (-(q - 1)) 1 none,
      mkVecQ hn 0 (q / (p : ℚ)) none,
      mkVecQ hn q (-q) none,
      mkVecQ hn (-q) (-q) none,
      mkVecQ hn q (-q - 1 / (p : ℚ)) none,
      mkVecQ hn (-q) (-q - 1 / (p : ℚ)) none }
  let tailE : Finset (Fin n → ℚ) := (tailIdx n).image (fun j => mkVecQ hn 0 0 (some j))
  let tailWp : Finset (Fin n → ℚ) := (tailIdx n).image (fun j => mkVecQ hn q (-q) (some j))
  let tailWm : Finset (Fin n → ℚ) := (tailIdx n).image (fun j => mkVecQ hn (-q) (-q) (some j))
  base ∪ tailE ∪ tailWp ∪ tailWm

def Hset (n p : ℕ) (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let q : ℝ := (qOf p : ℝ)
  {x | (∀ j ∈ tailIdx n, 0 ≤ x j) ∧
       tailSum x ≤ 1 ∧
       |x i0| ≤ q ∧
       -(p : ℝ) * (x i1 + q) + tailSum x ≤ 1 ∧
       |x i0| ≤ q * (1 - tailSum x) - x i1 ∧
       (p : ℝ) ^ 2 * x i1 + ((p : ℝ) - 1) * |x i0| ≤ (p : ℝ) * q * (1 - tailSum x)}

lemma mkVecR_mem_hull {n p : ℕ} {hn : 2 ≤ n} {a b : ℚ} {e : Option (Fin n)}
    (h : mkVecQ hn a b e ∈ Hverts n p hn) :
    mkVecR hn (a : ℝ) (b : ℝ) e ∈ rationalHull (Hverts n p hn) := by
  refine subset_convexHull ℝ _ ⟨mkVecQ hn a b e, h, ?_⟩
  ext i
  simp only [mkVecQ, mkVecR]
  split_ifs <;> simp

lemma tailSum_mkVecR_none {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    tailSum (mkVecR hn a b none) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
  simp [mkVecR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

lemma tailSum_mkVecR_some {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) {j0 : Fin n} (hj0 : j0 ∈ tailIdx n) :
    tailSum (mkVecR hn a b (some j0)) = 1 := by
  rw [tailSum, Finset.sum_eq_single j0]
  · have h2 : 2 ≤ j0.val := (Finset.mem_filter.mp hj0).2
    simp [mkVecR, show j0.val ≠ 0 by omega, show j0.val ≠ 1 by omega]
  · intro j hj hne
    have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    have hne' : ¬ some j0 = some j := fun h => hne (Option.some.inj h).symm
    simp [mkVecR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hne']
  · intro h; exact absurd hj0 h

lemma qOf_cast_real (p : ℕ) (hp : 2 ≤ p) :
    (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := by
  have : p ≤ p ^ 2 := by nlinarith
  simp only [qOf]
  rw [Nat.cast_add, Nat.cast_sub this]
  push_cast; ring

lemma convex_Hset (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) : Convex ℝ (Hset n p hn) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  have hts : tailSum (a • x + b • y) = a * tailSum x + b * tailSum y := by
    simp only [tailSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have habs : |(a • x + b • y) ⟨0, by omega⟩| ≤
      a * |x ⟨0, by omega⟩| + b * |y ⟨0, by omega⟩| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |a * x ⟨0, by omega⟩ + b * y ⟨0, by omega⟩|
          ≤ |a * x ⟨0, by omega⟩| + |b * y ⟨0, by omega⟩| := abs_add_le _ _
      _ = a * |x ⟨0, by omega⟩| + b * |y ⟨0, by omega⟩| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx1 j hj)) (mul_nonneg hb (hy1 j hj))
  · rw [hts]; nlinarith
  · exact habs.trans (by nlinarith)
  · rw [hts]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h4a := mul_le_mul_of_nonneg_left hx4 ha
    have h4b := mul_le_mul_of_nonneg_left hy4 hb
    have hq1 : -(p : ℝ) * (a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩ + (qOf p : ℝ)) +
        (a * tailSum x + b * tailSum y) =
        a * (-(p : ℝ) * (x ⟨1, by omega⟩ + (qOf p : ℝ)) + tailSum x) +
        b * (-(p : ℝ) * (y ⟨1, by omega⟩ + (qOf p : ℝ)) + tailSum y) -
        (p : ℝ) * (qOf p : ℝ) * (1 - (a + b)) := by ring
    rw [hq1, hab]; linarith
  · rw [hts]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at habs
    have h5a := mul_le_mul_of_nonneg_left hx5 ha
    have h5b := mul_le_mul_of_nonneg_left hy5 hb
    have hq1 : (qOf p : ℝ) * (1 - (a * tailSum x + b * tailSum y)) -
        (a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩) =
        a * ((qOf p : ℝ) * (1 - tailSum x) - x ⟨1, by omega⟩) +
        b * ((qOf p : ℝ) * (1 - tailSum y) - y ⟨1, by omega⟩) +
        (qOf p : ℝ) * (1 - (a + b)) := by ring
    rw [hq1, hab]; linarith
  · rw [hts]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ((p : ℝ) - 1) * |(a • x + b • y) ⟨0, by omega⟩| ≤
        ((p : ℝ) - 1) * (a * |x ⟨0, by omega⟩| + b * |y ⟨0, by omega⟩|) :=
      mul_le_mul_of_nonneg_left habs hp1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul
    have h6a := mul_le_mul_of_nonneg_left hx6 ha
    have h6b := mul_le_mul_of_nonneg_left hy6 hb
    have hq1 : (p : ℝ) * (qOf p : ℝ) * (1 - (a * tailSum x + b * tailSum y)) =
        a * ((p : ℝ) * (qOf p : ℝ) * (1 - tailSum x)) +
        b * ((p : ℝ) * (qOf p : ℝ) * (1 - tailSum y)) +
        (p : ℝ) * (qOf p : ℝ) * (1 - (a + b)) := by ring
    rw [hq1, hab]; linarith

lemma mem_Hverts_tailE {n p : ℕ} {hn : 2 ≤ n} {j : Fin n} (hj : j ∈ tailIdx n) :
    mkVecQ hn 0 0 (some j) ∈ Hverts n p hn := by
  simp only [Hverts]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))

lemma mem_Hverts_tailWp {n p : ℕ} {hn : 2 ≤ n} {j : Fin n} (hj : j ∈ tailIdx n) :
    mkVecQ hn (qOf p : ℚ) (-(qOf p : ℚ)) (some j) ∈ Hverts n p hn := by
  simp only [Hverts]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))

lemma mem_Hverts_tailWm {n p : ℕ} {hn : 2 ≤ n} {j : Fin n} (hj : j ∈ tailIdx n) :
    mkVecQ hn (-(qOf p : ℚ)) (-(qOf p : ℚ)) (some j) ∈ Hverts n p hn := by
  simp only [Hverts]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

lemma Hverts_subset_Hset (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    (fun y : Fin n → ℚ => fun i : Fin n => (y i : ℝ)) '' (Hverts n p hn : Set (Fin n → ℚ)) ⊆
      Hset n p hn := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hq3 : (3 : ℝ) ≤ (qOf p : ℝ) := by nlinarith
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  simp only [Finset.mem_coe, Hverts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image] at hy
  have hcast : ∀ (a b : ℚ) (e : Option (Fin n)),
      (fun i : Fin n => (mkVecQ hn a b e i : ℝ)) = mkVecR hn (a : ℝ) (b : ℝ) e := by
    intro a b e; ext i; simp only [mkVecQ, mkVecR]; split_ifs <;> simp
  have hnone_nn : ∀ (a b : ℝ) (j : Fin n), j ∈ tailIdx n → 0 ≤ mkVecR hn a b none j := by
    intro a b j hj
    have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    simp [mkVecR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
  have hsome_nn : ∀ (a b : ℝ) (j0 j : Fin n), j ∈ tailIdx n → 0 ≤ mkVecR hn a b (some j0) j := by
    intro a b j0 j hj
    have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    simp only [mkVecR, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, ↓reduceIte]
    split_ifs <;> norm_num
  rcases hy with (((hy | hy) | hy) | hy)
  · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- (q, 0)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;>
        nlinarith
    · -- (-q, 0)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;>
        nlinarith
    · -- (q - 1, 1)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ) - 1)] <;>
        nlinarith
    · -- (-(q - 1), 1)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonpos (by linarith : 1 - (qOf p : ℝ) ≤ 0)] <;>
        nlinarith
    · -- (0, q/p)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩
      · simp [mkVecR]
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast; field_simp [hp0]; nlinarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast; simp only [abs_zero]; field_simp [hp0]; nlinarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast; simp only [abs_zero, mul_zero, add_zero]
        field_simp [hp0]; nlinarith
    · -- (q, -q)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;>
        nlinarith
    · -- (-q, -q)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [mkVecR, tailSum_mkVecR_none, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;>
        nlinarith
    · -- (q, -q - 1/p)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩
      · simp [mkVecR, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast; field_simp [hp0]; linarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
        field_simp [hp0]; nlinarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
        field_simp [hp0]; nlinarith
    · -- (-q, -q - 1/p)
      rw [hcast]
      refine ⟨hnone_nn _ _, by rw [tailSum_mkVecR_none]; norm_num, ?_, ?_, ?_, ?_⟩
      · simp [mkVecR, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast; field_simp [hp0]; linarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast
        rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
        field_simp [hp0]; nlinarith
      · simp only [mkVecR, tailSum_mkVecR_none]; push_cast
        rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))]
        field_simp [hp0]; nlinarith
  · rcases hy with ⟨j0, hj0, rfl⟩
    rw [hcast]
    refine ⟨hsome_nn _ _ _, by rw [tailSum_mkVecR_some hn _ _ hj0], ?_, ?_, ?_, ?_⟩ <;>
      simp [mkVecR, tailSum_mkVecR_some hn _ _ hj0] <;> nlinarith
  · rcases hy with ⟨j0, hj0, rfl⟩
    rw [hcast]
    refine ⟨hsome_nn _ _ _, by rw [tailSum_mkVecR_some hn _ _ hj0], ?_, ?_, ?_, ?_⟩ <;>
      simp [mkVecR, tailSum_mkVecR_some hn _ _ hj0,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;> nlinarith
  · rcases hy with ⟨j0, hj0, rfl⟩
    rw [hcast]
    refine ⟨hsome_nn _ _ _, by rw [tailSum_mkVecR_some hn _ _ hj0], ?_, ?_, ?_, ?_⟩ <;>
      simp [mkVecR, tailSum_mkVecR_some hn _ _ hj0, abs_neg,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (qOf p : ℝ))] <;> nlinarith

lemma seg_mem_hull {n p : ℕ} {hn : 2 ≤ n} {a b c : ℝ} {e : Option (Fin n)}
    (hpos : mkVecR hn c b e ∈ rationalHull (Hverts n p hn))
    (hneg : mkVecR hn (-c) b e ∈ rationalHull (Hverts n p hn))
    (hc : 0 < c) (ha : |a| ≤ c) :
    mkVecR hn a b e ∈ rationalHull (Hverts n p hn) := by
  let lam : ℝ := (c + a) / (2 * c)
  have h1 : 0 ≤ lam := div_nonneg (by linarith [(abs_le.mp ha).1]) (by linarith)
  have h2 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp ha).2])
    linarith
  have heq : mkVecR hn a b e = lam • mkVecR hn c b e + (1 - lam) • mkVecR hn (-c) b e := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkVecR]
    split_ifs
    · simp only [lam]; field_simp [hc.ne']; ring
    · ring
    · ring
    · ring
  rw [heq]
  exact (convex_convexHull ℝ _ hpos hneg h1 h2 (by ring))

lemma mem_FW_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ)
    (hx1 : ∀ j ∈ tailIdx n, 0 ≤ x j)
    (hx2 : tailSum x ≤ 1)
    (hx3 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ))
    (hx4 : x ⟨1, by omega⟩ = -(qOf p : ℝ)) :
    x ∈ rationalHull (Hverts n p hn) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hqpos : (0 : ℝ) < (qOf p : ℝ) := by nlinarith
  set q : ℝ := (qOf p : ℝ)
  set a : ℝ := x ⟨0, by omega⟩
  have hbase : mkVecR hn a (-q) none ∈ rationalHull (Hverts n p hn) := by
    refine seg_mem_hull ?_ ?_ hqpos hx3
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := none) (by simp [Hverts])
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := none) (by simp [Hverts])
  have htail : ∀ j ∈ tailIdx n, mkVecR hn a (-q) (some j) ∈ rationalHull (Hverts n p hn) := by
    intro j hj
    refine seg_mem_hull ?_ ?_ hqpos hx3
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := some j) (mem_Hverts_tailWp hj)
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := some j) (mem_Hverts_tailWm hj)
  let s := tailSum x
  have heq : x = (1 - s) • mkVecR hn a (-q) none +
      ∑ j ∈ tailIdx n, x j • mkVecR hn a (-q) (some j) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mkVecR]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [↓reduceIte, ← Finset.sum_mul, s, tailSum, a]
      ring
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi, hx4]
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ← Finset.sum_mul, s, tailSum, q]
        ring
      · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        simp only [hi0, hi1, ↓reduceIte, mul_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          have hne' : ¬ some j = some i := fun h => hne (Option.some.inj h)
          simp [hne']
        · intro h; exact absurd hi2 h
  rw [heq]
  -- Combine via Convex.sum_mem over Option (Fin n)
  let T : Finset (Option (Fin n)) := insert none ((tailIdx n).image some)
  let w : Option (Fin n) → ℝ := fun o => match o with | none => 1 - s | some j => x j
  let v : Option (Fin n) → (Fin n → ℝ) := fun o => mkVecR hn a (-q) o
  have hT_sum : ∑ o ∈ T, w o • v o =
      (1 - s) • mkVecR hn a (-q) none + ∑ j ∈ tailIdx n, x j • mkVecR hn a (-q) (some j) := by
    rw [Finset.sum_insert (by simp)]
    congr 1
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rw [← hT_sum]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro o ho
    simp only [T, Finset.mem_insert, Finset.mem_image] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · simp only [w, s]; linarith
    · exact hx1 j hj
  · rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    simp only [w, s, tailSum]; ring
  · intro o ho
    simp only [T, Finset.mem_insert, Finset.mem_image] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · exact hbase
    · exact htail j hj

lemma mem_FP_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ)
    (hx1 : ∀ j ∈ tailIdx n, 0 ≤ x j)
    (hx2 : tailSum x ≤ 1)
    (hx3 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ) * (1 - tailSum x))
    (hx4 : x ⟨1, by omega⟩ = 0) :
    x ∈ rationalHull (Hverts n p hn) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hqpos : (0 : ℝ) < (qOf p : ℝ) := by nlinarith
  set q : ℝ := (qOf p : ℝ)
  set s : ℝ := tailSum x
  have hej : ∀ j ∈ tailIdx n, mkVecR hn 0 0 (some j) ∈ rationalHull (Hverts n p hn) := by
    intro j hj
    simpa using mkVecR_mem_hull (hn := hn) (p := p) (a := (0 : ℚ)) (b := (0 : ℚ))
      (e := some j) (mem_Hverts_tailE hj)
  by_cases hs1 : s = 1
  · have hx0 : x ⟨0, by omega⟩ = 0 := by
      have : |x ⟨0, by omega⟩| ≤ 0 := by simpa [s, hs1] using hx3
      exact abs_nonpos_iff.mp this
    have heq : x = ∑ j ∈ tailIdx n, x j • mkVecR hn 0 0 (some j) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mkVecR]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, hx0]; simp
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi, hx4]; simp
        · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          simp only [hi0, hi1, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            have hne' : ¬ some j = some i := fun h => hne (Option.some.inj h)
            simp [hne']
          · intro h; exact absurd hi2 h
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem hx1 (by simpa [s, tailSum] using hs1) hej
  · have hs_le : s ≤ 1 := hx2
    have h1s : 0 < 1 - s := lt_of_le_of_ne (by linarith) (fun h => hs1 (by linarith))
    let a : ℝ := x ⟨0, by omega⟩ / (1 - s)
    have ha : |a| ≤ q := by
      simp only [a, abs_div, abs_of_pos h1s]
      exact (div_le_iff₀ h1s).mpr (by simpa [q, s] using hx3)
    have hbase : mkVecR hn a 0 none ∈ rationalHull (Hverts n p hn) := by
      refine seg_mem_hull ?_ ?_ hqpos ha
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ)) (b := (0 : ℚ))
          (e := none) (by simp [Hverts])
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ)) (b := (0 : ℚ))
          (e := none) (by simp [Hverts])
    let T : Finset (Option (Fin n)) := insert none ((tailIdx n).image some)
    let w : Option (Fin n) → ℝ := fun o => match o with | none => 1 - s | some j => x j
    let v : Option (Fin n) → (Fin n → ℝ) := fun o =>
      match o with | none => mkVecR hn a 0 none | some j => mkVecR hn 0 0 (some j)
    have heq : x = ∑ o ∈ T, w o • v o := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      ext i
      simp only [w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mkVecR]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [hi0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, a, hi]
        exact (mul_div_cancel₀ _ h1s.ne').symm
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          simp [hi0, hi1, hi, hx4]
        · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          simp only [hi0, hi1, ↓reduceIte, mul_zero, zero_add]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            have hne' : ¬ some j = some i := fun h => hne (Option.some.inj h)
            simp [hne']
          · intro h; exact absurd hi2 h
    rw [heq]
    refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · exact h1s.le
      · exact hx1 j hj
    · rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [w, s, tailSum]; ring
    · intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · exact hbase
      · exact hej j hj

lemma mem_Wn_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ)
    (hx1 : ∀ j ∈ tailIdx n, 0 ≤ x j)
    (hx3 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ))
    (hx4 : -(p : ℝ) * (x ⟨1, by omega⟩ + (qOf p : ℝ)) + tailSum x ≤ 1)
    (hx_le : x ⟨1, by omega⟩ ≤ -(qOf p : ℝ)) :
    x ∈ rationalHull (Hverts n p hn) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hqpos : (0 : ℝ) < (qOf p : ℝ) := by nlinarith
  set q : ℝ := (qOf p : ℝ)
  set s : ℝ := tailSum x
  set x0 : ℝ := x ⟨0, by omega⟩
  set x1 : ℝ := x ⟨1, by omega⟩
  let u : ℝ := -(p : ℝ) * (x1 + q)
  have hu_nn : 0 ≤ u := by simp only [u]; nlinarith
  have hu_sum : u + s ≤ 1 := by simpa [u, s, x1, q] using hx4
  have hbase0 : mkVecR hn x0 (-q) none ∈ rationalHull (Hverts n p hn) := by
    refine seg_mem_hull ?_ ?_ hqpos hx3
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := none) (by simp [Hverts])
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := none) (by simp [Hverts])
  have hbase1 : mkVecR hn x0 (-q - 1 / (p : ℝ)) none ∈ rationalHull (Hverts n p hn) := by
    refine seg_mem_hull ?_ ?_ hqpos hx3
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ))
        (b := -(qOf p : ℚ) - 1 / (p : ℚ)) (e := none) (by simp [Hverts])
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ))
        (b := -(qOf p : ℚ) - 1 / (p : ℚ)) (e := none) (by simp [Hverts])
  have htail : ∀ j ∈ tailIdx n, mkVecR hn x0 (-q) (some j) ∈ rationalHull (Hverts n p hn) := by
    intro j hj
    refine seg_mem_hull ?_ ?_ hqpos hx3
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := some j) (mem_Hverts_tailWp hj)
    · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ)) (b := -(qOf p : ℚ))
        (e := some j) (mem_Hverts_tailWm hj)
  let T : Finset (Sum Bool (Fin n)) :=
    insert (Sum.inl false) (insert (Sum.inl true) ((tailIdx n).image Sum.inr))
  let w : Sum Bool (Fin n) → ℝ := fun o =>
    match o with
    | Sum.inl false => 1 - u - s
    | Sum.inl true => u
    | Sum.inr j => x j
  let v : Sum Bool (Fin n) → (Fin n → ℝ) := fun o =>
    match o with
    | Sum.inl false => mkVecR hn x0 (-q) none
    | Sum.inl true => mkVecR hn x0 (-q - 1 / (p : ℝ)) none
    | Sum.inr j => mkVecR hn x0 (-q) (some j)
  have hnot1 : Sum.inl false ∉ insert (Sum.inl true) ((tailIdx n).image Sum.inr) := by simp
  have hnot2 : Sum.inl true ∉ (tailIdx n).image Sum.inr := by simp
  have heq : x = ∑ o ∈ T, w o • v o := by
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    ext i
    simp only [w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mkVecR]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [↓reduceIte, ← Finset.sum_mul, s, tailSum, x0]
      ring
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ← Finset.sum_mul, s, tailSum, u, x1]
        field_simp [hp0]; ring
      · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        simp only [hi0, hi1, ↓reduceIte, mul_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          have hne' : ¬ some j = some i := fun h => hne (Option.some.inj h)
          simp [hne']
        · intro h; exact absurd hi2 h
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro o ho
    simp only [T, Finset.mem_insert, Finset.mem_image] at ho
    rcases ho with rfl | rfl | ⟨j, hj, rfl⟩
    · simp only [w]; linarith
    · exact hu_nn
    · exact hx1 j hj
  · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp only [w, s, tailSum]; ring
  · intro o ho
    simp only [T, Finset.mem_insert, Finset.mem_image] at ho
    rcases ho with rfl | rfl | ⟨j, hj, rfl⟩
    · exact hbase0
    · exact hbase1
    · exact htail j hj

lemma mem_Mn_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ)
    (hx1 : ∀ j ∈ tailIdx n, 0 ≤ x j)
    (hx2 : tailSum x ≤ 1)
    (hx3 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ))
    (hx5 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ) * (1 - tailSum x) - x ⟨1, by omega⟩)
    (hlo : -(qOf p : ℝ) < x ⟨1, by omega⟩)
    (hhi : x ⟨1, by omega⟩ < 0) :
    x ∈ rationalHull (Hverts n p hn) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hqpos : (0 : ℝ) < (qOf p : ℝ) := by nlinarith
  set q : ℝ := (qOf p : ℝ)
  set s : ℝ := tailSum x
  set x0 : ℝ := x ⟨0, by omega⟩
  set x1 : ℝ := x ⟨1, by omega⟩
  let y : ℝ := -x1
  have hy0 : 0 < y := by simp only [y]; linarith
  have hyq : y < q := by simp only [y]; linarith
  let t : ℝ := y / q
  have ht0 : 0 < t := div_pos hy0 hqpos
  have ht1 : t < 1 := (div_lt_one hqpos).mpr hyq
  have h1t : 0 < 1 - t := by linarith
  by_cases hst : s ≤ t
  · let a : Fin n → ℝ := fun i =>
      if i.val = 0 then x0 else if i.val = 1 then 0 else 0
    let b : Fin n → ℝ := fun i =>
      if i.val = 0 then x0 else if i.val = 1 then -q else x i / t
    have ha_mem : a ∈ rationalHull (Hverts n p hn) := by
      refine mem_FP_hull hn hp a ?_ ?_ ?_ ?_
      · intro j hj
        have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        simp [a, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
      · have hts : tailSum a = 0 := Finset.sum_eq_zero fun j hj => by
          have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
          simp [a, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
        rw [hts]; norm_num
      · have hts : tailSum a = 0 := Finset.sum_eq_zero fun j hj => by
          have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
          simp [a, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
        rw [hts]; simpa [a, x0, q] using hx3
      · simp [a]
    have hb_mem : b ∈ rationalHull (Hverts n p hn) := by
      refine mem_FW_hull hn hp b ?_ ?_ ?_ ?_
      · intro j hj
        have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [b, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, ↓reduceIte]
        exact div_nonneg (hx1 j hj) ht0.le
      · have hts : tailSum b = s / t := by
          simp only [tailSum, b]
          have : ∑ j ∈ tailIdx n, (if j.val = 0 then x0 else if j.val = 1 then -q else x j / t) =
              ∑ j ∈ tailIdx n, x j / t :=
            Finset.sum_congr rfl fun j hj => by
              have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
              simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
          rw [this, ← Finset.sum_div]
          rfl
        rw [hts]
        exact (div_le_one ht0).mpr hst
      · simpa [b, x0, q] using hx3
      · simp [b, q]
    have heq : x = (1 - t) • a + t • b := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simp only [↓reduceIte, x0]; ring
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi]; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, t, y, x1]
          field_simp [hqpos.ne']; ring
        · simp only [hi0, hi1, ↓reduceIte, mul_zero, zero_add]
          exact (mul_div_cancel₀ _ ht0.ne').symm
    rw [heq]
    exact convex_convexHull ℝ _ ha_mem hb_mem h1t.le ht0.le (by ring)
  · push Not at hst
    have hs0 : 0 < s := lt_trans ht0 hst
    let A : ℝ := q * (1 - s)
    let B : ℝ := y
    have hA_nn : 0 ≤ A := mul_nonneg hqpos.le (by linarith)
    have hAB : 0 < A + B := by linarith
    have hx5' : |x0| ≤ A + B := by
      change |x ⟨0, by omega⟩| ≤ (qOf p : ℝ) * (1 - tailSum x) + (-x ⟨1, by omega⟩)
      linarith
    let a0 : ℝ := (A / (A + B)) * x0 / (1 - t)
    let b0 : ℝ := (B / (A + B)) * x0 / t
    let a : Fin n → ℝ := fun i =>
      if i.val = 0 then a0
      else if i.val = 1 then 0
      else ((s - t) / (s * (1 - t))) * x i
    let b : Fin n → ℝ := fun i =>
      if i.val = 0 then b0
      else if i.val = 1 then -q
      else x i / s
    have ha_ts : tailSum a = (s - t) / (1 - t) := by
      simp only [tailSum, a]
      have h1 : ∑ j ∈ tailIdx n,
          (if j.val = 0 then a0 else if j.val = 1 then 0 else ((s - t) / (s * (1 - t))) * x j) =
          ∑ j ∈ tailIdx n, ((s - t) / (s * (1 - t))) * x j :=
        Finset.sum_congr rfl fun j hj => by
          have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
          simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
      rw [h1, ← Finset.mul_sum]
      change ((s - t) / (s * (1 - t))) * s = (s - t) / (1 - t)
      field_simp [hs0.ne', h1t.ne']
    have ha_mem : a ∈ rationalHull (Hverts n p hn) := by
      refine mem_FP_hull hn hp a ?_ ?_ ?_ ?_
      · intro j hj
        have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [a, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, ↓reduceIte]
        exact mul_nonneg (div_nonneg (by linarith) (mul_pos hs0 h1t).le) (hx1 j hj)
      · rw [ha_ts]
        exact (div_le_one h1t).mpr (by linarith)
      · rw [ha_ts]
        simp only [a, ↓reduceIte, a0]
        have h1sa : (qOf p : ℝ) * (1 - (s - t) / (1 - t)) = A / (1 - t) := by
          simp only [A, q]; field_simp [h1t.ne']; ring
        rw [h1sa, abs_div, abs_mul, abs_div, abs_of_nonneg hA_nn, abs_of_pos hAB, abs_of_pos h1t]
        have hmul : A / (A + B) * |x0| ≤ A := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hAB]
          exact mul_le_mul_of_nonneg_left hx5' hA_nn
        exact div_le_div_of_nonneg_right hmul h1t.le
      · simp [a]
    have hb_mem : b ∈ rationalHull (Hverts n p hn) := by
      refine mem_FW_hull hn hp b ?_ ?_ ?_ ?_
      · intro j hj
        have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [b, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, ↓reduceIte]
        exact div_nonneg (hx1 j hj) hs0.le
      · have hts : tailSum b = 1 := by
          simp only [tailSum, b]
          have h1 : ∑ j ∈ tailIdx n,
              (if j.val = 0 then b0 else if j.val = 1 then -q else x j / s) =
              ∑ j ∈ tailIdx n, x j / s :=
            Finset.sum_congr rfl fun j hj => by
              have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
              simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
          rw [h1, ← Finset.sum_div]
          exact div_self hs0.ne'
        rw [hts]
      · simp only [b, ↓reduceIte, b0]
        rw [abs_div, abs_mul, abs_div, abs_of_pos hy0, abs_of_pos hAB, abs_of_pos ht0]
        have hmul : B / (A + B) * |x0| ≤ B := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hAB]
          exact mul_le_mul_of_nonneg_left hx5' hy0.le
        have hdiv : B / (A + B) * |x0| / t ≤ B / t := div_le_div_of_nonneg_right hmul ht0.le
        have hBt : B / t = (qOf p : ℝ) := by simp only [B, t, q]; field_simp [hy0.ne', hqpos.ne']
        linarith
      · simp [b, q]
    have heq : x = (1 - t) • a + t • b := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simp only [↓reduceIte, a0, b0, x0]
        field_simp [h1t.ne', ht0.ne', hAB.ne']
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi]; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, t, y, x1]
          field_simp [hqpos.ne']; ring
        · simp only [hi0, hi1, ↓reduceIte]
          field_simp [hs0.ne', h1t.ne']; ring
    rw [heq]
    exact convex_convexHull ℝ _ ha_mem hb_mem h1t.le ht0.le (by ring)

lemma mem_P2_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (u vy : ℝ)
    (hvy0 : 0 ≤ vy)
    (hu1 : |u| ≤ (qOf p : ℝ) - vy)
    (hu2 : (p : ℝ) ^ 2 * vy + ((p : ℝ) - 1) * |u| ≤ (p : ℝ) * (qOf p : ℝ)) :
    mkVecR hn u vy none ∈ rationalHull (Hverts n p hn) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hq3 : (3 : ℝ) ≤ (qOf p : ℝ) := by nlinarith
  have hqpos : (0 : ℝ) < (qOf p : ℝ) := by linarith
  set q : ℝ := (qOf p : ℝ)
  by_cases hvy1 : vy ≤ 1
  · have hqv : 0 < q - vy := by linarith
    let a0 : ℝ := q / (q - vy) * u
    let a1 : ℝ := (q - 1) / (q - vy) * u
    have ha0 : |a0| ≤ q := by
      simp only [a0, abs_mul, abs_div, abs_of_pos hqpos, abs_of_pos hqv]
      rw [div_mul_eq_mul_div, div_le_iff₀ hqv]
      exact mul_le_mul_of_nonneg_left hu1 hqpos.le
    have ha1 : |a1| ≤ q - 1 := by
      have hq1 : 0 < q - 1 := by linarith
      simp only [a1, abs_mul, abs_div, abs_of_pos hq1, abs_of_pos hqv]
      rw [div_mul_eq_mul_div, div_le_iff₀ hqv]
      exact mul_le_mul_of_nonneg_left hu1 hq1.le
    have hseg0 : mkVecR hn a0 0 none ∈ rationalHull (Hverts n p hn) := by
      refine seg_mem_hull ?_ ?_ hqpos ha0
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ))
          (b := (0 : ℚ)) (e := none) (by simp [Hverts])
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -(qOf p : ℚ))
          (b := (0 : ℚ)) (e := none) (by simp [Hverts])
    have hseg1 : mkVecR hn a1 1 none ∈ rationalHull (Hverts n p hn) := by
      refine seg_mem_hull ?_ ?_ (by linarith) ha1
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ) - 1)
          (b := (1 : ℚ)) (e := none) (by simp [Hverts])
      · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -((qOf p : ℚ) - 1))
          (b := (1 : ℚ)) (e := none) (by simp [Hverts])
    have heq2 : mkVecR hn u vy none =
        (1 - vy) • mkVecR hn a0 0 none + vy • mkVecR hn a1 1 none := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkVecR, reduceCtorEq, ↓reduceIte]
      split_ifs
      · simp only [a0, a1]; field_simp [hqv.ne']; ring
      · ring
      · ring
    rw [heq2]
    exact convex_convexHull ℝ _ hseg0 hseg1 (by linarith) hvy0 (by ring)
  · push Not at hvy1
    have hqp_gt : 1 < q / (p : ℝ) := by
      rw [one_lt_div (by linarith)]
      nlinarith
    have hvy_le : vy ≤ q / (p : ℝ) := by
      have h1 : (p : ℝ) ^ 2 * vy ≤ (p : ℝ) * q := by
        have : 0 ≤ ((p : ℝ) - 1) * |u| := mul_nonneg (by linarith) (abs_nonneg _)
        linarith
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hw_mem : mkVecR hn 0 (q / (p : ℝ)) none ∈ rationalHull (Hverts n p hn) := by
      simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (0 : ℚ))
        (b := (qOf p : ℚ) / (p : ℚ)) (e := none) (by simp [Hverts])
    by_cases htop : vy = q / (p : ℝ)
    · have hu0 : u = 0 := by
        have h1 : (p : ℝ) ^ 2 * (q / (p : ℝ)) = (p : ℝ) * q := by
          field_simp [hp0]
        rw [htop, h1] at hu2
        have h2 : |u| ≤ 0 := by nlinarith
        exact abs_nonpos_iff.mp h2
      rw [htop, hu0]
      exact hw_mem
    · have hden : 0 < q / (p : ℝ) - 1 := by linarith
      let tau : ℝ := (vy - 1) / (q / (p : ℝ) - 1)
      have htau0 : 0 ≤ tau := div_nonneg (by linarith) hden.le
      have htau1 : tau < 1 :=
        (div_lt_one hden).mpr (lt_of_le_of_ne (sub_le_sub_right hvy_le 1) (fun h => htop (by linarith)))
      have h1tau : 0 < 1 - tau := by linarith
      let a1 : ℝ := u / (1 - tau)
      have ha1 : |a1| ≤ q - 1 := by
        simp only [a1, abs_div, abs_of_pos h1tau]
        rw [div_le_iff₀ h1tau]
        have h1tau_eq : 1 - tau = (q / (p : ℝ) - vy) / (q / (p : ℝ) - 1) := by
          simp only [tau]
          rw [one_sub_div hden.ne']
          ring
        rw [h1tau_eq]
        have hrhs : (q - 1) * ((q / (p : ℝ) - vy) / (q / (p : ℝ) - 1)) =
            ((p : ℝ) * q - (p : ℝ) ^ 2 * vy) / ((p : ℝ) - 1) := by
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hqp_sub : q / (p : ℝ) - 1 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) := by
            field_simp [hp0]; rw [hqR]; ring
          have hq1_fac : q - 1 = (p : ℝ) * ((p : ℝ) - 1) := by rw [hqR]; ring
          rw [hqp_sub, hq1_fac]
          field_simp [hp0, hp1]
        rw [hrhs, le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
        linarith
      have hseg1 : mkVecR hn a1 1 none ∈ rationalHull (Hverts n p hn) := by
        refine seg_mem_hull ?_ ?_ (by linarith) ha1
        · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := (qOf p : ℚ) - 1)
            (b := (1 : ℚ)) (e := none) (by simp [Hverts])
        · simpa [q] using mkVecR_mem_hull (hn := hn) (p := p) (a := -((qOf p : ℚ) - 1))
            (b := (1 : ℚ)) (e := none) (by simp [Hverts])
      have heq2 : mkVecR hn u vy none =
          tau • mkVecR hn 0 (q / (p : ℝ)) none + (1 - tau) • mkVecR hn a1 1 none := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkVecR, reduceCtorEq, ↓reduceIte]
        split_ifs
        · simp only [a1]; field_simp [h1tau.ne']; ring
        · simp only [tau]
          have h1 : (vy - 1) / (q / (p : ℝ) - 1) * (q / (p : ℝ)) +
              (1 - (vy - 1) / (q / (p : ℝ) - 1)) * 1 =
              1 + (vy - 1) / (q / (p : ℝ) - 1) * (q / (p : ℝ) - 1) := by ring
          rw [h1, div_mul_cancel₀ _ hden.ne']; ring
        · ring
      rw [heq2]
      exact convex_convexHull ℝ _ hw_mem hseg1 htau0 h1tau.le (by ring)

lemma mem_Pn_hull {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (x : Fin n → ℝ)
    (hx1 : ∀ j ∈ tailIdx n, 0 ≤ x j)
    (hx2 : tailSum x ≤ 1)
    (hx5 : |x ⟨0, by omega⟩| ≤ (qOf p : ℝ) * (1 - tailSum x) - x ⟨1, by omega⟩)
    (hx6 : (p : ℝ) ^ 2 * x ⟨1, by omega⟩ + ((p : ℝ) - 1) * |x ⟨0, by omega⟩| ≤
      (p : ℝ) * (qOf p : ℝ) * (1 - tailSum x))
    (hx1_nn : 0 ≤ x ⟨1, by omega⟩) :
    x ∈ rationalHull (Hverts n p hn) := by
  set q : ℝ := (qOf p : ℝ)
  set s : ℝ := tailSum x
  set x0 : ℝ := x ⟨0, by omega⟩
  set x1 : ℝ := x ⟨1, by omega⟩
  have hej : ∀ j ∈ tailIdx n, mkVecR hn 0 0 (some j) ∈ rationalHull (Hverts n p hn) := by
    intro j hj
    simpa using mkVecR_mem_hull (hn := hn) (p := p) (a := (0 : ℚ)) (b := (0 : ℚ))
      (e := some j) (mem_Hverts_tailE hj)
  by_cases hs1 : s = 1
  · have hx1_0 : x1 = 0 := by
      have h1 : |x0| ≤ -x1 := by simpa [s, hs1, x0, x1, q] using hx5
      have h2 : 0 ≤ |x0| := abs_nonneg _
      linarith
    exact mem_FP_hull hn hp x hx1 hx2 (by simpa [s, hs1, hx1_0] using hx5) hx1_0
  · have hs_le : s ≤ 1 := hx2
    have h1s : 0 < 1 - s := lt_of_le_of_ne (by linarith) (fun h => hs1 (by linarith))
    let u : ℝ := x0 / (1 - s)
    let vy : ℝ := x1 / (1 - s)
    have hvy0 : 0 ≤ vy := div_nonneg hx1_nn h1s.le
    have hu_ineq1 : |u| ≤ q - vy := by
      simp only [u, vy, abs_div, abs_of_pos h1s]
      rw [show q - x1 / (1 - s) = (q * (1 - s) - x1) / (1 - s) by field_simp [h1s.ne']]
      exact div_le_div_of_nonneg_right (by simpa [s, x0, x1, q] using hx5) h1s.le
    have hu_ineq2 : (p : ℝ) ^ 2 * vy + ((p : ℝ) - 1) * |u| ≤ (p : ℝ) * q := by
      simp only [u, vy, abs_div, abs_of_pos h1s]
      have h1 : (p : ℝ) ^ 2 * (x1 / (1 - s)) + ((p : ℝ) - 1) * (|x0| / (1 - s)) =
          ((p : ℝ) ^ 2 * x1 + ((p : ℝ) - 1) * |x0|) / (1 - s) := by ring
      rw [h1, div_le_iff₀ h1s]
      simpa [s, x0, x1, q] using hx6
    have hbase_mem : mkVecR hn u vy none ∈ rationalHull (Hverts n p hn) :=
      mem_P2_hull hn hp u vy hvy0 hu_ineq1 hu_ineq2
    let T : Finset (Option (Fin n)) := insert none ((tailIdx n).image some)
    let w : Option (Fin n) → ℝ := fun o => match o with | none => 1 - s | some j => x j
    let v : Option (Fin n) → (Fin n → ℝ) := fun o =>
      match o with | none => mkVecR hn u vy none | some j => mkVecR hn 0 0 (some j)
    have heq : x = ∑ o ∈ T, w o • v o := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      ext i
      simp only [w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mkVecR]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simp only [↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, u, x0]
        exact (mul_div_cancel₀ _ h1s.ne').symm
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi]
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, Finset.sum_const_zero,
            add_zero, vy, x1]
          exact (mul_div_cancel₀ _ h1s.ne').symm
        · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          simp only [hi0, hi1, ↓reduceIte, mul_zero, zero_add]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            have hne' : ¬ some j = some i := fun h => hne (Option.some.inj h)
            simp [hne']
          · intro h; exact absurd hi2 h
    rw [heq]
    refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · exact h1s.le
      · exact hx1 j hj
    · rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [w, s, tailSum]; ring
    · intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · exact hbase_mem
      · exact hej j hj

lemma Hset_subset_rationalHull (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    Hset n p hn ⊆ rationalHull (Hverts n p hn) := by
  intro x hx
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  by_cases h1 : x ⟨1, by omega⟩ ≤ -(qOf p : ℝ)
  · exact mem_Wn_hull hn hp x hx1 hx3 hx4 h1
  · push Not at h1
    by_cases h2 : x ⟨1, by omega⟩ < 0
    · exact mem_Mn_hull hn hp x hx1 hx2 hx3 hx5 h1 h2
    · push Not at h2
      exact mem_Pn_hull hn hp x hx1 hx2 hx5 hx6 h2

lemma rationalHull_Hverts (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    rationalHull (Hverts n p hn) = Hset n p hn :=
  Set.Subset.antisymm
    (convexHull_min (Hverts_subset_Hset n p hn hp) (convex_Hset n p hn hp))
    (Hset_subset_rationalHull n p hn hp)

lemma affineSpan_Hset (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    affineSpan ℝ (Hset n p hn) = ⊤ := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (qOf p : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 1 := qOf_cast_real p hp
  have hq3 : (3 : ℝ) ≤ (qOf p : ℝ) := by nlinarith
  have hq1N : 1 ≤ qOf p := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (qOf p : ℝ))
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine affineSpan_eq_top_of_zero_and_single ?_ ?_
  · refine ⟨fun _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [tailSum] <;> nlinarith
  · intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hts : tailSum (Pi.single i (1 : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
        have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        simp [show j ≠ i from fun h => by omega]
      refine ⟨fun j hj => by simp [show j ≠ i from fun h => by
          have := (Finset.mem_filter.mp hj).2; omega], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hts]; norm_num
      · simp [hi]; omega
      · rw [hts]; simp [hi, h10]; nlinarith
      · rw [hts]; simp [hi, h10]; omega
      · rw [hts]; simp [hi, h10]; nlinarith
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hts : tailSum (Pi.single i (1 : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
          have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
          simp [show j ≠ i from fun h => by omega]
        refine ⟨fun j hj => by simp [show j ≠ i from fun h => by
            have := (Finset.mem_filter.mp hj).2; omega], ?_, ?_, ?_, ?_, ?_⟩
        · rw [hts]; norm_num
        · simp [hi, h01]
        · rw [hts]; simp [hi]; nlinarith
        · rw [hts]; simp [hi, h01]; omega
        · rw [hts]; simp [hi, h01]; nlinarith
      · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        have hts : tailSum (Pi.single i (1 : ℝ)) = 1 := by
          rw [tailSum, Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd hi2 h
        have h0 : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        have h1 : (⟨1, by omega⟩ : Fin n) ≠ i := fun h => hi1 (congrArg Fin.val h).symm
        refine ⟨fun j _ => by by_cases hji : j = i <;> simp [hji],
          by rw [hts], ?_, ?_, ?_, ?_⟩ <;>
          simp [hts, h0, h1] <;> nlinarith

/-! ### Part 7: Exact lattice count of k • Hset for k ≥ 1 -/

lemma sum_Icc_mid_slice (q K m : ℕ) (hq : 3 ≤ q) (hK : 1 ≤ K) (hm : m ≤ K) :
    ((∑ y ∈ Finset.Icc 1 (q * K - 1), (2 * min (q * K) (q * m + y) + 1) : ℕ) : ℚ) =
      ((q : ℚ) ^ 2 * (K : ℚ) ^ 2 - 1) +
        (2 * (q : ℚ) ^ 2 * (K : ℚ) - (q : ℚ)) * (m : ℚ) -
        (q : ℚ) ^ 2 * (m : ℚ) ^ 2 := by
  set s := K - m
  have hms : m + s = K := Nat.add_sub_of_le hm
  have hqK : 3 ≤ q * K := by nlinarith
  by_cases hm0 : m = 0
  · have hmin : ∀ y ∈ Finset.Icc 1 (q * K - 1), min (q * K) (q * m + y) = y := by
      intro y hy; simp only [Finset.mem_Icc] at hy; rw [hm0]; simp; omega
    rw [Finset.sum_congr rfl fun y hy => by rw [hmin y hy]]
    have hsum : ∑ y ∈ Finset.Icc 1 (q * K - 1), (2 * y + 1) = (q * K) ^ 2 - 1 := by
      have hid := sum_Icc_one_id_two (q * K - 1)
      have h1 : ∑ y ∈ Finset.Icc 1 (q * K - 1), (2 * y + 1) =
          2 * ∑ y ∈ Finset.Icc 1 (q * K - 1), y + (q * K - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
        simp
      rw [h1, hid]
      zify [show 1 ≤ q * K by omega, show 1 ≤ (q * K) ^ 2 by nlinarith]
      ring
    rw [hsum, hm0]
    rw [Nat.cast_sub (show 1 ≤ (q * K) ^ 2 by nlinarith)]
    push_cast; ring
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hqs_lt : q * s ≤ q * K - 1 := by
      have : q * s + q * m = q * K := by rw [← Nat.mul_add, add_comm, hms]
      have : 3 ≤ q * m := by nlinarith
      omega
    have hsplit : Finset.Icc 1 (q * K - 1) =
        Finset.Icc 1 (q * s) ∪ Finset.Icc (q * s + 1) (q * K - 1) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * s)) (Finset.Icc (q * s + 1) (q * K - 1)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_Icc] at hy1 hy2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft :
        ∑ y ∈ Finset.Icc 1 (q * s), (2 * min (q * K) (q * m + y) + 1) =
          q * s * (2 * q * m + q * s + 2) := by
      have hmin : ∀ y ∈ Finset.Icc 1 (q * s), min (q * K) (q * m + y) = q * m + y := by
        intro y hy
        simp only [Finset.mem_Icc] at hy
        refine min_eq_right ?_
        have : q * m + q * s = q * K := by rw [← Nat.mul_add, hms]
        omega
      rw [Finset.sum_congr rfl fun y hy => by rw [hmin y hy]]
      have h1 : ∑ y ∈ Finset.Icc 1 (q * s), (2 * (q * m + y) + 1) =
          (2 * q * m + 1) * (q * s) + 2 * ∑ y ∈ Finset.Icc 1 (q * s), y := by
        have hstep : ∀ y, 2 * (q * m + y) + 1 = (2 * q * m + 1) + 2 * y := fun y => by ring
        rw [Finset.sum_congr rfl fun y _ => hstep y, Finset.sum_add_distrib, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, ← Finset.mul_sum]
        ring
      rw [h1, sum_Icc_one_id_two]
      ring
    have hright :
        ∑ y ∈ Finset.Icc (q * s + 1) (q * K - 1), (2 * min (q * K) (q * m + y) + 1) =
          (q * m - 1) * (2 * q * K + 1) := by
      have hmin : ∀ y ∈ Finset.Icc (q * s + 1) (q * K - 1), min (q * K) (q * m + y) = q * K := by
        intro y hy
        simp only [Finset.mem_Icc] at hy
        refine min_eq_left ?_
        have : q * m + q * s = q * K := by rw [← Nat.mul_add, hms]
        omega
      rw [Finset.sum_congr rfl fun y hy => by rw [hmin y hy], Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hcard : q * K - 1 + 1 - (q * s + 1) = q * m - 1 := by
        have : q * m + q * s = q * K := by rw [← Nat.mul_add, hms]
        omega
      rw [hcard]; ring
    rw [hleft, hright]
    have hqm1 : 1 ≤ q * m := by nlinarith
    have hsQ : (s : ℚ) = (K : ℚ) - (m : ℚ) := Nat.cast_sub hm
    have hsubQ : ((q * m - 1 : ℕ) : ℚ) = (q : ℚ) * (m : ℚ) - 1 := by
      rw [Nat.cast_sub hqm1]; push_cast; rfl
    push_cast [hsubQ, hsQ]
    ring

lemma card_Icc_int_abs (B : ℕ) : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  omega

def inHk {n : ℕ} (hn : 2 ≤ n) (p K : ℕ) (z : Fin n → ℤ) : Prop :=
  let q : ℕ := qOf p
  let s : ℤ := ∑ j ∈ tailIdx n, z j
  (∀ j ∈ tailIdx n, 0 ≤ z j) ∧
  s ≤ (K : ℤ) ∧
  |z ⟨0, by omega⟩| ≤ (q * K : ℤ) ∧
  -(p : ℤ) * (z ⟨1, by omega⟩ + (q * K : ℤ)) + s ≤ (K : ℤ) ∧
  |z ⟨0, by omega⟩| ≤ (q : ℤ) * ((K : ℤ) - s) - z ⟨1, by omega⟩ ∧
  (p : ℤ) ^ 2 * z ⟨1, by omega⟩ + ((p : ℤ) - 1) * |z ⟨0, by omega⟩| ≤
    (p : ℤ) * (q : ℤ) * ((K : ℤ) - s)

open Classical in
noncomputable def HfinSet {n : ℕ} (hn : 2 ≤ n) (p K : ℕ) : Finset (Fin n → ℤ) :=
  let B : ℤ := ((qOf p + 1) * K : ℤ)
  (Fintype.piFinset fun _ : Fin n => Finset.Icc (-B) B).filter (inHk hn p K)

def packVec {n : ℕ} (hn : 2 ≤ n) (z0 z1 : ℤ) (t : Fin (n - 2) → ℕ) : Fin n → ℤ := fun i =>
  if _ : i.val = 0 then z0
  else if _ : i.val = 1 then z1
  else (t ⟨i.val - 2, by omega⟩ : ℤ)

def unpackT {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℤ) : Fin (n - 2) → ℕ :=
  fun j => (z ⟨j.val + 2, by omega⟩).toNat

lemma packVec_tailSum {n : ℕ} (hn : 2 ≤ n) (z0 z1 : ℤ) (t : Fin (n - 2) → ℕ) :
    ∑ j ∈ tailIdx n, packVec hn z0 z1 t j = ((∑ j : Fin (n - 2), t j : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_bij (fun j hj => ⟨j.val - 2, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j1 hj1 j2 hj2 h
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    have hv := congrArg Fin.val h
    simp only at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.val + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    ext; simp
  · intro j hj
    have h2 := (Finset.mem_filter.mp hj).2
    simp [packVec, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

lemma unpackT_tailSum {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℤ) (hz : ∀ j ∈ tailIdx n, 0 ≤ z j) :
    ((∑ j : Fin (n - 2), unpackT hn z j : ℕ) : ℤ) = ∑ j ∈ tailIdx n, z j := by
  rw [Nat.cast_sum]
  refine Finset.sum_bij (fun j _ => ⟨j.val + 2, by omega⟩) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
  · intro j hj
    have h2 := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  · intro j _
    have hj : (⟨j.val + 2, by omega⟩ : Fin n) ∈ tailIdx n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    exact Int.toNat_of_nonneg (hz _ hj)

lemma packVec_unpackT {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℤ) (hz : ∀ j ∈ tailIdx n, 0 ≤ z j) :
    packVec hn (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (unpackT hn z) = z := by
  ext i
  simp only [packVec, unpackT]
  split_ifs with h0 h1
  · congr 1; exact Fin.ext h0.symm
  · congr 1; exact Fin.ext h1.symm
  · have hi : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have heq : (⟨i.val - 2 + 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [heq]
    exact Int.toNat_of_nonneg (hz i hi)

lemma unpackT_packVec {n : ℕ} (hn : 2 ≤ n) (z0 z1 : ℤ) (t : Fin (n - 2) → ℕ) :
    unpackT hn (packVec hn z0 z1 t) = t := by
  ext j; simp [unpackT, packVec]

lemma mem_HfinSet_iff {n p K : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    ∀ z : Fin n → ℤ, z ∈ HfinSet hn p K ↔ inHk hn p K z := by
  set q := qOf p
  have hq_eq : q + p = p ^ 2 + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qOf]; omega
  have hq3 : 3 ≤ q := by nlinarith
  have hq_ge_p : p ≤ q := by nlinarith
  intro z
  simp only [HfinSet, Finset.mem_filter]
  refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]
  rcases hz with ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩
  intro i
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]; have := abs_le.mp hz3
    push_cast; constructor <;> nlinarith
  · by_cases hi1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi]
      have hs_nn : 0 ≤ ∑ j ∈ tailIdx n, z j := Finset.sum_nonneg hz1
      have h0 : 0 ≤ ((p : ℤ) - 1) * |z ⟨0, by omega⟩| := mul_nonneg (by omega) (abs_nonneg _)
      have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hlo : -(((qOf p : ℤ) + 1) * (K : ℤ)) ≤ z ⟨1, by omega⟩ := by
        push_cast at hz4
        have h1 : -(K : ℤ) ≤ (p : ℤ) * (z ⟨1, by omega⟩ + (qOf p : ℤ) * (K : ℤ)) := by linarith
        have hpK : (K : ℤ) ≤ (p : ℤ) * (K : ℤ) := by nlinarith
        have h2 : (0 : ℤ) ≤ (p : ℤ) * (z ⟨1, by omega⟩ + ((qOf p : ℤ) + 1) * (K : ℤ)) := by
          have heq : (p : ℤ) * (z ⟨1, by omega⟩ + ((qOf p : ℤ) + 1) * (K : ℤ)) =
              (p : ℤ) * (z ⟨1, by omega⟩ + (qOf p : ℤ) * (K : ℤ)) + (p : ℤ) * (K : ℤ) := by ring
          linarith
        have h3 : (0 : ℤ) ≤ z ⟨1, by omega⟩ + ((qOf p : ℤ) + 1) * (K : ℤ) :=
          nonneg_of_mul_nonneg_right h2 (by omega : (0 : ℤ) < (p : ℤ))
        linarith
      have hhi : z ⟨1, by omega⟩ ≤ (qOf p : ℤ) * (K : ℤ) := by
        have hpq_sum_nn : 0 ≤ (p : ℤ) * (qOf p : ℤ) * ∑ j ∈ tailIdx n, z j :=
          mul_nonneg (by positivity) hs_nn
        rw [mul_sub] at hz6
        have h1 : (p : ℤ) ^ 2 * z ⟨1, by omega⟩ ≤ (p : ℤ) * (qOf p : ℤ) * (K : ℤ) := by
          linarith
        have h2 : (p : ℤ) * (qOf p : ℤ) * (K : ℤ) ≤ (p : ℤ) ^ 2 * ((qOf p : ℤ) * (K : ℤ)) := by
          have hqK_nn : 0 ≤ (qOf p : ℤ) * (K : ℤ) := by positivity
          have hp_le : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right hp_le hqK_nn
          linarith
        exact le_of_mul_le_mul_left (h1.trans h2) (by positivity : (0 : ℤ) < (p : ℤ) ^ 2)
      push_cast; constructor <;> linarith
    · have hi2 : i ∈ tailIdx n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      have h0 : 0 ≤ z i := hz1 i hi2
      have hle : z i ≤ ∑ j ∈ tailIdx n, z j := Finset.single_le_sum hz1 hi2
      push_cast; constructor <;> nlinarith

lemma card_AW_eq {n p K : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    (((HfinSet hn p K).filter fun z => z ⟨1, by omega⟩ ≤ -(qOf p * K : ℤ)).card : ℚ) =
      (2 * (qOf p : ℚ) * (K : ℚ) + 1) * iterSum (n - 2) (fun m => (ehrEll p m : ℚ)) K := by
  set q := qOf p
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qOf]; zify [this]
  let AW := (HfinSet hn p K).filter fun z => z ⟨1, by omega⟩ ≤ -(q * K : ℤ)
  let SW : Finset (Σ t : Fin (n - 2) → ℕ, (Finset.Icc (-(q * K : ℤ)) (q * K : ℤ)) × ℕ) :=
    (tailTuples (n - 2) K).sigma fun t =>
      (Finset.Icc (-(q * K : ℤ)) (q * K : ℤ)).attach ×ˢ
        Finset.range (ehrEll p (K - ∑ j, t j))
  have hcard : AW.card = SW.card := by
    refine Finset.card_bij
      (fun z hz =>
        let hzk := (mem_HfinSet_iff hn hp z).mp (Finset.mem_filter.mp hz).1
        ⟨unpackT hn z, (⟨z ⟨0, by omega⟩, Finset.mem_Icc.mpr (abs_le.mp hzk.2.2.1)⟩,
          (-(z ⟨1, by omega⟩ + (q * K : ℤ))).toNat)⟩)
      ?_ ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hzk := (mem_HfinSet_iff hn hp z).mp hmem.1
      have hz1le := hmem.2
      rcases hzk with ⟨h1, h2, h3, h4, _, _⟩
      simp only [SW, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_product, Finset.mem_attach, true_and, ehrEll]
      have hts := unpackT_tailSum hn z h1
      refine ⟨⟨fun j => ?_, by omega⟩, ?_⟩
      · have hj : (⟨j.val + 2, by omega⟩ : Fin n) ∈ tailIdx n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        have hle : z ⟨j.val + 2, by omega⟩ ≤ ∑ i ∈ tailIdx n, z i := Finset.single_le_sum h1 hj
        have hnn := h1 _ hj
        simp only [unpackT]; omega
      · set u : ℕ := (-(z ⟨1, by omega⟩ + (q * K : ℤ))).toNat
        have huZ : (u : ℤ) = -(z ⟨1, by omega⟩ + (q * K : ℤ)) := Int.toNat_of_nonneg (by omega)
        have hpu : p * u ≤ K - ∑ j, unpackT hn z j := by
          have : (p : ℤ) * (u : ℤ) + ((∑ j, unpackT hn z j : ℕ) : ℤ) ≤ (K : ℤ) := by
            rw [huZ, hts]; linarith
          omega
        have hdiv : u ≤ (K - ∑ j, unpackT hn z j) / p :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hpu)
        omega
    · intro z1 hz1 z2 hz2 h
      have h1 := ((mem_HfinSet_iff hn hp z1).mp (Finset.mem_filter.mp hz1).1).1
      have h2 := ((mem_HfinSet_iff hn hp z2).mp (Finset.mem_filter.mp hz2).1).1
      have hz1le := (Finset.mem_filter.mp hz1).2
      have hz2le := (Finset.mem_filter.mp hz2).2
      have ht : unpackT hn z1 = unpackT hn z2 := congrArg Sigma.fst h
      have hp2 := eq_of_heq (Sigma.ext_iff.mp h).2
      have hx0 : z1 ⟨0, by omega⟩ = z2 ⟨0, by omega⟩ :=
        congrArg Subtype.val (congrArg Prod.fst hp2)
      have hu : (-(z1 ⟨1, by omega⟩ + (q * K : ℤ))).toNat =
          (-(z2 ⟨1, by omega⟩ + (q * K : ℤ))).toNat := congrArg Prod.snd hp2
      have hx1 : z1 ⟨1, by omega⟩ = z2 ⟨1, by omega⟩ := by omega
      rw [← packVec_unpackT hn z1 h1, ← packVec_unpackT hn z2 h2, hx0, hx1, ht]
    · intro w hw
      simp only [SW, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_product, Finset.mem_attach, true_and, ehrEll] at hw
      rcases hw with ⟨⟨_, hts⟩, hu⟩
      let z := packVec hn w.2.1.val (-(q * K : ℤ) - (w.2.2 : ℤ)) w.1
      have hz0 : z ⟨0, by omega⟩ = w.2.1.val := by simp [z, packVec]
      have hz1 : z ⟨1, by omega⟩ = -(q * K : ℤ) - (w.2.2 : ℤ) := by simp [z, packVec]
      have hzt := packVec_tailSum hn w.2.1.val (-(q * K : ℤ) - (w.2.2 : ℤ)) w.1
      have habs0 : |w.2.1.val| ≤ (q * K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp w.2.1.property)
      have hpu : p * w.2.2 ≤ K - ∑ j, w.1 j := by
        have : w.2.2 ≤ (K - ∑ j, w.1 j) / p := by omega
        have := (Nat.le_div_iff_mul_le (by omega)).mp this
        linarith
      have hpuZ : (p : ℤ) * (w.2.2 : ℤ) + ((∑ j, w.1 j : ℕ) : ℤ) ≤ (K : ℤ) := by omega
      have htsZ : ((∑ j, w.1 j : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hts
      have hz_in : inHk hn p K z := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have h2 := (Finset.mem_filter.mp hj).2
          simp [z, packVec, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
        · rw [hzt]; exact htsZ
        · rw [hz0]; exact habs0
        · rw [hz1, hzt]; linarith
        · rw [hz0, hz1, hzt]
          have h1 : (0 : ℤ) ≤ (q : ℤ) * ((K : ℤ) - ((∑ j, w.1 j : ℕ) : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          linarith
        · rw [hz0, hz1, hzt]
          have h1 : ((p : ℤ) - 1) * |w.2.1.val| ≤ ((p : ℤ) - 1) * ((q : ℤ) * (K : ℤ)) :=
            mul_le_mul_of_nonneg_left habs0 (by omega)
          have h2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 * (w.2.2 : ℤ) := by positivity
          have h3 : (0 : ℤ) ≤ (p : ℤ) * (q : ℤ) * ((K : ℤ) - ((∑ j, w.1 j : ℕ) : ℤ)) :=
            mul_nonneg (by positivity) (by omega)
          have h4 : (p : ℤ) ^ 2 * (-(q * K : ℤ)) + ((p : ℤ) - 1) * ((q : ℤ) * (K : ℤ)) =
              -(q : ℤ) * (q : ℤ) * (K : ℤ) := by rw [hqZ]; ring
          have h5 : (0 : ℤ) ≤ (q : ℤ) * (q : ℤ) * (K : ℤ) := by positivity
          linarith
      refine ⟨z, Finset.mem_filter.mpr ⟨(mem_HfinSet_iff hn hp z).mpr hz_in, by rw [hz1]; omega⟩, ?_⟩
      refine Sigma.ext (unpackT_packVec hn w.2.1.val (-(q * K : ℤ) - (w.2.2 : ℤ)) w.1) (heq_of_eq ?_)
      ext <;> simp [z, packVec]
  change (AW.card : ℚ) = _
  have hIcc : (Finset.Icc (-(q * K : ℤ)) (q * K : ℤ)).card = 2 * (q * K) + 1 := by
    rw [Int.card_Icc]; omega
  rw [hcard, Finset.card_sigma]
  simp only [Finset.card_product, Finset.card_attach, hIcc, Finset.card_range,
    Nat.cast_sum, Nat.cast_mul, ← Finset.mul_sum]
  rw [sum_tailTuples (n - 2) (fun m => (ehrEll p m : ℚ)) K]
  push_cast; ring

lemma card_AP_eq {n p K : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    (((HfinSet hn p K).filter fun z => 0 ≤ z ⟨1, by omega⟩).card : ℚ) =
      iterSum (n - 2) (fun m => (ehrP p m : ℚ)) K := by
  set q := qOf p
  have hq_eq : q + p = p ^ 2 + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qOf]; omega
  have hq_ge_p : p ≤ q := by nlinarith
  let AP := (HfinSet hn p K).filter fun z => 0 ≤ z ⟨1, by omega⟩
  let sliceP (m : ℕ) : Finset (ℕ × ℤ) :=
    ((Finset.range (q * m / p + 1)).sigma fun y =>
      Finset.Icc (-((min (q * m - y) ((p * q * m - p ^ 2 * y) / (p - 1)) : ℕ) : ℤ))
                 (((min (q * m - y) ((p * q * m - p ^ 2 * y) / (p - 1)) : ℕ) : ℤ)))
    |>.map ⟨fun a => (a.1, a.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩
  have hsliceP_card : ∀ m : ℕ, (sliceP m).card = ehrP p m := fun m => by
    simp only [sliceP, Finset.card_map, Finset.card_sigma, card_Icc_int_abs, ehrP, q]
  let SP : Finset (Σ t : Fin (n - 2) → ℕ, ℕ × ℤ) :=
    (tailTuples (n - 2) K).sigma fun t => sliceP (K - ∑ j, t j)
  have hcard : AP.card = SP.card := by
    refine Finset.card_bij
      (fun z _ => ⟨unpackT hn z, ((z ⟨1, by omega⟩).toNat, z ⟨0, by omega⟩)⟩)
      ?_ ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hzk := (mem_HfinSet_iff hn hp z).mp hmem.1
      have hz1nn := hmem.2
      rcases hzk with ⟨h1, h2, _, _, h5, h6⟩
      have hts := unpackT_tailSum hn z h1
      set m : ℕ := K - ∑ j, unpackT hn z j
      set y : ℕ := (z ⟨1, by omega⟩).toNat
      have hyZ : (y : ℤ) = z ⟨1, by omega⟩ := Int.toNat_of_nonneg hz1nn
      have hmZ : (m : ℤ) = (K : ℤ) - ∑ j ∈ tailIdx n, z j := by omega
      have hpy : p * y ≤ q * m := by
        have h0 : 0 ≤ ((p : ℤ) - 1) * |z ⟨0, by omega⟩| := mul_nonneg (by omega) (abs_nonneg _)
        have h1' : (p : ℤ) ^ 2 * (y : ℤ) ≤ (p : ℤ) * (q : ℤ) * (m : ℤ) := by
          rw [hyZ, hmZ]; linarith
        nlinarith
      have hy_lt : y < q * m / p + 1 := by
        have hmul : y * p ≤ q * m := by linarith
        have := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        omega
      have hb1 : |z ⟨0, by omega⟩| ≤ ((q * m - y : ℕ) : ℤ) := by
        have hyqm : y ≤ q * m := by nlinarith
        have : |z ⟨0, by omega⟩| ≤ (q : ℤ) * (m : ℤ) - (y : ℤ) := by rw [hyZ, hmZ]; exact h5
        omega
      have hb2 : |z ⟨0, by omega⟩| ≤ (((p * q * m - p ^ 2 * y) / (p - 1) : ℕ) : ℤ) := by
        have hnum : p ^ 2 * y ≤ p * q * m := by nlinarith
        have hle : ((p : ℤ) - 1) * |z ⟨0, by omega⟩| ≤ ((p * q * m - p ^ 2 * y : ℕ) : ℤ) := by
          zify [hnum]; rw [← hyZ, ← hmZ] at h6; linarith
        have hnat : (p - 1) * (z ⟨0, by omega⟩).natAbs ≤ p * q * m - p ^ 2 * y := by
          have : ((p - 1 : ℕ) : ℤ) * ((z ⟨0, by omega⟩).natAbs : ℤ) ≤
              ((p * q * m - p ^ 2 * y : ℕ) : ℤ) := by
            have hna : ((z ⟨0, by omega⟩).natAbs : ℤ) = |z ⟨0, by omega⟩| := Int.natCast_natAbs _
            rw [hna]; zify [show 1 ≤ p by omega]; exact hle
          exact_mod_cast this
        have hmul : (z ⟨0, by omega⟩).natAbs * (p - 1) ≤ p * q * m - p ^ 2 * y := by linarith
        have hdiv := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        have hna : ((z ⟨0, by omega⟩).natAbs : ℤ) = |z ⟨0, by omega⟩| := Int.natCast_natAbs _
        rw [← hna]; exact_mod_cast hdiv
      simp only [SP, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, sliceP, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_Icc]
      refine ⟨⟨fun j => ?_, by omega⟩, ⟨⟨y, z ⟨0, by omega⟩⟩, ⟨hy_lt, ?_⟩, rfl⟩⟩
      · have hj : (⟨j.val + 2, by omega⟩ : Fin n) ∈ tailIdx n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        have hle : z ⟨j.val + 2, by omega⟩ ≤ ∑ i ∈ tailIdx n, z i := Finset.single_le_sum h1 hj
        have hnn := h1 _ hj
        simp only [unpackT]; omega
      · have hI := abs_le.mp (le_min hb1 hb2)
        exact ⟨by exact_mod_cast hI.1, by exact_mod_cast hI.2⟩
    · intro z1 hz1 z2 hz2 h
      have h1 := ((mem_HfinSet_iff hn hp z1).mp (Finset.mem_filter.mp hz1).1).1
      have h2 := ((mem_HfinSet_iff hn hp z2).mp (Finset.mem_filter.mp hz2).1).1
      have hy1 := (Finset.mem_filter.mp hz1).2
      have hy2 := (Finset.mem_filter.mp hz2).2
      have ht : unpackT hn z1 = unpackT hn z2 := congrArg Sigma.fst h
      have hp2 := eq_of_heq (Sigma.ext_iff.mp h).2
      have hx1 : z1 ⟨1, by omega⟩ = z2 ⟨1, by omega⟩ := by
        have := congrArg Prod.fst hp2; dsimp at this; omega
      have hx0 : z1 ⟨0, by omega⟩ = z2 ⟨0, by omega⟩ := congrArg Prod.snd hp2
      rw [← packVec_unpackT hn z1 h1, ← packVec_unpackT hn z2 h2, hx0, hx1, ht]
    · intro w hw
      simp only [SP, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, sliceP, Finset.mem_map, Finset.mem_Icc] at hw
      rcases hw with ⟨⟨_, hts⟩, ⟨a, ⟨hy_lt, hx0_icc⟩, haw⟩⟩
      set m : ℕ := K - ∑ j, w.1 j
      let z := packVec hn a.2 (a.1 : ℤ) w.1
      have hz0 : z ⟨0, by omega⟩ = a.2 := by simp [z, packVec]
      have hz1 : z ⟨1, by omega⟩ = (a.1 : ℤ) := by simp [z, packVec]
      have hzt := packVec_tailSum hn a.2 (a.1 : ℤ) w.1
      have habs : |a.2| ≤ ((min (q * m - a.1) ((p * q * m - p ^ 2 * a.1) / (p - 1)) : ℕ) : ℤ) :=
        abs_le.mpr hx0_icc
      have habs1 : |a.2| ≤ ((q * m - a.1 : ℕ) : ℤ) := habs.trans (by exact_mod_cast min_le_left _ _)
      have habs2 : |a.2| ≤ (((p * q * m - p ^ 2 * a.1) / (p - 1) : ℕ) : ℤ) :=
        habs.trans (by exact_mod_cast min_le_right _ _)
      have hpy : p * a.1 ≤ q * m := by
        have : a.1 ≤ q * m / p := by omega
        have := (Nat.le_div_iff_mul_le (by omega)).mp this
        linarith
      have ha1_le : a.1 ≤ q * m := by nlinarith
      have hnum : p ^ 2 * a.1 ≤ p * q * m := by nlinarith
      have hmul2 : ((p : ℤ) - 1) * |a.2| ≤ (p : ℤ) * (q : ℤ) * (m : ℤ) - (p : ℤ) ^ 2 * (a.1 : ℤ) := by
        have hnat : a.2.natAbs ≤ (p * q * m - p ^ 2 * a.1) / (p - 1) := by
          have hna : (a.2.natAbs : ℤ) = |a.2| := Int.natCast_natAbs _
          rw [← hna] at habs2; exact_mod_cast habs2
        have h1 := (Nat.le_div_iff_mul_le (by omega)).mp hnat
        have h2 : ((p - 1 : ℕ) : ℤ) * (a.2.natAbs : ℤ) ≤ ((p * q * m - p ^ 2 * a.1 : ℕ) : ℤ) := by
          have : (p - 1) * a.2.natAbs ≤ p * q * m - p ^ 2 * a.1 := by linarith
          exact_mod_cast this
        have hna : (a.2.natAbs : ℤ) = |a.2| := Int.natCast_natAbs _
        rw [hna] at h2
        zify [show 1 ≤ p by omega, hnum] at h2
        exact h2
      have hz_in : inHk hn p K z := by
        have hmZ : (m : ℤ) = (K : ℤ) - ((∑ j, w.1 j : ℕ) : ℤ) := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have h2 := (Finset.mem_filter.mp hj).2
          simp [z, packVec, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
        · rw [hzt]; exact_mod_cast hts
        · rw [hz0]
          have : q * m - a.1 ≤ q * K := by
            have : q * m ≤ q * K := Nat.mul_le_mul_left q (Nat.sub_le _ _)
            omega
          have : ((q * m - a.1 : ℕ) : ℤ) ≤ (q * K : ℤ) := by exact_mod_cast this
          linarith
        · rw [hz1, hzt]
          have : (0 : ℤ) ≤ (p : ℤ) * ((a.1 : ℤ) + (q * K : ℤ)) := by positivity
          have : ((∑ j, w.1 j : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hts
          linarith
        · rw [hz0, hz1, hzt]
          have : ((q * m - a.1 : ℕ) : ℤ) = (q : ℤ) * (m : ℤ) - (a.1 : ℤ) := by
            zify [ha1_le]
          rw [← hmZ]; linarith
        · rw [hz0, hz1, hzt, ← hmZ]; linarith
      refine ⟨z, Finset.mem_filter.mpr ⟨(mem_HfinSet_iff hn hp z).mpr hz_in, by rw [hz1]; omega⟩, ?_⟩
      refine Sigma.ext (unpackT_packVec hn a.2 (a.1 : ℤ) w.1) (heq_of_eq ?_)
      have haw' : (a.1, a.2) = w.2 := haw
      rw [← haw']
      ext <;> simp [z, packVec]
  change (AP.card : ℚ) = _
  rw [hcard, Finset.card_sigma]
  simp only [hsliceP_card, Nat.cast_sum]
  exact sum_tailTuples (n - 2) (fun m => (ehrP p m : ℚ)) K

lemma card_AM_eq {n p K : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (hK1 : 1 ≤ K) :
    (((HfinSet hn p K).filter fun z =>
        -(qOf p * K : ℤ) < z ⟨1, by omega⟩ ∧ z ⟨1, by omega⟩ < 0).card : ℚ) =
      ((qOf p : ℚ) ^ 2 * (K : ℚ) ^ 2 - 1) * iterSum (n - 2) (fun _ => (1 : ℚ)) K +
      (2 * (qOf p : ℚ) ^ 2 * (K : ℚ) - (qOf p : ℚ)) * iterSum (n - 2) (fun m => (m : ℚ)) K -
      (qOf p : ℚ) ^ 2 * iterSum (n - 2) (fun m => (m : ℚ) ^ 2) K := by
  set q := qOf p
  have hq_eq : q + p = p ^ 2 + 1 := by
    have : p ≤ p ^ 2 := by nlinarith
    simp only [q, qOf]; omega
  have hq3 : 3 ≤ q := by nlinarith
  have hqZ : (q : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) + 1 := by zify at hq_eq; linarith
  let AM := (HfinSet hn p K).filter fun z => -(q * K : ℤ) < z ⟨1, by omega⟩ ∧ z ⟨1, by omega⟩ < 0
  let sliceM (m : ℕ) : Finset (ℕ × ℤ) :=
    ((Finset.Icc 1 (q * K - 1)).sigma fun y =>
      Finset.Icc (-((min (q * K) (q * m + y) : ℕ) : ℤ)) (((min (q * K) (q * m + y) : ℕ) : ℤ)))
    |>.map ⟨fun a => (a.1, a.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩
  have hsliceM_card : ∀ m : ℕ, (sliceM m).card =
      ∑ y ∈ Finset.Icc 1 (q * K - 1), (2 * min (q * K) (q * m + y) + 1) := fun m => by
    simp only [sliceM, Finset.card_map, Finset.card_sigma, card_Icc_int_abs]
  let SM : Finset (Σ t : Fin (n - 2) → ℕ, ℕ × ℤ) :=
    (tailTuples (n - 2) K).sigma fun t => sliceM (K - ∑ j, t j)
  have hcard : AM.card = SM.card := by
    refine Finset.card_bij
      (fun z _ => ⟨unpackT hn z, ((-z ⟨1, by omega⟩).toNat, z ⟨0, by omega⟩)⟩)
      ?_ ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hzk := (mem_HfinSet_iff hn hp z).mp hmem.1
      have hz1lo := hmem.2.1
      have hz1hi := hmem.2.2
      rcases hzk with ⟨h1, h2, h3, _, h5, _⟩
      have hts := unpackT_tailSum hn z h1
      set m : ℕ := K - ∑ j, unpackT hn z j
      set y : ℕ := (-z ⟨1, by omega⟩).toNat
      have hyZ : (y : ℤ) = -z ⟨1, by omega⟩ := Int.toNat_of_nonneg (by omega)
      have hy_icc : 1 ≤ y ∧ y ≤ q * K - 1 := by
        have : 1 ≤ q * K := by nlinarith
        omega
      have hb1 : |z ⟨0, by omega⟩| ≤ (q * K : ℤ) := h3
      have hb2 : |z ⟨0, by omega⟩| ≤ ((q * m + y : ℕ) : ℤ) := by
        have hmZ : (m : ℤ) = (K : ℤ) - ∑ j ∈ tailIdx n, z j := by omega
        have : |z ⟨0, by omega⟩| ≤ (q : ℤ) * (m : ℤ) + (y : ℤ) := by rw [hyZ, hmZ]; linarith
        exact_mod_cast this
      simp only [SM, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, sliceM, Finset.mem_map, Finset.mem_Icc]
      refine ⟨⟨fun j => ?_, by omega⟩, ⟨⟨y, z ⟨0, by omega⟩⟩, ⟨hy_icc, ?_⟩, rfl⟩⟩
      · have hj : (⟨j.val + 2, by omega⟩ : Fin n) ∈ tailIdx n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        have hle : z ⟨j.val + 2, by omega⟩ ≤ ∑ i ∈ tailIdx n, z i := Finset.single_le_sum h1 hj
        have hnn := h1 _ hj
        simp only [unpackT]; omega
      · have hI := abs_le.mp (le_min hb1 hb2)
        exact ⟨by exact_mod_cast hI.1, by exact_mod_cast hI.2⟩
    · intro z1 hz1 z2 hz2 h
      have h1 := ((mem_HfinSet_iff hn hp z1).mp (Finset.mem_filter.mp hz1).1).1
      have h2 := ((mem_HfinSet_iff hn hp z2).mp (Finset.mem_filter.mp hz2).1).1
      have hy1 := (Finset.mem_filter.mp hz1).2.2
      have hy2 := (Finset.mem_filter.mp hz2).2.2
      have ht : unpackT hn z1 = unpackT hn z2 := congrArg Sigma.fst h
      have hp2 := eq_of_heq (Sigma.ext_iff.mp h).2
      have hx1 : z1 ⟨1, by omega⟩ = z2 ⟨1, by omega⟩ := by
        have := congrArg Prod.fst hp2; dsimp at this; omega
      have hx0 : z1 ⟨0, by omega⟩ = z2 ⟨0, by omega⟩ := congrArg Prod.snd hp2
      rw [← packVec_unpackT hn z1 h1, ← packVec_unpackT hn z2 h2, hx0, hx1, ht]
    · intro w hw
      simp only [SM, Finset.mem_sigma, tailTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, sliceM, Finset.mem_map, Finset.mem_Icc] at hw
      rcases hw with ⟨⟨_, hts⟩, ⟨a, ⟨hy_icc, hx0_icc⟩, haw⟩⟩
      set m : ℕ := K - ∑ j, w.1 j
      let z := packVec hn a.2 (-(a.1 : ℤ)) w.1
      have hz0 : z ⟨0, by omega⟩ = a.2 := by simp [z, packVec]
      have hz1 : z ⟨1, by omega⟩ = -(a.1 : ℤ) := by simp [z, packVec]
      have hzt := packVec_tailSum hn a.2 (-(a.1 : ℤ)) w.1
      have habs : |a.2| ≤ ((min (q * K) (q * m + a.1) : ℕ) : ℤ) := abs_le.mpr hx0_icc
      have habs1 : |a.2| ≤ (q * K : ℤ) := habs.trans (by exact_mod_cast min_le_left _ _)
      have habs2 : |a.2| ≤ ((q * m + a.1 : ℕ) : ℤ) := habs.trans (by exact_mod_cast min_le_right _ _)
      have hmZ : (m : ℤ) = (K : ℤ) - ((∑ j, w.1 j : ℕ) : ℤ) := by omega
      have hqK1 : 1 ≤ q * K := by nlinarith
      have hz_in : inHk hn p K z := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have h2 := (Finset.mem_filter.mp hj).2
          simp [z, packVec, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
        · rw [hzt]; exact_mod_cast hts
        · rw [hz0]; exact habs1
        · rw [hz1, hzt]
          have ha1 : (a.1 : ℤ) ≤ (q * K : ℤ) := by omega
          have h1 : (0 : ℤ) ≤ (p : ℤ) * (-(a.1 : ℤ) + (q * K : ℤ)) :=
            mul_nonneg (by omega) (by linarith)
          have h2 : ((∑ j, w.1 j : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hts
          linarith
        · rw [hz0, hz1, hzt, ← hmZ]
          push_cast at habs2; linarith
        · rw [hz0, hz1, hzt, ← hmZ]
          push_cast at habs2
          have h1 : ((p : ℤ) - 1) * |a.2| ≤ ((p : ℤ) - 1) * ((q : ℤ) * (m : ℤ) + (a.1 : ℤ)) :=
            mul_le_mul_of_nonneg_left habs2 (by omega)
          have h2 : (p : ℤ) ^ 2 * (-(a.1 : ℤ)) + ((p : ℤ) - 1) * ((q : ℤ) * (m : ℤ) + (a.1 : ℤ)) =
              (p : ℤ) * (q : ℤ) * (m : ℤ) - (q : ℤ) * (m : ℤ) - (q : ℤ) * (a.1 : ℤ) := by
            rw [hqZ]; ring
          have h3 : (0 : ℤ) ≤ (q : ℤ) * (m : ℤ) := by positivity
          have h4 : (0 : ℤ) ≤ (q : ℤ) * (a.1 : ℤ) := by positivity
          linarith
      refine ⟨z, Finset.mem_filter.mpr ⟨(mem_HfinSet_iff hn hp z).mpr hz_in,
        by rw [hz1]; omega, by rw [hz1]; omega⟩, ?_⟩
      refine Sigma.ext (unpackT_packVec hn a.2 (-(a.1 : ℤ)) w.1) (heq_of_eq ?_)
      have haw' : (a.1, a.2) = w.2 := haw
      rw [← haw']
      ext <;> simp [z, packVec]
  change (AM.card : ℚ) = _
  rw [hcard, Finset.card_sigma, Nat.cast_sum]
  have hrew :
      ∑ t ∈ tailTuples (n - 2) K, ((sliceM (K - ∑ j, t j)).card : ℚ) =
        ∑ t ∈ tailTuples (n - 2) K,
          (((q : ℚ) ^ 2 * (K : ℚ) ^ 2 - 1) * (1 : ℚ) +
           (2 * (q : ℚ) ^ 2 * (K : ℚ) - (q : ℚ)) * ((K - ∑ j, t j : ℕ) : ℚ) -
           (q : ℚ) ^ 2 * ((K - ∑ j, t j : ℕ) : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hsliceM_card]
    have hms := sum_Icc_mid_slice q K (K - ∑ j, t j) hq3 hK1 (Nat.sub_le _ _)
    linarith
  rw [hrew]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_tailTuples (n - 2) (fun _ => (1 : ℚ)) K,
      sum_tailTuples (n - 2) (fun m => (m : ℚ)) K,
      sum_tailTuples (n - 2) (fun m => (m : ℚ) ^ 2) K]

lemma latticeCount_Hset (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) (k : ℤ) (hk : 1 ≤ k) :
    (latticeCount (Hset n p hn) k : ℚ) =
      (2 * (qOf p : ℚ) * (k : ℚ) + 1) * iterSum (n - 2) (fun m => (ehrEll p m : ℚ)) k.toNat +
      iterSum (n - 2) (fun m => (ehrP p m : ℚ)) k.toNat +
      ((qOf p : ℚ) ^ 2 * (k : ℚ) ^ 2 - 1) * iterSum (n - 2) (fun _ => (1 : ℚ)) k.toNat +
      (2 * (qOf p : ℚ) ^ 2 * (k : ℚ) - (qOf p : ℚ)) * iterSum (n - 2) (fun m => (m : ℚ)) k.toNat -
      (qOf p : ℚ) ^ 2 * iterSum (n - 2) (fun m => (m : ℚ) ^ 2) k.toNat := by
  set K : ℕ := k.toNat
  have hK_eq : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set q : ℕ := qOf p
  have hmem_iff : ∀ z : Fin n → ℤ,
      (∃ x ∈ Hset n p hn, (k : ℝ) • x = fun i => (z i : ℝ)) ↔ inHk hn p K z := by
    intro z
    have hkR : (k : ℝ) = (K : ℝ) := by exact_mod_cast hK_eq.symm
    constructor
    · rintro ⟨x, hx, hkx⟩
      rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
      have hxi : ∀ i, (K : ℝ) * x i = (z i : ℝ) := fun i => by
        have := congrFun hkx i; simpa [hkR] using this
      have hts : (K : ℝ) * tailSum x = ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) := by
        simp only [tailSum, Finset.mul_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => hxi j
      have habs0 : (K : ℝ) * |x ⟨0, by omega⟩| = |(z ⟨0, by omega⟩ : ℝ)| := by
        rw [← abs_of_pos hKR, ← abs_mul, hxi]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have : (0 : ℝ) ≤ (z j : ℝ) := by rw [← hxi j]; exact mul_nonneg hKR.le (hx1 j hj)
        exact_mod_cast this
      · have : ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) ≤ (K : ℝ) := by rw [← hts]; nlinarith
        exact_mod_cast this
      · have : |(z ⟨0, by omega⟩ : ℝ)| ≤ (q : ℝ) * (K : ℝ) := by rw [← habs0]; nlinarith
        have h1 : ((|z ⟨0, by omega⟩| : ℤ) : ℝ) ≤ (((q * K : ℕ) : ℤ) : ℝ) := by
          simpa [Int.cast_abs, mul_comm] using this
        exact_mod_cast h1
      · have h4 : -(p : ℝ) * ((z ⟨1, by omega⟩ : ℝ) + (q : ℝ) * (K : ℝ)) +
            ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) ≤ (K : ℝ) := by
          rw [← hxi, ← hts]
          have := mul_le_mul_of_nonneg_left hx4 hKR.le
          linarith
        have h1 : ((-(p : ℤ) * (z ⟨1, by omega⟩ + (q * K : ℤ)) + ∑ j ∈ tailIdx n, z j : ℤ) : ℝ) ≤
            ((K : ℤ) : ℝ) := by
          push_cast at h4 ⊢; linarith
        exact_mod_cast h1
      · have h5 : |(z ⟨0, by omega⟩ : ℝ)| ≤
            (q : ℝ) * ((K : ℝ) - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ)) - (z ⟨1, by omega⟩ : ℝ) := by
          rw [← habs0, ← hts, ← hxi]
          have := mul_le_mul_of_nonneg_left hx5 hKR.le
          linarith
        have h1 : ((|z ⟨0, by omega⟩| : ℤ) : ℝ) ≤
            (((q : ℤ) * ((K : ℤ) - ∑ j ∈ tailIdx n, z j) - z ⟨1, by omega⟩ : ℤ) : ℝ) := by
          push_cast [Int.cast_abs] at h5 ⊢; linarith
        exact_mod_cast h1
      · have h6 : (p : ℝ) ^ 2 * (z ⟨1, by omega⟩ : ℝ) + ((p : ℝ) - 1) * |(z ⟨0, by omega⟩ : ℝ)| ≤
            (p : ℝ) * (q : ℝ) * ((K : ℝ) - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ)) := by
          rw [← habs0, ← hts, ← hxi]
          have := mul_le_mul_of_nonneg_left hx6 hKR.le
          linarith
        have h1 : (((p : ℤ) ^ 2 * z ⟨1, by omega⟩ + ((p : ℤ) - 1) * |z ⟨0, by omega⟩| : ℤ) : ℝ) ≤
            (((p : ℤ) * (q : ℤ) * ((K : ℤ) - ∑ j ∈ tailIdx n, z j) : ℤ) : ℝ) := by
          push_cast [Int.cast_abs] at h6 ⊢; linarith
        exact_mod_cast h1
    · intro hz
      rcases hz with ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩
      let x : Fin n → ℝ := fun i => (z i : ℝ) / (K : ℝ)
      refine ⟨x, ?_, ?_⟩
      · have hts : tailSum x = ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) / (K : ℝ) := by
          simp only [tailSum, x, ← Finset.sum_div, Int.cast_sum]
        have habs0 : |x ⟨0, by omega⟩| = |(z ⟨0, by omega⟩ : ℝ)| / (K : ℝ) := by
          simp only [x, abs_div, abs_of_pos hKR]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          exact div_nonneg (by exact_mod_cast hz1 j hj) hKR.le
        · rw [hts, div_le_one hKR]; exact_mod_cast hz2
        · rw [habs0, div_le_iff₀ hKR]
          have h3R : ((|z ⟨0, by omega⟩| : ℤ) : ℝ) ≤ (((q * K : ℕ) : ℤ) : ℝ) := by exact_mod_cast hz3
          simpa [Int.cast_abs] using h3R
        · rw [hts]; simp only [x]
          have h4R : ((-(p : ℤ) * (z ⟨1, by omega⟩ + (q * K : ℤ)) + ∑ j ∈ tailIdx n, z j : ℤ) : ℝ) ≤
              ((K : ℤ) : ℝ) := by exact_mod_cast hz4
          push_cast at h4R
          rw [show -(p : ℝ) * ((z ⟨1, by omega⟩ : ℝ) / (K : ℝ) + (q : ℝ)) +
              ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) / (K : ℝ) =
              (-(p : ℝ) * ((z ⟨1, by omega⟩ : ℝ) + (q : ℝ) * (K : ℝ)) +
                ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ)) / (K : ℝ) by field_simp [hKR.ne']]
          rw [div_le_one hKR]
          push_cast; linarith
        · rw [habs0, hts]; simp only [x]
          have h5R : ((|z ⟨0, by omega⟩| : ℤ) : ℝ) ≤
              (((q : ℤ) * ((K : ℤ) - ∑ j ∈ tailIdx n, z j) - z ⟨1, by omega⟩ : ℤ) : ℝ) := by
            exact_mod_cast hz5
          push_cast [Int.cast_abs] at h5R
          rw [show (q : ℝ) * (1 - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) / (K : ℝ)) -
              (z ⟨1, by omega⟩ : ℝ) / (K : ℝ) =
              ((q : ℝ) * ((K : ℝ) - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ)) -
                (z ⟨1, by omega⟩ : ℝ)) / (K : ℝ) by field_simp [hKR.ne']]
          refine div_le_div_of_nonneg_right ?_ hKR.le
          push_cast; linarith
        · rw [habs0, hts]; simp only [x]
          have h6R : (((p : ℤ) ^ 2 * z ⟨1, by omega⟩ + ((p : ℤ) - 1) * |z ⟨0, by omega⟩| : ℤ) : ℝ) ≤
              (((p : ℤ) * (q : ℤ) * ((K : ℤ) - ∑ j ∈ tailIdx n, z j) : ℤ) : ℝ) := by
            exact_mod_cast hz6
          push_cast [Int.cast_abs] at h6R
          have hl : (p : ℝ) ^ 2 * ((z ⟨1, by omega⟩ : ℝ) / (K : ℝ)) +
              ((p : ℝ) - 1) * (|(z ⟨0, by omega⟩ : ℝ)| / (K : ℝ)) =
              ((p : ℝ) ^ 2 * (z ⟨1, by omega⟩ : ℝ) + ((p : ℝ) - 1) * |(z ⟨0, by omega⟩ : ℝ)|) /
                (K : ℝ) := by ring
          have hr : (p : ℝ) * (q : ℝ) * (1 - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ) / (K : ℝ)) =
              ((p : ℝ) * (q : ℝ) * ((K : ℝ) - ((∑ j ∈ tailIdx n, z j : ℤ) : ℝ))) / (K : ℝ) := by
            field_simp [hKR.ne']
          rw [hl, hr]
          refine div_le_div_of_nonneg_right ?_ hKR.le
          push_cast; linarith
      · ext i
        simp only [Pi.smul_apply, smul_eq_mul, hkR, x]
        exact mul_div_cancel₀ _ hKR.ne'
  have hHfin_eq : {z : Fin n → ℤ | ∃ x ∈ Hset n p hn, (k : ℝ) • x = fun i => (z i : ℝ)} =
      (HfinSet hn p K : Set (Fin n → ℤ)) := by
    ext z
    rw [Set.mem_setOf, hmem_iff, Finset.mem_coe, mem_HfinSet_iff hn hp]
  simp only [latticeCount, hHfin_eq, Set.ncard_coe_finset]
  let AW := (HfinSet hn p K).filter fun z => z ⟨1, by omega⟩ ≤ -(q * K : ℤ)
  let AM := (HfinSet hn p K).filter fun z => -(q * K : ℤ) < z ⟨1, by omega⟩ ∧ z ⟨1, by omega⟩ < 0
  let AP := (HfinSet hn p K).filter fun z => 0 ≤ z ⟨1, by omega⟩
  have hpart : HfinSet hn p K = AW ∪ (AM ∪ AP) := by
    ext z
    simp only [AW, AM, AP, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      by_cases h1 : z ⟨1, by omega⟩ ≤ -(q * K : ℤ)
      · exact Or.inl ⟨hz, h1⟩
      · by_cases h2 : z ⟨1, by omega⟩ < 0
        · exact Or.inr (Or.inl ⟨hz, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hz, by omega⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hd1 : Disjoint AW (AM ∪ AP) := by
    have hq_pos : 0 < q := by
      have : p ≤ p ^ 2 := by nlinarith
      simp only [q, qOf]; omega
    have hqKpos : (0 : ℤ) < (q * K : ℤ) := by
      have : 0 < q * K := Nat.mul_pos hq_pos (by omega)
      exact_mod_cast this
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [AW, AM, AP, Finset.mem_union, Finset.mem_filter] at hz1 hz2
    rcases hz2 with ⟨_, h, _⟩ | ⟨_, h⟩ <;> linarith
  have hd2 : Disjoint AM AP := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [AM, AP, Finset.mem_filter] at hz1 hz2; linarith
  have hcard_split : (HfinSet hn p K).card = AW.card + AM.card + AP.card := by
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
  have hAW_card : (AW.card : ℚ) =
      (2 * (q : ℚ) * (K : ℚ) + 1) * iterSum (n - 2) (fun m => (ehrEll p m : ℚ)) K :=
    card_AW_eq hn hp
  have hAP_card : (AP.card : ℚ) =
      iterSum (n - 2) (fun m => (ehrP p m : ℚ)) K :=
    card_AP_eq hn hp
  have hAM_card : (AM.card : ℚ) =
      ((q : ℚ) ^ 2 * (K : ℚ) ^ 2 - 1) * iterSum (n - 2) (fun _ => (1 : ℚ)) K +
      (2 * (q : ℚ) ^ 2 * (K : ℚ) - (q : ℚ)) * iterSum (n - 2) (fun m => (m : ℚ)) K -
      (q : ℚ) ^ 2 * iterSum (n - 2) (fun m => (m : ℚ) ^ 2) K :=
    card_AM_eq hn hp hK1
  have hKQ : (K : ℚ) = (k : ℚ) := by exact_mod_cast hK_eq
  rw [hcard_split, Nat.cast_add, Nat.cast_add, hAW_card, hAM_card, hAP_card, hKQ]
  ring

lemma solve_p_ge_two (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
      affineSpan ℝ (rationalHull v) = ⊤ ∧
      (∀ k : ℤ, 1 ≤ k →
        (latticeCount (rationalHull v) k : ℚ) = ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
      (∀ i : Fin (n + 1), HasLeastPeriod (c i) (if i.val = 1 then p else 1)) := by
  set d := n - 2
  set q := qOf p
  have hqpos : (q : ℚ) ≠ 0 := by
    have : p ≤ p ^ 2 := by nlinarith
    have hq_eq : q + p = p ^ 2 + 1 := by simp only [q, qOf]; omega
    have hq3 : 3 ≤ q := by nlinarith
    exact Nat.cast_ne_zero.mpr (by omega)
  -- Polynomial + periodic decomposition of iterSum d (ehrEll p)
  rcases iterSum_ehrEll p (by omega) d with ⟨Pell, g, hPell_deg, hg_per, hPell_val⟩
  -- Polynomial for iterSum d (ehrP p + ehrEll p)
  let polyPE : Polynomial ℚ :=
    Polynomial.C ((p : ℚ) * (q : ℚ)) * Polynomial.X ^ 2 +
    Polynomial.C ((q : ℚ) + 2) * Polynomial.X +
    Polynomial.C 2
  have hpolyPE_deg : polyPE.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  rcases iterSum_poly d polyPE with ⟨QPE, hQPE_deg, hQPE_val⟩
  -- Polynomials for iterSum d of 1, X, X^2
  rcases iterSum_poly d (1 : Polynomial ℚ) with ⟨Q0, hQ0_deg, hQ0_val⟩
  rcases iterSum_poly d (Polynomial.X : Polynomial ℚ) with ⟨Q1, hQ1_deg, hQ1_val⟩
  rcases iterSum_poly d (Polynomial.X ^ 2 : Polynomial ℚ) with ⟨Q2, hQ2_deg, hQ2_val⟩
  let Ptot : Polynomial ℚ :=
    Polynomial.C (2 * (q : ℚ)) * Polynomial.X * Pell +
    QPE +
    (Polynomial.C ((q : ℚ) ^ 2) * Polynomial.X ^ 2 - 1) * Q0 +
    (Polynomial.C (2 * (q : ℚ) ^ 2) * Polynomial.X - Polynomial.C (q : ℚ)) * Q1 -
    Polynomial.C ((q : ℚ) ^ 2) * Q2
  have hPtot_deg : Ptot.natDegree ≤ n := by
    have hd1 : (Polynomial.C (2 * (q : ℚ)) * Polynomial.X * Pell).natDegree ≤ n := by
      have h1 : (Polynomial.C (2 * (q : ℚ)) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hd2 : QPE.natDegree ≤ n := by omega
    have hd3 : ((Polynomial.C ((q : ℚ) ^ 2) * Polynomial.X ^ 2 - 1) * Q0).natDegree ≤ n := by
      have h1 : (Polynomial.C ((q : ℚ) ^ 2) * Polynomial.X ^ 2 - 1).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have h2 : Q0.natDegree ≤ d := by simpa using hQ0_deg
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hd4 : ((Polynomial.C (2 * (q : ℚ) ^ 2) * Polynomial.X - Polynomial.C (q : ℚ)) * Q1).natDegree ≤ n := by
      have h1 : (Polynomial.C (2 * (q : ℚ) ^ 2) * Polynomial.X - Polynomial.C (q : ℚ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have h2 : Q1.natDegree ≤ 1 + d := by simpa using hQ1_deg
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hd5 : (Polynomial.C ((q : ℚ) ^ 2) * Q2).natDegree ≤ n := by
      have h2 : Q2.natDegree ≤ 2 + d := by simpa using hQ2_deg
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hd5)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hd4)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hd3)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hd1 hd2)
  let c : Fin (n + 1) → ℤ → ℚ := fun i k =>
    if i.val = 1 then Ptot.coeff 1 + (2 * (q : ℚ)) * g k else Ptot.coeff i.val
  refine ⟨Hverts n p hn, c, ?_, ?_, ?_⟩
  · rw [rationalHull_Hverts n p hn hp]
    exact affineSpan_Hset n p hn hp
  · intro k hk
    rw [rationalHull_Hverts n p hn hp, latticeCount_Hset n p hn hp k hk]
    set K := k.toNat
    have hK_eq : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hKQ : (K : ℚ) = (k : ℚ) := by exact_mod_cast hK_eq
    have hsumPE :
        iterSum d (fun m => (ehrP p m : ℚ)) K + iterSum d (fun m => (ehrEll p m : ℚ)) K =
          QPE.eval (K : ℚ) := by
      rw [← iterSum_add]
      have hcongr : ∀ m : ℕ, (ehrP p m : ℚ) + (ehrEll p m : ℚ) = polyPE.eval (m : ℚ) := by
        intro m
        have := ehrP_add_ehrEll p hp m
        simp only [polyPE, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, q]
        push_cast at this
        linarith
      rw [iterSum_congr hcongr, hQPE_val]
    have hEllK : iterSum d (fun m => (ehrEll p m : ℚ)) K = Pell.eval (K : ℚ) + g k := by
      rw [← hK_eq]
      exact hPell_val K
    have hQ0K : iterSum d (fun _ => (1 : ℚ)) K = Q0.eval (K : ℚ) := by
      simpa using hQ0_val K
    have hQ1K : iterSum d (fun m => (m : ℚ)) K = Q1.eval (K : ℚ) := by
      simpa using hQ1_val K
    have hQ2K : iterSum d (fun m => (m : ℚ) ^ 2) K = Q2.eval (K : ℚ) := by
      simpa using hQ2_val K
    have htot_eval :
        (2 * (q : ℚ) * (k : ℚ) + 1) * iterSum d (fun m => (ehrEll p m : ℚ)) K +
          iterSum d (fun m => (ehrP p m : ℚ)) K +
          ((q : ℚ) ^ 2 * (k : ℚ) ^ 2 - 1) * iterSum d (fun _ => (1 : ℚ)) K +
          (2 * (q : ℚ) ^ 2 * (k : ℚ) - (q : ℚ)) * iterSum d (fun m => (m : ℚ)) K -
          (q : ℚ) ^ 2 * iterSum d (fun m => (m : ℚ) ^ 2) K =
        Ptot.eval (k : ℚ) + (2 * (q : ℚ)) * g k * (k : ℚ) := by
      have hPtot_ev :
          Ptot.eval (k : ℚ) =
            2 * (q : ℚ) * (k : ℚ) * Pell.eval (k : ℚ) + QPE.eval (k : ℚ) +
              ((q : ℚ) ^ 2 * (k : ℚ) ^ 2 - 1) * Q0.eval (k : ℚ) +
              (2 * (q : ℚ) ^ 2 * (k : ℚ) - (q : ℚ)) * Q1.eval (k : ℚ) -
              (q : ℚ) ^ 2 * Q2.eval (k : ℚ) := by
        simp [Ptot]
      rw [hPtot_ev, hQ0K, hQ1K, hQ2K, hKQ]
      have hP : iterSum d (fun m => (ehrP p m : ℚ)) K =
          QPE.eval (k : ℚ) - (Pell.eval (k : ℚ) + g k) := by
        rw [← hKQ]; linarith
      rw [hP, hEllK, hKQ]
      ring
    rw [htot_eval]
    have hPeval_sum : Ptot.eval (k : ℚ) =
        ∑ i : Fin (n + 1), Ptot.coeff i.val * (k : ℚ) ^ i.val := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPtot_deg), ← Fin.sum_univ_eq_sum_range]
    rw [hPeval_sum]
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    have hsplit_c :
        ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val =
          ∑ i : Fin (n + 1), Ptot.coeff i.val * (k : ℚ) ^ i.val +
            ∑ i : Fin (n + 1), (if i.val = 1 then (2 * (q : ℚ)) * g k * (k : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val = 1
      · simp [c, hi]; ring
      · simp [c, hi]
    rw [hsplit_c]
    congr 1
    rw [Finset.sum_eq_single i1]
    · simp [i1]
    · intro i _ hne
      have : i.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i1) h
  · intro i
    by_cases hi : i.val = 1
    · simp only [c, hi, ↓reduceIte]
      exact hasLeastPeriod_add_const_mul (Ptot.coeff 1) (2 * (q : ℚ)) (by positivity) hg_per
    · simp only [c, hi, ↓reduceIte]
      exact hasLeastPeriod_const _

end CasePGe2

end Arxiv260122992Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_22992.main := by
  intro n p hn hp
  by_cases hp1 : p = 1
  · subst hp1
    exact Arxiv260122992Proof.solve_p_eq_one n
  · exact Arxiv260122992Proof.solve_p_ge_two n p hn (by omega)
