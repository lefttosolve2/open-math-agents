import OMAReductions.R_oeis_a373323_R1

-- Step oeis-a373323.R1.H2: every new term is positive and has not occurred before.
-- Credit: @sdphadke
-- H2 := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k
--
-- PLAN (proved here): exhibit an admissible candidate for the sInf set, following the
-- reduction comment's construction. For i = (terms k).getD 1 0, j = (terms k).getD 0 0
-- (both positive by induction) and M = (terms k).sum, pick a prime q > max(2, i*j) and
-- e = M+1; the candidates c₁ = 2^e * primorial (q-1) and c₂ = c₁ * q both exceed M (hence
-- are novel and positive), both give PrimorialKernel (i*j*c) (every prime factor of i*j
-- is < q, every prime < q divides primorial (q-1)), and omega c₂ = omega c₁ + 1, so one
-- of them has omega ≠ omega j. Then Nat.sInf_mem gives next (terms k) in the set.

open OMA.S_oeis_a373323

lemma getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

lemma exists_admissible {i j M : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ∃ c : ℕ, 0 < c ∧ M < c ∧ (omega i = omega j → omega c ≠ omega j) ∧
      PrimorialKernel (i * j * c) := by
  obtain ⟨q, hq, hqprime⟩ := Nat.exists_infinite_primes (max 2 (i * j) + 1)
  have hq2 : 2 < q := by omega
  have hqij : i * j < q := by omega
  have hq1 : 2 ≤ q - 1 := by omega
  have hRpos : 0 < primorial (q - 1) := primorial_pos _
  have hRne : primorial (q - 1) ≠ 0 := hRpos.ne'
  set R := primorial (q - 1) with hR
  set e := M + 1 with he
  have he0 : e ≠ 0 := by omega
  set c₁ := 2 ^ e * R with hc₁
  set c₂ := c₁ * q with hc₂
  have hc₁pos : 0 < c₁ := Nat.mul_pos (pow_pos (by norm_num) e) hRpos
  have hc₂pos : 0 < c₂ := Nat.mul_pos hc₁pos hqprime.pos
  have hc₁gt : M < c₁ := by
    have h1 : M < 2 ^ e := by
      have h2 : M < 2 ^ M := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega : M ≤ e))
    calc M < 2 ^ e := h1
      _ = 2 ^ e * 1 := (mul_one _).symm
      _ ≤ 2 ^ e * R := Nat.mul_le_mul_left _ hRpos
  have hc₂gt : M < c₂ := by
    calc M < c₁ := hc₁gt
      _ = c₁ * 1 := (mul_one _).symm
      _ ≤ c₁ * q := Nat.mul_le_mul_left _ hqprime.one_le
  -- prime-factor computations
  have hpfR : R.primeFactors = Nat.primesLE (q - 1) := primeFactors_primorial _
  have hpf2 : (2 ^ e).primeFactors = {2} := Nat.primeFactors_prime_pow he0 (by norm_num)
  have h2mem : (2 : ℕ) ∈ Nat.primesLE (q - 1) := Nat.mem_primesLE.mpr ⟨hq1, by norm_num⟩
  have hpfc₁ : c₁.primeFactors = Nat.primesLE (q - 1) := by
    rw [hc₁, Nat.primeFactors_mul (pow_ne_zero _ (by norm_num)) hRne, hpf2, hpfR,
      Finset.singleton_union, Finset.insert_eq_of_mem h2mem]
  have hpfq : q.primeFactors = {q} := hqprime.primeFactors
  have hqnot : q ∉ Nat.primesLE (q - 1) := by
    intro h
    rw [Nat.mem_primesLE] at h
    omega
  have hprimesLE : Nat.primesLE q = insert q (Nat.primesLE (q - 1)) := by
    ext p
    simp only [Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge p q with h | h
      · exact Or.inr ⟨by omega, h2⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hqprime⟩
      · exact ⟨by omega, h2⟩
  have hpfc₂ : c₂.primeFactors = Nat.primesLE q := by
    rw [hc₂, Nat.primeFactors_mul hc₁pos.ne' hqprime.pos.ne', hpfc₁, hpfq,
      Finset.union_singleton, ← hprimesLE]
  have homega : omega c₂ = omega c₁ + 1 := by
    unfold omega
    rw [hpfc₂, hpfc₁, hprimesLE, Finset.card_insert_of_notMem hqnot]
  -- primorial-kernel facts
  have hkern₁ : PrimorialKernel (i * j * c₁) := by
    intro p r hp hr hpr hrdvd
    have hrc : r ∣ i * j ∨ r ∣ c₁ := hr.dvd_mul.mp hrdvd
    have hpR : p ∣ R := by
      apply (Nat.Prime.dvd_primorial_iff hp).mpr
      rcases hrc with h | h
      · have hrle : r ≤ i * j := Nat.le_of_dvd (Nat.mul_pos hi hj) h
        omega
      · have hrmem : r ∈ c₁.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, h, hc₁pos.ne'⟩
        rw [hpfc₁, Nat.mem_primesLE] at hrmem
        omega
    exact dvd_trans (dvd_trans hpR (dvd_mul_left R (2 ^ e))) (dvd_mul_left c₁ (i * j))
  have hkern₂ : PrimorialKernel (i * j * c₂) := by
    intro p r hp hr hpr hrdvd
    have hrc : r ∣ i * j ∨ r ∣ c₂ := hr.dvd_mul.mp hrdvd
    have hpc₂ : p ∣ c₂ := by
      rcases hrc with h | h
      · have hrle : r ≤ i * j := Nat.le_of_dvd (Nat.mul_pos hi hj) h
        have hpR : p ∣ R := (Nat.Prime.dvd_primorial_iff hp).mpr (by omega)
        exact dvd_trans hpR (dvd_trans (dvd_mul_left R (2 ^ e)) (dvd_mul_right c₁ q))
      · have hrmem : r ∈ c₂.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, h, hc₂pos.ne'⟩
        rw [hpfc₂, Nat.mem_primesLE] at hrmem
        rcases Nat.lt_or_ge p q with hpq | hpq
        · have hpR : p ∣ R := (Nat.Prime.dvd_primorial_iff hp).mpr (by omega)
          exact dvd_trans hpR (dvd_trans (dvd_mul_left R (2 ^ e)) (dvd_mul_right c₁ q))
        · have hpq' : p = q := by omega
          rw [hpq']
          exact dvd_mul_left q c₁
    exact dvd_trans hpc₂ (dvd_mul_left c₂ (i * j))
  -- choose the candidate whose omega differs
  by_cases hω : omega c₁ = omega j
  · refine ⟨c₂, hc₂pos, hc₂gt, ?_, hkern₂⟩
    intro _
    rw [homega, hω]
    omega
  · exact ⟨c₁, hc₁pos, hc₁gt, fun _ => hω, hkern₁⟩

lemma H2_of (k : ℕ) (hpos : ∀ x ∈ terms k, 0 < x) (hlen : (terms k).length = k + 2) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  have hi : 0 < (terms k).getD 1 0 := hpos _ (getD_mem_of_lt (by rw [hlen]; omega))
  have hj : 0 < (terms k).getD 0 0 := hpos _ (getD_mem_of_lt (by rw [hlen]; omega))
  obtain ⟨c, hcpos, hcgt, hcω, hckern⟩ :=
    exists_admissible hi hj (M := (terms k).sum)
  have hcnotin : c ∉ terms k := by
    intro hmem
    have hle := List.single_le_sum (fun x _ => Nat.zero_le x) c hmem
    omega
  have hne : {y : ℕ | 0 < y ∧ y ∉ terms k ∧
      (omega ((terms k).getD 1 0) = omega ((terms k).getD 0 0) →
        omega y ≠ omega ((terms k).getD 0 0)) ∧
      PrimorialKernel ((terms k).getD 1 0 * (terms k).getD 0 0 * y)}.Nonempty :=
    ⟨c, hcpos, hcnotin, hcω, hckern⟩
  have hmem := Nat.sInf_mem hne
  unfold next
  simp only [Set.mem_ofPred_eq] at hmem
  exact ⟨hmem.1, hmem.2.1⟩

lemma Q : ∀ k : ℕ, (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup ∧ (terms k).length = k + 2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, rfl⟩
    · intro x hx
      have hx2 : x = 2 ∨ x = 1 := by simpa [terms] using hx
      rcases hx2 with rfl | rfl <;> norm_num
    · decide
  | succ k ih =>
    obtain ⟨hpos, hnodup, hlen⟩ := ih
    have h2 := H2_of k hpos hlen
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h2.1
      · exact hpos x hx
    · simp only [terms]
      exact List.nodup_cons.mpr ⟨h2.2, hnodup⟩
    · have hlen' : (terms (k + 1)).length = (terms k).length + 1 := by simp [terms]
      omega

theorem OMA.solution : OMA.R_oeis_a373323_R1.H2 := by
  intro k
  have hQ := Q k
  exact H2_of k hQ.1 hQ.2.2
