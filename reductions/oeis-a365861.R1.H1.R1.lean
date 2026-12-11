import OMAReductions.R_oeis_a365861_R1

/-!
# A prime-triple criterion for the semiprime walk

For each positive step `s`, choose a different fixed prime factor for each
of `b`, `b + s`, and `b + 2*s`. If `s` is odd, assign 2 to the middle term.
If `3 ∤ s`, assign 3 to the first term. All other assigned primes exceed
`s + 3`. The Chinese remainder theorem can then prescribe valuation exactly
one at each assigned position and zero at the other positions. The resulting
three primitive linear forms are covered by the stated case of Dickson's
conjecture, yielding arbitrarily large neighbors of every positive vertex.
-/

namespace OMA.R_oeis_a365861_R1_H1_R1

open OMA.S_oeis_a365861

/-- Arbitrarily large all-odd semiprime triples at every even semiprime step. -/
def H1 : Prop :=
  ∀ s : ℕ, IsSemi s → 2 ∣ s → ∀ bound : ℕ,
    ∃ x > bound, ¬2 ∣ x + s ∧ IsSemi x ∧ IsSemi (x + s) ∧ IsSemi (x + 2 * s)

/-- Arbitrarily large semiprime triples with an even center at every odd
semiprime step. -/
def H2 : Prop :=
  ∀ s : ℕ, IsSemi s → ¬2 ∣ s → ∀ bound : ℕ,
    ∃ x > bound, 2 ∣ x + s ∧ IsSemi x ∧ IsSemi (x + s) ∧ IsSemi (x + 2 * s)

section

private lemma assigned_primes (s : ℕ) (hs : 0 < s) :
    ∃ q : Fin 3 → ℕ, (∀ i, (q i).Prime) ∧ Function.Injective q ∧
      (∀ i, ¬q i ∣ s) ∧ (∀ i, q i = 2 → i = 1) ∧
      (¬2 ∣ s → q 1 = 2) ∧ (¬3 ∣ s → q 0 = 3) := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (s + 4)
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨r, hr, pr⟩ := Nat.exists_infinite_primes (q + 1)
  by_cases h2 : 2 ∣ s <;> by_cases h3 : 3 ∣ s
  · refine ⟨![p, q, r], ?_, ?_, ?_, ?_, by tauto, by tauto⟩
    · intro i; fin_cases i <;> simp_all
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i hi; fin_cases i
      · change p ∣ s at hi
        have := Nat.le_of_dvd hs hi; omega
      · change q ∣ s at hi
        have := Nat.le_of_dvd hs hi; omega
      · change r ∣ s at hi
        have := Nat.le_of_dvd hs hi; omega
    · intro i hi
      fin_cases i <;> simp_all
      omega
  · refine ⟨![3, q, r], ?_, ?_, ?_, ?_, by tauto, by simp⟩
    · intro i; fin_cases i <;> norm_num <;> assumption
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i hi; fin_cases i
      · exact h3 hi
      · have := Nat.le_of_dvd (by omega : 0 < s) hi; simp_all; omega
      · have := Nat.le_of_dvd (by omega : 0 < s) hi; simp_all; omega
    · intro i hi
      fin_cases i <;> simp_all
      omega
  · refine ⟨![p, 2, r], ?_, ?_, ?_, ?_, by simp, by tauto⟩
    · intro i; fin_cases i <;> norm_num <;> assumption
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i hi; fin_cases i
      · have := Nat.le_of_dvd (by omega : 0 < s) hi; simp_all; omega
      · exact h2 hi
      · have := Nat.le_of_dvd (by omega : 0 < s) hi; simp_all; omega
    · intro i hi
      fin_cases i <;> simp_all
      omega
  · refine ⟨![3, 2, r], ?_, ?_, ?_, ?_, by simp, by simp⟩
    · intro i
      fin_cases i <;> norm_num
      exact pr
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i hi; fin_cases i
      · exact h3 hi
      · exact h2 hi
      · have := Nat.le_of_dvd (by omega : 0 < s) hi; simp_all; omega
    · intro i hi
      fin_cases i <;> simp_all
      omega

private lemma offsets_distinct {p s : ℕ} (hp : p.Prime) (hs : ¬p ∣ s)
    {i j : Fin 3} (hij : i ≠ j) (h2 : p = 2 → i = 1) :
    ¬ (i.val * s ≡ j.val * s [MOD p]) := by
  intro h
  have hdist : p ∣ (max i.val j.val - min i.val j.val) * s := by
    rcases le_total i.val j.val with hle | hle
    · simpa [max_eq_right hle, min_eq_left hle, Nat.sub_mul] using h.dvd'
    · simpa [max_eq_left hle, min_eq_right hle, Nat.sub_mul] using h.symm.dvd'
  have hd := (hp.dvd_mul.mp hdist).resolve_right hs
  have hpos : 0 < max i.val j.val - min i.val j.val := by
    have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
    omega
  have hp_le := Nat.le_of_dvd hpos hd
  have hpt := hp.two_le
  have he : p = 2 := by omega
  have hi : i.val = 1 := congrArg Fin.val (h2 he)
  omega

private lemma local_residue {s : ℕ} {q : Fin 3 → ℕ}
    (hq : Function.Injective q) (hs : ∀ i, ¬q i ∣ s) (ht : ∀ i, q i = 2 → i = 1)
    {p : ℕ} (hp : p.Prime) (hcover : ∃ i, q i = p ∨ p ∣ s) :
    ∃ b : ℕ, ∀ i : Fin 3,
      (q i = p → b + i.val * s ≡ p [MOD p ^ 2]) ∧
      (q i ≠ p → ¬p ∣ b + i.val * s) := by
  by_cases ha : ∃ i, q i = p
  · obtain ⟨j, hj⟩ := ha
    let d := (j.val * s) % (p ^ 2)
    let b := p + (p ^ 2 - d)
    have hd : d ≤ p ^ 2 := (Nat.mod_lt _ (pow_pos hp.pos _)).le
    have hb : b + j.val * s ≡ p [MOD p ^ 2] := by
      have hmod : j.val * s ≡ d [MOD p ^ 2] := (Nat.mod_modEq _ _).symm
      have heq : b + d = p + p ^ 2 := by dsimp [b]; omega
      have hzero : p ^ 2 ≡ 0 [MOD p ^ 2] := (dvd_refl _).modEq_zero_nat
      calc
        b + j.val * s ≡ b + d [MOD p ^ 2] := (Nat.ModEq.refl b).add hmod
        _ = p + p ^ 2 := heq
        _ ≡ p [MOD p ^ 2] := by simpa using (Nat.ModEq.refl p).add hzero
    refine ⟨b, fun i => ⟨?_, ?_⟩⟩
    · intro hi; rw [hq (hi.trans hj.symm)]; exact hb
    · intro hi hdvd
      have hdvp : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
      have hjdvd : p ∣ b + j.val * s := (hb.dvd_iff hdvp).mpr (dvd_refl _)
      have hmod := Nat.ModEq.add_left_cancel' b (hjdvd.modEq_zero_nat.trans hdvd.zero_modEq_nat)
      exact offsets_distinct hp (hj ▸ hs j) (show j ≠ i from fun he => hi (he ▸ hj))
        (fun he => ht j (hj.trans he)) hmod
  · have hd : p ∣ s := by
      obtain ⟨i, hi⟩ := hcover
      exact hi.resolve_left (fun he => ha ⟨i, he⟩)
    refine ⟨1, fun i => ⟨fun hi => (ha ⟨i, hi⟩).elim, fun _ hv => ?_⟩⟩
    have hmod := (hd.mul_left i.val).modEq_zero_nat
    have h1 : 1 + i.val * s ≡ 1 [MOD p] := by simpa using (Nat.ModEq.refl 1).add hmod
    exact hp.not_dvd_one ((h1.dvd_iff (dvd_refl p)).mp hv)

private lemma prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : IsSemi (p * q) := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
  simpa [IsSemi, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using h

private lemma progressions
    (h : ∀ (u v : Fin 3 → ℕ), (∀ i, 0 < u i ∧ 6 ∣ u i ∧ (u i).Coprime (v i)) →
      ∀ bound : ℕ, ∃ n > bound, ∀ i, (u i * n + v i).Prime)
    {s : ℕ} (hs : 0 < s) (bound : ℕ) :
    ∃ x > bound, (2 ∣ x + s ↔ ¬2 ∣ s) ∧ IsSemi x ∧ IsSemi (x + s) ∧ IsSemi (x + 2 * s) := by
  classical
  obtain ⟨q, hq, hinj, hqs, htwo, hq2, hq3⟩ := assigned_primes s hs
  let ps : Finset ℕ := insert 2 (insert 3 (Finset.univ.image q))
  have hpq (i : Fin 3) : q i ∈ ps := by simp [ps]
  have hprime (p : ℕ) (hp : p ∈ ps) : p.Prime := by
    simp only [ps, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | rfl | ⟨i, rfl⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hq i
  have hex (p : ℕ) (hp : p ∈ ps) : ∃ i, q i = p ∨ p ∣ s := by
    simp only [ps, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | rfl | ⟨i, rfl⟩
    · by_cases hd : 2 ∣ s
      · exact ⟨1, Or.inr hd⟩
      · exact ⟨1, Or.inl (hq2 hd)⟩
    · by_cases hd : 3 ∣ s
      · exact ⟨0, Or.inr hd⟩
      · exact ⟨0, Or.inl (hq3 hd)⟩
    · exact ⟨i, Or.inl rfl⟩
  let R (p : ℕ) : ℕ := if hp : p ∈ ps then
    (local_residue hinj hqs htwo (hprime p hp) (hex p hp)).choose else 0
  have hR (p : ℕ) (hp : p ∈ ps) (i : Fin 3) :
      (q i = p → R p + i.val * s ≡ p [MOD p ^ 2]) ∧
      (q i ≠ p → ¬p ∣ R p + i.val * s) := by
    simpa [R, hp] using (local_residue hinj hqs htwo (hprime p hp) (hex p hp)).choose_spec i
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset R (fun p => p ^ 2) ps
    (fun p hp => pow_ne_zero _ (hprime p hp).ne_zero)
    (by
      intro p hp r hr hpr
      exact ((hprime p hp).coprime_iff_not_dvd.mpr (fun hd =>
        hpr ((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime r hr)).mp hd))).pow 2 2)
  let M : ℕ := ∏ p ∈ ps, p ^ 2
  have hm : 0 < M := Finset.prod_pos fun p hp => pow_pos (hprime p hp).pos _
  have hpdvd (p : ℕ) (hp : p ∈ ps) : p ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hp
  have hqm (i : Fin 3) : q i ∣ M := (dvd_pow_self _ (by decide)).trans (hpdvd _ (hpq i))
  let u (i : Fin 3) := M / q i
  let v (i : Fin 3) := (b + i.val * s) / q i
  have hu (i : Fin 3) : q i * u i = M := Nat.mul_div_cancel' (hqm i)
  have hbi (i : Fin 3) : b + i.val * s ≡ q i [MOD (q i)^2] :=
    (((hb (q i) (hpq i)).add (Nat.ModEq.refl _))).trans ((hR _ (hpq i) i).1 rfl)
  have hv (i : Fin 3) : q i * v i = b + i.val * s := by
    exact Nat.mul_div_cancel' (((hbi i).dvd_iff (dvd_pow_self _ (by decide))).mpr (dvd_refl _))
  have hprim (i : Fin 3) : 0 < u i ∧ 6 ∣ u i ∧ (u i).Coprime (v i) := by
    refine ⟨by by_contra! hz; have he := hu i; simp [show u i = 0 by omega] at he; omega, ?_, ?_⟩
    · have hprimeSq (p : ℕ) (hp : p.Prime) (hpMem : p ∈ ps) : p ∣ u i := by
        by_cases he : q i = p
        · have hsquare := hpdvd p hpMem
          rw [← hu i, he, pow_two] at hsquare
          exact Nat.dvd_of_mul_dvd_mul_left hp.pos hsquare
        · have hpM : p ∣ M := (dvd_pow_self _ (by decide)).trans (hpdvd p hpMem)
          rw [← hu i] at hpM
          exact (hp.dvd_mul.mp hpM).resolve_left (fun hd => he
            ((Nat.prime_dvd_prime_iff_eq hp (hq i)).mp hd).symm)
      exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
        (hprimeSq 2 Nat.prime_two (by simp [ps])) (hprimeSq 3 Nat.prime_three (by simp [ps]))
    · by_contra hh
      obtain ⟨p, pp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have hpM : p ∣ M := (hu i) ▸ hpu.mul_left (q i)
      obtain ⟨r, hr, hrpow⟩ := (Nat.prime_iff.mp pp).exists_mem_finset_dvd hpM
      have hpr : p = r := (Nat.prime_dvd_prime_iff_eq pp (hprime r hr)).mp (pp.dvd_of_dvd_pow hrpow)
      subst r
      by_cases hei : q i = p
      · have hp2 : p ^ 2 ∣ b + i.val * s := by
          rw [← hv i, hei, pow_two]
          exact Nat.mul_dvd_mul_left _ hpv
        have hmod := hbi i
        rw [hei] at hmod
        have hh := (hmod.dvd_iff (dvd_refl _)).mp hp2
        exact (not_lt_of_ge (Nat.le_of_dvd pp.pos hh)) (by nlinarith [pp.two_le])
      · have hmod := (hb p hr).add (Nat.ModEq.refl (i.val * s))
        have hd : p ∣ b + i.val * s := (hv i) ▸ hpv.mul_left (q i)
        exact (hR p hr i).2 hei ((hmod.dvd_iff (dvd_pow_self _ (by decide))).mp hd)
  obtain ⟨t, ht, hpt⟩ := h u v hprim bound
  have hsval (i : Fin 3) : IsSemi (M * t + b + i.val * s) := by
    have he : q i * (u i * t + v i) = M * t + b + i.val * s := by
      rw [Nat.mul_add, ← Nat.mul_assoc, hu, hv]; omega
    exact he ▸ prime_product (hq i) (hpt i)
  have htM : t ≤ M * t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ M by omega)
  refine ⟨M * t + b, by omega, ?_, ?_, ?_, ?_⟩
  · have hdiv : 2 ∣ M * t :=
      ((dvd_pow_self 2 (by decide)).trans (hpdvd 2 (by simp [ps]))).mul_right t
    have hmod : M * t + b + s ≡ b + s [MOD 2] := by
      simpa [add_assoc] using hdiv.modEq_zero_nat.add (Nat.ModEq.refl (b + s))
    rw [hmod.dvd_iff (dvd_refl _)]
    constructor
    · intro hd hs2
      have hneq : q 1 ≠ 2 := by
        intro he
        exact hqs 1 (by rwa [he])
      have hh := (hR 2 (by simp [ps]) 1).2 hneq
      have hb2 := (hb 2 (by simp [ps])).add (Nat.ModEq.refl s)
      apply hh
      simpa using (hb2.dvd_iff (by decide : 2 ∣ 2 ^ 2)).mp hd
    · intro hs2
      have hcon := hbi 1
      rw [hq2 hs2] at hcon
      simpa using (hcon.dvd_iff (by decide : 2 ∣ 2 ^ 2)).mpr (dvd_refl _)
  · simpa using hsval 0
  · simpa using hsval 1
  · simpa using hsval 2

private lemma semiprime_pos {s : ℕ} (hs : IsSemi s) : 0 < s := by
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz] at hs
  simp [IsSemi] at hs

/-- Dickson's conjecture on primitive triple forms with all slopes divisible
by six implies both progression hypotheses. -/
theorem progressions_of_dickson
    (h : ∀ (u v : Fin 3 → ℕ), (∀ i, 0 < u i ∧ 6 ∣ u i ∧ (u i).Coprime (v i)) →
      ∀ bound : ℕ, ∃ n > bound, ∀ i, (u i * n + v i).Prime) : H1 ∧ H2 := by
  constructor
  · intro s hs h2 b
    obtain ⟨x, hx, hpar, ht⟩ := progressions h (semiprime_pos hs) b
    exact ⟨x, hx, fun hd => hpar.mp hd h2, ht⟩
  · intro s hs h2 b
    obtain ⟨x, hx, hpar, ht⟩ := progressions h (semiprime_pos hs) b
    exact ⟨x, hx, hpar.mpr h2, ht⟩

private lemma neighbors (h1 : H1) (h2 : H2) {s : ℕ} (hs : IsSemi s) (b : ℕ) :
    ∃ k > b, IsSemi k ∧ IsSemi (Nat.dist k s) ∧ IsSemi (k + s) := by
  have ht : ∃ x > b, IsSemi x ∧ IsSemi (x + s) ∧ IsSemi (x + 2 * s) := by
    by_cases he : 2 ∣ s
    · obtain ⟨x, hx, _, ht⟩ := h1 s hs he b
      exact ⟨x, hx, ht⟩
    · obtain ⟨x, hx, _, ht⟩ := h2 s hs he b
      exact ⟨x, hx, ht⟩
  obtain ⟨x, hx, hlow, hmid, hhigh⟩ := ht
  refine ⟨x + s, by omega, hmid, ?_, ?_⟩
  · rwa [Nat.dist_eq_sub_of_le_right (by omega), Nat.add_sub_cancel]
  · rwa [show x + s + s = x + 2 * s by omega]

private lemma list_bound (l : List ℕ) : ∃ b, ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max y b, ?_⟩
    simp only [List.mem_cons]
    rintro x (rfl | hx)
    · exact le_max_left _ _
    · exact (hb x hx).trans (le_max_right _ _)

private lemma recurrence (h1 : H1) (h2 : H2) : ∀ n,
    IsSemi ((terms n).getLastD 0) ∧ (terms n).Nodup := by
  intro n
  induction n with
  | zero => exact ⟨prime_product Nat.prime_two Nat.prime_two, by simp [terms]⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := list_bound (terms n)
    obtain ⟨k, hk, hsemi, hminus, hplus⟩ := neighbors h1 h2 ih.1 b
    let S := {k | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)}
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨k, hsemi, fun hprev => (not_le_of_gt hk) (hb k hprev),
      hminus, hplus⟩
    change IsSemi ((terms n ++ [sInf S]).getLastD 0) ∧ (terms n ++ [sInf S]).Nodup
    constructor
    · rw [List.getLastD_concat]; exact hmem.1
    · rw [List.nodup_append]
      refine ⟨ih.2, by simp, ?_⟩
      intro x hx y hy he
      simp only [List.mem_singleton] at hy
      exact hmem.2.1 ((he.trans hy) ▸ hx)

private lemma earlier {n j : ℕ} (hj : j < n) : (terms j).getLastD 0 ∈ terms (n - 1) := by
  have hm (j : ℕ) : (terms j).getLastD 0 ∈ terms j := by
    cases j with
    | zero => simp [terms]
    | succ j => simp only [terms, List.getLastD_concat, List.mem_append, List.mem_singleton,
        or_true]
  obtain ⟨d, hd⟩ : ∃ d, n - 1 = j + d := ⟨n - 1 - j, by omega⟩
  rw [hd]
  clear hd hj
  induction d with
  | zero => simpa using hm j
  | succ d ih => exact List.mem_append_left _ ih

/-- A greedy step that has an admissible successor selects a new vertex. -/
theorem main : H1 → H2 → OMA.R_oeis_a365861_R1.H1 := by
  intro h1 h2 i hi j hj heq
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  have step (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) (he : a m = a n) : False := by
    have hnodup := (recurrence h1 h2 (n - 1)).2
    have hn : n - 1 = (n - 2) + 1 := by omega
    have hprev := earlier (j := m - 1) (n := n - 1) (by omega)
    change a m ∈ terms (n - 1 - 1) at hprev
    rw [he] at hprev
    unfold a at hprev
    rw [hn] at hnodup hprev
    simp only [terms, List.nodup_append, List.mem_singleton, List.nodup_singleton, true_and] at hnodup
    rw [terms, List.getLastD_concat, Nat.add_sub_cancel] at hprev
    exact hnodup.2 _ hprev _ rfl rfl
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (step i j hi' hij heq).elim
  · exact hij
  · exact (step j i hj' hij heq.symm).elim

end

end OMA.R_oeis_a365861_R1_H1_R1
