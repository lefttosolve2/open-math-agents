import OMAReductions.R_oeis_a059958_R1

open OMA.S_oeis_a059958

private def stripPow (d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k % d == 0 then stripPow d fuel (k / d) else k

private def stripList : List ℕ → ℕ → ℕ × ℕ
  | [], k => (0, k)
  | d :: ds, k =>
    let (c, r) := stripList ds (stripPow d 10 k)
    (if k % d == 0 then c + 1 else c, r)

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def omega9 (k : ℕ) : ℕ :=
  let (c, r) := stripList smallPrimes k
  if r == 1 then c else c + 1

private def checkPow2 (n m lo : ℕ) : ℕ → Bool
  | 0 => lo == 0 || m ≤ lo || omega9 lo + omega9 (lo + 1) < n
  | d + 1 => checkPow2 n m lo d && checkPow2 n m (lo + 2 ^ d) d

private lemma stripPow_props {d : ℕ} (hd : d.Prime) :
    ∀ fuel k, 0 < k → k < 2 ^ fuel →
      0 < stripPow d fuel k ∧ stripPow d fuel k ≤ k ∧
      (stripPow d fuel k).primeFactors = k.primeFactors.erase d := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hlt
    simp at hlt
    omega
  | succ fuel ih =>
    intro k hk hlt
    simp only [stripPow]
    by_cases hmod : k % d = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := hd.two_le
      have hdiv_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdvd) hd.pos
      have hdiv_lt : k / d < 2 ^ fuel := by
        have h1 : d * (k / d) = k := Nat.mul_div_cancel' hdvd
        have h2 : 2 * (k / d) ≤ d * (k / d) := Nat.mul_le_mul_right _ hd2
        rw [pow_succ'] at hlt
        omega
      obtain ⟨hpos, hle, hpf⟩ := ih (k / d) hdiv_pos hdiv_lt
      refine ⟨hpos, le_trans hle (Nat.div_le_self k d), ?_⟩
      rw [hpf]
      ext q
      simp only [Finset.mem_erase, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqd, hq, hqdiv, _⟩
        exact ⟨hqd, hq, dvd_trans hqdiv (Nat.div_dvd_of_dvd hdvd), hk.ne'⟩
      · rintro ⟨hqd, hq, hqk, _⟩
        have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
        rw [← hmul] at hqk
        rcases hq.dvd_mul.mp hqk with h1 | h2
        · exfalso
          exact hqd ((hd.eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one)
        · exact ⟨hqd, hq, h2, hdiv_pos.ne'⟩
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      refine ⟨hk, le_rfl, ?_⟩
      symm
      apply Finset.erase_eq_of_notMem
      intro hmem
      exact hmod (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hmem))

private lemma stripList_props :
    ∀ ds k, (∀ d ∈ ds, d.Prime) → 0 < k → k < 1024 →
      let res := stripList ds k
      0 < res.2 ∧ res.2 ≤ k ∧
      k.primeFactors.card = res.1 + res.2.primeFactors.card ∧
      ∀ d ∈ ds, d ∉ res.2.primeFactors := by
  intro ds
  induction ds with
  | nil =>
    intro k _ hk _
    simp [stripList, hk]
  | cons d ds ih =>
    intro k hds hk hlt
    have hd : d.Prime := hds d (by simp)
    have hds' : ∀ p ∈ ds, p.Prime := fun p hp => hds p (by simp [hp])
    obtain ⟨hpos1, hle1, hpf1⟩ := stripPow_props hd 10 k hk (by omega)
    obtain ⟨hpos2, hle2, hcard2, hnot2⟩ := ih (stripPow d 10 k) hds' hpos1 (by omega)
    have hsub : (stripList ds (stripPow d 10 k)).2.primeFactors ⊆ (stripPow d 10 k).primeFactors := by
      have hstep : ∀ (l : List ℕ) (m : ℕ), (∀ p ∈ l, p.Prime) → 0 < m → m < 1024 →
          (stripList l m).2.primeFactors ⊆ m.primeFactors := by
        intro l
        induction l with
        | nil => intro m _ _ _; simp [stripList]
        | cons a as iha =>
          intro m hlm hm hmlt
          have ha := hlm a (by simp)
          obtain ⟨hp', hl', hpf'⟩ := stripPow_props ha 10 m hm (by omega)
          have h1 := iha (stripPow a 10 m) (fun p hp => hlm p (by simp [hp])) hp' (by omega)
          simp only [stripList]
          rw [hpf'] at h1
          exact h1.trans (Finset.erase_subset a m.primeFactors)
      exact hstep ds (stripPow d 10 k) hds' hpos1 (by omega)
    refine ⟨hpos2, le_trans hle2 hle1, ?_, ?_⟩
    · simp only [stripList]
      by_cases hmod : k % d = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        have hmem : d ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hd, Nat.dvd_of_mod_eq_zero hmod, hk.ne'⟩
        have hcard1 : (stripPow d 10 k).primeFactors.card + 1 = k.primeFactors.card := by
          rw [hpf1]
          exact Finset.card_erase_add_one hmem
        omega
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hnotmem : d ∉ k.primeFactors := fun hm =>
          hmod (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hm))
        have hcard1 : (stripPow d 10 k).primeFactors.card = k.primeFactors.card := by
          rw [hpf1, Finset.erase_eq_of_notMem hnotmem]
        omega
    · intro p hp
      simp only [stripList, List.mem_cons] at hp ⊢
      rcases hp with rfl | hp
      · intro hmem
        have := hsub hmem
        rw [hpf1] at this
        exact (Finset.mem_erase.mp this).1 rfl
      · exact hnot2 p hp

private lemma prime_ge_29_of_not_small {p : ℕ} (hp : p.Prime) (hnot : p ∉ smallPrimes) :
    29 ≤ p := by
  by_contra! hlt
  have hcheck : ∀ q : Fin 29, Nat.Prime (q : ℕ) → (q : ℕ) ∈ smallPrimes := by decide
  exact hnot (hcheck ⟨p, hlt⟩ hp)

private lemma omega9_eq {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ 715) :
    k.primeFactors.card = omega9 k := by
  have hsp : ∀ d ∈ smallPrimes, d.Prime := by
    intro d hd
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨hpos, hrle, hcard, hnot⟩ := stripList_props smallPrimes k hsp (by omega) (by omega)
  simp only [omega9]
  set res := stripList smallPrimes k with hres
  by_cases hr1 : res.2 = 1
  · simp only [hr1, beq_self_eq_true, ↓reduceIte]
    rw [hcard, hr1]
    simp
  · simp only [beq_iff_eq, hr1, ↓reduceIte]
    have hrp : res.2.Prime := by
      by_contra hcomp
      have hmf_p : res.2.minFac.Prime := Nat.minFac_prime hr1
      have hmf_mem : res.2.minFac ∈ res.2.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmf_p, Nat.minFac_dvd res.2, hpos.ne'⟩
      have hmf_not : res.2.minFac ∉ smallPrimes := fun hm => hnot _ hm hmf_mem
      have hge29 : 29 ≤ res.2.minFac := prime_ge_29_of_not_small hmf_p hmf_not
      have hsq : res.2.minFac ^ 2 ≤ res.2 := Nat.minFac_sq_le_self hpos hcomp
      nlinarith
    rw [hcard, hrp.primeFactors, Finset.card_singleton]

private lemma checkPow2_sound (n m : ℕ) :
    ∀ d lo, checkPow2 n m lo d = true →
      ∀ k, lo ≤ k → k < lo + 2 ^ d → 1 ≤ k → k < m → omega9 k + omega9 (k + 1) < n := by
  intro d
  induction d with
  | zero =>
    intro lo h k hlo hhi hk1 hkm
    have hk : k = lo := by omega
    subst hk
    simp only [checkPow2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega
  | succ d ih =>
    intro lo h k hlo hhi hk1 hkm
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hmid : k < lo + 2 ^ d
    · exact ih lo h.1 k hlo hmid hk1 hkm
    · exact ih (lo + 2 ^ d) h.2 k (by omega) (by rw [pow_succ] at hhi; omega) hk1 hkm

private lemma card_mul_succ (k : ℕ) :
    (k * (k + 1)).primeFactors.card = k.primeFactors.card + (k + 1).primeFactors.card := by
  have hcop : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]

private lemma eq_of_first {n m : ℕ} (hm1 : 1 ≤ m) (hm714 : m ≤ 714)
    (heq : omega9 m + omega9 (m + 1) = n)
    (hbelow : checkPow2 n m 0 10 = true) :
    a n = base n - 1 := by
  have hlt_all : ∀ k, 1 ≤ k → k < m → omega9 k + omega9 (k + 1) < n := fun k hk1 hkm =>
    checkPow2_sound n m 10 0 hbelow k (by omega) (by omega) hk1 hkm
  have hwm : (m * (m + 1)).primeFactors.card = n := by
    rw [card_mul_succ m, omega9_eq hm1 (by omega), omega9_eq (by omega) (by omega), heq]
  have ha : a n = m := by
    apply le_antisymm
    · exact Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ n ≤ (k * (k + 1)).primeFactors.card}) ⟨hm1, hwm.ge⟩
    · apply le_csInf (⟨m, hm1, hwm.ge⟩ : {k : ℕ | 1 ≤ k ∧ n ≤ (k * (k + 1)).primeFactors.card}.Nonempty)
      rintro k ⟨hk1, hkn⟩
      by_contra! hkm
      have hwk : (k * (k + 1)).primeFactors.card < n := by
        rw [card_mul_succ k, omega9_eq hk1 (by omega), omega9_eq (by omega) (by omega)]
        exact hlt_all k hk1 hkm
      omega
  have hbm : (m + 1).primeFactors.card + (m + 1 - 1).primeFactors.card = n := by
    simp only [Nat.add_sub_cancel]
    rw [omega9_eq (by omega) (by omega), omega9_eq hm1 (by omega)]
    omega
  have hbase : base n = m + 1 := by
    apply le_antisymm
    · exact Nat.sInf_le (s := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n})
        ⟨by omega, hbm⟩
    · apply le_csInf
        (⟨m + 1, by omega, hbm⟩ : {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n}.Nonempty)
      rintro b ⟨hb2, hbn⟩
      by_contra! hbm'
      have hkm : b - 1 < m := by omega
      have hwb : b.primeFactors.card + (b - 1).primeFactors.card < n := by
        have hb1 : b = (b - 1) + 1 := by omega
        rw [hb1, Nat.add_sub_cancel, omega9_eq (by omega) (by omega), omega9_eq (by omega) (by omega)]
        have := hlt_all (b - 1) (by omega) hkm
        omega
      omega
  rw [ha, hbase, Nat.add_sub_cancel]

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n h1 h7
  interval_cases n
  · exact eq_of_first (m := 1) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 2) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 5) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 14) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 65) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 209) (by omega) (by omega) rfl rfl
  · exact eq_of_first (m := 714) (by omega) (by omega) rfl rfl
