import OMAStatements.S_mo_351457

open OMA.S_mo_351457

private def hasDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
      if p.blt (d * d) then false
      else if Nat.beq (p % d) 0 then true
      else hasDivFrom p (d + 1) fuel

private def isPrimeFast (p : ℕ) : Bool :=
  if Nat.ble 2 p then !(hasDivFrom p 2 47) else false

private def SmodAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => SmodAux p k ((acc + p % (k + 1)) % p)

private def Smod (p : ℕ) : ℕ := SmodAux p p 0

private def checkBad (p : ℕ) : Bool :=
  Nat.beq p 2 || Nat.beq p 11 || Nat.beq p 17 || Nat.beq p 2161 ||
    !(isPrimeFast p) || !(Nat.beq (Smod p) 0)

private def checkTree (lo : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => checkBad lo
  | n + 2 =>
      let m := (n + 2) / 2
      checkTree lo m && checkTree (lo + m) (n + 2 - m)

private lemma hasDivFrom_sound (p d fuel : ℕ) (hd : 2 ≤ d) (h : hasDivFrom p d fuel = true) :
    ¬ p.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel ih =>
      unfold hasDivFrom at h
      by_cases hlt : p.blt (d * d) = true
      · simp [hlt] at h
      · have hle : d * d ≤ p := by
          have : ¬ p < d * d := by simpa [Nat.blt_eq] using hlt
          omega
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hdvd : Nat.beq (p % d) 0 = true
        · have hmod : p % d = 0 := by simpa using hdvd
          have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
          intro hp
          rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl
          · omega
          · nlinarith
        · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (d + 1) (by omega) h

private lemma isPrimeFast_false_not_prime (p : ℕ) (h : isPrimeFast p = false) : ¬ p.Prime := by
  unfold isPrimeFast at h
  by_cases h2 : Nat.ble 2 p = true
  · simp only [h2, ↓reduceIte, Bool.not_eq_false'] at h
    exact hasDivFrom_sound p 2 47 (by omega) h
  · have hlt : p < 2 := by
      have : ¬ 2 ≤ p := by simpa [Nat.ble_eq] using h2
      omega
    intro hp
    have := hp.two_le
    omega

private lemma SmodAux_eq (p n acc : ℕ) :
    SmodAux p n (acc % p) = (acc + ∑ k ∈ Finset.Icc 1 n, p % k) % p := by
  induction n generalizing acc with
  | zero =>
      simp [SmodAux]
  | succ n ih =>
      simp only [SmodAux]
      have hacc : (acc % p + p % (n + 1)) % p = (acc + p % (n + 1)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hacc, ih (acc + p % (n + 1))]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      congr 1
      omega

private lemma Smod_eq (p : ℕ) : Smod p = S p % p := by
  unfold Smod S
  have h := SmodAux_eq p p 0
  simpa using h

private lemma checkTree_sound (lo n : ℕ) (h : checkTree lo n = true) :
    ∀ p, lo ≤ p → p < lo + n → checkBad p = true := by
  induction n using Nat.strong_induction_on generalizing lo with
  | _ n ih =>
      match n with
      | 0 => intro p h1 h2; omega
      | 1 =>
          intro p h1 h2
          have hp : p = lo := by omega
          subst hp
          simpa [checkTree] using h
      | m + 2 =>
          simp only [checkTree, Bool.and_eq_true] at h
          intro p h1 h2
          let half := (m + 2) / 2
          by_cases hlt : p < lo + half
          · exact ih half (by omega) lo h.1 p h1 hlt
          · exact ih (m + 2 - half) (by omega) (lo + half) h.2 p (by omega) (by omega)

private lemma checkTree_2162 : checkTree 0 2162 = true := by decide +kernel

private lemma Smod_2 : Smod 2 = 0 := by decide +kernel
private lemma Smod_11 : Smod 11 = 0 := by decide +kernel
private lemma Smod_17 : Smod 17 = 0 := by decide +kernel
private lemma Smod_2161 : Smod 2161 = 0 := by decide +kernel

private lemma gcd_gt_one_of_prime_smod {p : ℕ} (hp : p.Prime) (hs : Smod p = 0) :
    1 < Nat.gcd p (S p) := by
  rw [Smod_eq] at hs
  have hdvd : p ∣ S p := Nat.dvd_of_mod_eq_zero hs
  rw [Nat.gcd_eq_left hdvd]
  exact hp.one_lt

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp_le
  constructor
  · rintro ⟨hp, hgcd⟩
    by_contra hnot
    have hbad := checkTree_sound 0 2162 checkTree_2162 p (Nat.zero_le p) (by omega)
    have h2 : p ≠ 2 := fun h => hnot (by simp [h])
    have h11 : p ≠ 11 := fun h => hnot (by simp [h])
    have h17 : p ≠ 17 := fun h => hnot (by simp [h])
    have h2161 : p ≠ 2161 := fun h => hnot (by simp [h])
    have hpf : isPrimeFast p = true := by
      cases hf : isPrimeFast p
      · exact absurd hp (isPrimeFast_false_not_prime p hf)
      · rfl
    unfold checkBad at hbad
    have hnsmod : Smod p ≠ 0 := by
      intro hs0
      have hb2 : p.beq 2 = false := Bool.eq_false_iff.mpr fun h => h2 (Nat.eq_of_beq_eq_true h)
      have hb11 : p.beq 11 = false := Bool.eq_false_iff.mpr fun h => h11 (Nat.eq_of_beq_eq_true h)
      have hb17 : p.beq 17 = false := Bool.eq_false_iff.mpr fun h => h17 (Nat.eq_of_beq_eq_true h)
      have hb2161 : p.beq 2161 = false := Bool.eq_false_iff.mpr fun h => h2161 (Nat.eq_of_beq_eq_true h)
      have hbs : (Smod p).beq 0 = true := by simp [hs0]
      simp [hb2, hb11, hb17, hb2161, hpf, hbs] at hbad
    have hndvd : ¬ p ∣ S p := by
      intro hdvd
      have h0 : S p % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [← Smod_eq] at h0
      exact hnsmod h0
    have hdvd_p : Nat.gcd p (S p) ∣ p := Nat.gcd_dvd_left p (S p)
    rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | heq
    · omega
    · have hdvd_s : p ∣ S p := by
        have h := Nat.gcd_dvd_right p (S p)
        rwa [heq] at h
      exact hndvd hdvd_s
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, gcd_gt_one_of_prime_smod (by norm_num) Smod_2⟩
    · exact ⟨by norm_num, gcd_gt_one_of_prime_smod (by norm_num) Smod_11⟩
    · exact ⟨by norm_num, gcd_gt_one_of_prime_smod (by norm_num) Smod_17⟩
    · exact ⟨by norm_num, gcd_gt_one_of_prime_smod (by norm_num) Smod_2161⟩
