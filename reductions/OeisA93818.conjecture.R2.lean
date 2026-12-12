import FormalConjectures.OEIS.«93818»

/-!
# Integer recurrence and cross-prime incidences for harmonic numerators
Credit: @Zihanbubu
Notes 593148 and 914031 motivate separating a single prime from
competing primes. No canonical index, Wolstenholme restriction or
finiteness of the harmonic divisibility tree is assumed.
-/
namespace OMA.R_OeisA93818_conjecture_R2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    let F := (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun i x => (i+1)*x + i.factorial) k)
    ∃ n ≥ p, (F n).factorization p = n.factorial.factorization p + 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ, ∃ N ≥ B,
    let F := (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun i x => (i+1)*x + i.factorial) k)
    let S := (Finset.Icc p N).filter fun n =>
      (F n).factorization p = n.factorial.factorization p + 1
    2 * (∑ n ∈ S, ((Finset.Icc 2 n).filter fun q =>
      q.Prime ∧ q ≠ p ∧ n.factorial.factorization q < (F n).factorization q).card)
      ≤ S.card

lemma clearDen (F : ℕ → ℕ) (h0 : F 0 = 0)
    (hs : ∀ k, F (k+1) = (k+1)*F k + k.factorial) (n : ℕ) :
    (F n : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [h0, harmonic]
  | succ n ih =>
    rw [hs, Nat.factorial_succ, harmonic_succ]
    push_cast
    rw [ih]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

lemma compareVal (F : ℕ → ℕ) (h0 : F 0 = 0)
    (hs : ∀ k, F (k+1) = (k+1)*F k + k.factorial)
    (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : p.Prime) :
    (F n).factorization p - n.factorial.factorization p =
      (harmonic n).num.natAbs.factorization p := by
  have hf : F n ≠ 0 := by
    cases n with
    | zero => omega
    | succ j => rw [hs]; have := Nat.factorial_pos j; omega
  have hd := (harmonic n).den_ne_zero
  have e : F n * (harmonic n).den = (harmonic n).num.natAbs * n.factorial := by
    have r : ((F n : ℚ) * (harmonic n).den) = (harmonic n).num * (n.factorial : ℚ) := by
      calc
        _ = (harmonic n).num / ((harmonic n).den : ℚ) * n.factorial * (harmonic n).den := by
          rw [Rat.num_div_den, clearDen F h0 hs n, mul_comm (harmonic n)]
        _ = _ := by
          have hd' : ((harmonic n).den : ℚ) ≠ 0 := by exact_mod_cast hd
          field_simp
    have z : (F n : ℤ) * (harmonic n).den = (harmonic n).num * (n.factorial : ℤ) := by
      exact_mod_cast r
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs z
  have hnum : (harmonic n).num.natAbs ≠ 0 := by
    intro h
    rw [h, zero_mul] at e
    exact (Nat.mul_ne_zero hf hd) e
  have sum := congrArg (fun k : ℕ => k.factorization p) e
  simp only [Nat.factorization_mul hf hd, Nat.factorization_mul hnum
    (Nat.factorial_ne_zero n), Finsupp.add_apply] at sum
  by_cases h : p ∣ (harmonic n).num.natAbs
  · have hnd : ¬ p ∣ (harmonic n).den := by
      intro d
      have hg : Nat.gcd (harmonic n).num.natAbs (harmonic n).den = 1 := (harmonic n).reduced
      have := Nat.dvd_gcd h d
      rw [hg] at this
      exact hp.not_dvd_one this
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at sum
    omega
  · have := Nat.factorization_eq_zero_of_not_dvd h
    omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OeisA93818.conjecture := by
  intro h₁ h₂ p hp ho
  let F := (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun i x => (i+1)*x + i.factorial) k)
  have hs : ∀ k, F (k+1) = (k+1)*F k + k.factorial := fun k => rfl
  obtain ⟨m,hm,he⟩ := h₁ p hp ho
  obtain ⟨N,hN,hcount⟩ := h₂ p hp ho m
  let S := (Finset.Icc p N).filter fun n =>
    (F n).factorization p = n.factorial.factorization p + 1
  let T := fun n : ℕ => (Finset.Icc 2 n).filter fun q =>
    q.Prime ∧ q ≠ p ∧ n.factorial.factorization q < (F n).factorization q
  have pos := Finset.card_pos.mpr (show S.Nonempty from
    ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,hN⟩,he⟩⟩)
  change 2 * (∑ n ∈ S, (T n).card) ≤ S.card at hcount
  obtain ⟨n,hn,ht⟩ : ∃ n ∈ S, (T n).card = 0 := by
    by_contra! h
    have hsum : (∑ _n ∈ S, 1 : ℕ) ≤ ∑ n ∈ S, (T n).card :=
      Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (h i hi)
    simp at hsum
    omega
  obtain ⟨hn',hval⟩ := Finset.mem_filter.mp hn
  have hpn := (Finset.mem_Icc.mp hn').1
  have npos := hp.pos.trans_le hpn
  have val := compareVal F rfl hs n npos
  have one : (harmonic n).num.natAbs.factorization p = 1 := by
    rw [← val p hp,hval]
    omega
  have nz : (harmonic n).num.natAbs ≠ 0 := by
    intro h
    simp [h] at one
  have pd := (hp.dvd_iff_one_le_factorization nz).mpr one.ge
  have fac := hp.dvd_factorial.mpr hpn
  refine ⟨n,npos,?_⟩
  unfold OeisA93818.a
  obtain ⟨k,hk⟩ := Nat.dvd_gcd pd fac
  rw [hk]
  suffices k = 1 by simp [this]
  by_contra hne
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hne
  have both : p*q ∣ Nat.gcd (harmonic n).num.natAbs n.factorial := by
    rw [hk]
    exact Nat.mul_dvd_mul_left _ hqk
  have hd := both.trans (Nat.gcd_dvd_left _ _)
  by_cases eq : q = p
  · subst q
    rw [← pow_two] at hd
    have := (hp.pow_dvd_iff_le_factorization nz).mp hd
    omega
  · have d : q ∣ Nat.gcd (harmonic n).num.natAbs n.factorial :=
      (dvd_mul_left q p).trans both
    have hi := hq.factorization_pos_of_dvd nz (d.trans (Nat.gcd_dvd_left _ _))
    rw [← val q hq] at hi
    have mem : q ∈ T n := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq.two_le,hq.dvd_factorial.mp (d.trans (Nat.gcd_dvd_right _ _))⟩,
        hq,eq,by omega⟩
    exact (Finset.card_pos.mpr ⟨q,mem⟩).ne' ht

end OMA.R_OeisA93818_conjecture_R2
