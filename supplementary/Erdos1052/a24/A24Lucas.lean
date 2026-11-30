import Mathlib

/-! Checkable Lucas certificates for the factor table used in the exponent profiles. -/
namespace Erdos1052.Fifth73.Cert

def modPower (b e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m else
    let x := modPower b (e/2) m
    let square := x*x % m
    if e%2 = 0 then square else square*b % m
termination_by e
decreasing_by omega

theorem cast_modPower (b e m : ℕ) : ((modPower b e m : ℕ) : ZMod m) = (b : ZMod m)^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modPower]
    split_ifs with zero parity
    · subst e; simp
    · have small := ih (e/2) (by omega)
      have he : e = e/2 + e/2 := by omega
      conv_rhs => rw [he,pow_add]
      simpa [small]
    · have small := ih (e/2) (by omega)
      have he : e = (e/2 + e/2) + 1 := by omega
      conv_rhs => rw [he,pow_succ,pow_add]
      simpa [small]

/-- A structurally recursive modular power for bounded certificate exponents. -/
def boundedPower (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
      if e=0 then 1 % m else
      let x := boundedPower b m fuel (e/2)
      let square := x*x % m
      if e%2=0 then square else square*b % m

theorem boundedPower_eq (b m k e : ℕ) (bound : e < 2^k) :
    boundedPower b m k e = modPower b e m := by
  induction k generalizing e with
  | zero =>
    have eq : e=0 := by simpa using bound
    subst e
    rw [boundedPower,modPower]; simp
  | succ k ih =>
    rw [boundedPower,modPower]
    by_cases z : e=0
    · simp [z]
    · have small : e/2 < 2^k := by rw [pow_succ] at bound; omega
      simp [z,ih (e/2) small]

def certPower (b e m : ℕ) :=
  if e < 2^256 then boundedPower b m 256 e else modPower b e m

theorem certPower_eq (b e m : ℕ) : certPower b e m = modPower b e m := by
  unfold certPower
  split_ifs with he
  · exact boundedPower_eq _ _ _ _ he
  · rfl

def lucasOK (p a : ℕ) (factors : List ℕ) : Bool :=
  p > 1 && factors.prod == p-1 && certPower a (p-1) p == 1 &&
    factors.all (fun q => certPower a ((p-1)/q) p % p != 1)

private theorem mem_of_dvd_prod {q : ℕ} (prime : q.Prime) (xs : List ℕ)
    (pr : ∀ r ∈ xs, r.Prime) (dvd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (prime.not_dvd_one dvd).elim
  | cons x xs ih =>
    rcases prime.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (pr _ (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pr r (by simp [hr])) h))

theorem lucas_of_certificate {p a : ℕ} {fs : List ℕ} (pr : ∀ q ∈ fs, q.Prime)
    (h : lucasOK p a fs = true) : p.Prime := by
  simp only [lucasOK,certPower_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hp,prod⟩,one⟩,nonone⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_modPower, one]; simp
  · intro q prime hd eq
    have hq := mem_of_dvd_prod prime fs pr (prod ▸ hd)
    apply nonone q hq
    have eq' := congrArg (ZMod.val : ZMod p → ℕ) eq
    rw [← cast_modPower] at eq'
    have p0 : NeZero p := ⟨by omega⟩
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hp] at eq'
    exact eq'

end Erdos1052.Fifth73.Cert
