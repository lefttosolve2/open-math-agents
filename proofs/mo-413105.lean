import OMAStatements.S_mo_413105
import Mathlib
private theorem pp {n p : ℕ} (h : n ≠ 0) (e : n.primeFactors = {p}) : ∃ a, n = p^a := by
  refine ⟨n.factorization p, ?_⟩
  simpa [e] using Nat.prod_primeFactors_pow_factorization h
private theorem mod8 (k : ℕ) : (3:ℕ)^(2*k) % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide
private theorem small {d a : ℕ} (h : d ∣ 2^a) (hh : ¬4 ∣ d) : d ≤ 2 := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  by_cases hk : 2 ≤ k
  · exact False.elim (hh (Nat.pow_dvd_pow 2 hk))
  · interval_cases k <;> decide
 theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  norm_num [Set.ext_iff]
  refine ⟨?_, ?_, by intros; omega⟩
  · intro n
    constructor
    · rintro ⟨hn,h,j⟩
      obtain ⟨a,ha⟩ := pp (by omega) h
      obtain ⟨b,hb⟩ := pp (by omega) j
      by_cases aa : a < 2
      · interval_cases a <;> norm_num at ha <;> omega
      have hd : 4 ∣ n := ha ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ a)
      let k := b / 2
      have bk : b = 2*k ∨ b = 2*k+1 := by dsimp [k]; omega
      rcases bk with bk|bk <;> rw [bk] at hb
      · let x := (3:ℕ)^k
        have hx : 0 < x := by positivity
        have eqn : n+1 = x*x := by simpa [x,pow_mul, mul_comm 2 k,pow_two] using hb
        have sub : x-1+1=x := by omega
        have fac : n = (x-1)*(x+1) := by nlinarith [congrArg (fun t => t*(x+1)) sub]
        have d1 : x-1 ∣ 2^a := ha ▸ fac ▸ dvd_mul_right ..
        have d2 : x+1 ∣ 2^a := ha ▸ fac ▸ dvd_mul_left ..
        by_cases q : 4 ∣ x-1
        · have := small d2 (by omega); nlinarith
        · have := small d1 q
          have : x ≤ 3 := by omega
          interval_cases x <;> omega
      · rw [pow_succ] at hb
        have mm := mod8 k
        omega
    · rintro (rfl|rfl) <;> norm_num [Nat.primeFactors, Nat.primeFactorsList]
  · intro n
    constructor
    · rintro ⟨hn,h,j⟩
      obtain ⟨a,ha⟩ := pp (by omega) h
      obtain ⟨b,hb⟩ := pp (by omega) j
      by_cases bb : b < 3
      · interval_cases b <;> norm_num at hb <;> omega
      have hd : 8 ∣ n+1 := hb ▸ Nat.pow_dvd_pow 2 (by omega : 3 ≤ b)
      let k := a / 2
      have ak : a = 2*k ∨ a = 2*k+1 := by dsimp [k]; omega
      have mm := mod8 k
      rcases ak with ak|ak <;> rw [ak] at ha
      · omega
      · rw [pow_succ] at ha; omega
    · rintro rfl
      norm_num [Nat.primeFactors, Nat.primeFactorsList]