import OMAStatements.S_oeis_a121217

open OMA.S_oeis_a121217

private def candidates (n : ℕ) : Set ℕ :=
  {x | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ 1 < Nat.gcd x (a (n-2))}

private theorem initial {n : ℕ} (h : n ≤ 3) : a n = n := by rw [a, dif_pos h]

private theorem nextTerm {n : ℕ} (h : 4 ≤ n) : a n = sInf (candidates n) := by
  rw [a, dif_neg (by omega)]
  rfl

private def bound (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i

private theorem le_bound (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : f i ≤ bound f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

private theorem shared {p x y : ℕ} (hp : 1 < p) (hx : p ∣ x) (hy : p ∣ y) (h : 0 < y) :
    1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ h) (Nat.dvd_gcd hx hy))

private theorem basic {n : ℕ} : 2 ≤ n → 2 ≤ a n ∧ (4 ≤ n → a n ∈ candidates n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 3
    · exact ⟨(initial h).symm ▸ hn, by omega⟩
    have prev := (ih (n-2) (by omega) (by omega)).1
    let b := bound a n + 1
    have mem : a n ∈ candidates n := by
      rw [nextTerm (by omega)]
      apply Nat.sInf_mem
      refine ⟨a (n-2) * b, by dsimp [b]; positivity, ?_, ?_⟩
      · intro i _ he
        have := le_bound a i.isLt.le
        have := Nat.le_mul_of_pos_left b (by omega : 0 < a (n-2))
        dsimp [b] at *
        omega
      · simpa using (show 1 < a (n-2) by omega)
    exact ⟨mem.2.2.trans_le (Nat.le_of_dvd mem.1 (Nat.gcd_dvd_left _ _)), fun _ => mem⟩

private theorem positive {n : ℕ} (h : 0 < n) : 0 < a n := by
  by_cases hn : n ≤ 3
  · rwa [initial hn]
  · have := (basic (n := n) (by omega)).1
    omega

private theorem injective (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (he : a i = a j) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  by_cases small : j ≤ 3
  · rwa [initial small, initial (h.trans small)] at he
  by_contra ne
  exact ((basic (n := j) (by omega)).2 (by omega)).2.1 ⟨i, by omega⟩ hi he

private theorem least {n x : ℕ} (h : 4 ≤ n) (hx : 0 < x)
    (hu : ∀ i, 0 < i → i < n → a i ≠ x) (hg : 1 < Nat.gcd x (a (n-2))) : a n ≤ x := by
  rw [nextTerm h]
  exact Nat.sInf_le ⟨hx, fun i hi => hu i hi i.isLt, hg⟩

private def frequent (q : ℕ) := ∀ N, ∃ n, N ≤ n ∧ q ∣ a n
private def occurs (v : ℕ) := ∃ n, 0 < n ∧ a n = v

private theorem propagate {q v : ℕ} (hq : q.Prime) (hf : frequent q) (hv : 0 < v)
    (hd : q ∣ v) : occurs v := by
  by_contra! missing
  have hu (i) (hi : 0 < i) : a i ≠ v := fun e => missing ⟨i, hi, e⟩
  have inf : {n | 2 ≤ n ∧ q ∣ a n}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, hd⟩ := hf (N+2)
    exact ⟨n, ⟨by omega, hd⟩, by omega⟩
  apply inf.image (f := fun n => a (n+2)) (by
    intro i _ j _ e
    have := injective _ _ (by omega) (by omega) e
    omega)
  apply (Set.finite_Iic v).subset
  rintro _ ⟨n, ⟨hn, hd'⟩, rfl⟩
  exact least (by omega) hv (fun i hi _ => hu i hi)
    (shared hq.two_le hd hd' (positive (by omega)))

private theorem some_frequent : ∃ p : ℕ, p.Prime ∧ frequent p := by
  classical
  by_contra! none
  have hb (p : ℕ) : ∃ B, ∀ n, B ≤ n → p.Prime → ¬ p ∣ a n := by
    by_cases hp : p.Prime
    · have h := none p hp
      unfold frequent at h
      push Not at h
      obtain ⟨B, h⟩ := h
      exact ⟨B, fun n hn _ => h n hn⟩
    · exact ⟨0, by tauto⟩
  choose B late using hb
  let E := bound a (B 2)
  let cut := bound B E + 2
  -- The first appearance of a prime factor above three is before cut.
  have early {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ex : ∃ n, 0 < n ∧ p ∣ a n) :
      p ≤ bound a cut := by
    let n := Nat.find ex
    obtain ⟨hn, hd⟩ := Nat.find_spec ex
    change 0 < n at hn
    change p ∣ a n at hd
    have h4 : 4 ≤ n := by
      by_contra! h
      rw [initial (by omega)] at hd
      have := Nat.le_of_dvd hn hd
      omega
    have hg := ((basic (n := n) (by omega)).2 h4).2.2
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (a n) (a (n-2)) ≠ 1)
    obtain ⟨hx, hy⟩ := Nat.dvd_gcd_iff.mp hqd
    have hne : p ≠ q := by
      rintro rfl
      exact Nat.find_min ex (show n-2 < n by omega) ⟨by omega, hy⟩
    have hl := Nat.le_of_dvd (positive hn)
      (((Nat.coprime_primes hp hq).2 hne).mul_dvd_of_dvd_of_dvd hd hx)
    have hqpos := hq.pos
    have used : ∃ i, 0 < i ∧ i < n ∧ a i = 2*q := by
      by_contra! hu
      have := least h4 (by omega : 0 < 2*q) hu
        (shared hq.two_le (dvd_mul_left q 2) hy (positive (by omega)))
      have := Nat.mul_lt_mul_of_pos_right (by omega : 2 < p) hqpos
      omega
    obtain ⟨i, _, _, hi⟩ := used
    have hE : q ≤ E := by
      have h : i ≤ B 2 := by
        by_contra! h
        exact late 2 i h.le Nat.prime_two (hi ▸ dvd_mul_right 2 q)
      have := le_bound a h
      dsimp [E]
      omega
    have hcut : n ≤ cut := by
      have := le_bound B hE
      by_contra! h
      exact late q (n-2) (by dsimp [cut] at h; omega) hq hy
    exact (Nat.le_of_dvd (positive hn) hd).trans (le_bound a hcut)
  let K := bound a cut + 3
  let N := bound B K + 2
  have hn : 2 ≤ N := by dsimp [N]; omega
  have ha := (basic hn).1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : a N ≠ 1)
  have hK : p ≤ K := by
    by_cases h : 3 < p
    · have := early hp h ⟨N, by omega, hd⟩
      dsimp [K]; omega
    · dsimp [K]; omega
  have := le_bound B hK
  exact late p N (by dsimp [N]; omega) hp hd

theorem OMA.solution : type_of% @OMA.S_oeis_a121217.main := by
  refine ⟨?_, injective⟩
  intro m hm
  by_cases h : m = 1
  · exact ⟨1, by decide, (initial (by decide : 1 ≤ 3)).trans h.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨q, hq, hf⟩ := some_frequent
  apply propagate hp _ hm hd
  intro N
  let b := bound a N + 1
  have hpq := Nat.mul_pos hp.pos hq.pos
  obtain ⟨n, hn, he⟩ := propagate hq hf (show 0 < p*q*b by dsimp [b]; positivity)
    (dvd_mul_of_dvd_left (dvd_mul_left q p) b)
  refine ⟨n, ?_, he ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) b⟩
  by_contra! h
  have := le_bound a h.le
  have := Nat.le_mul_of_pos_left b hpq
  dsimp [b] at *
  omega
