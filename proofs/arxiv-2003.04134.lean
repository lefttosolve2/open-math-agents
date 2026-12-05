import OMAStatements.S_arxiv_2003_04134

namespace OMA.S_arxiv_2003_04134

private theorem q1 {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : 0 < d :=
  Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)

private theorem q2 {a b : ℕ} (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  constructor
  · by_contra! he
    have hz : a % 2 = 0 := by omega
    simp [hz] at h
  · by_contra! he
    have hz : b % 2 = 0 := by omega
    simp [hz] at h

private theorem q3 {a b : ℕ} (h : (a * b) % 2 = 0) (hb : b % 2 = 1) :
    a % 2 = 0 := by
  rwa [Nat.mul_mod, hb, mul_one, Nat.mod_mod] at h

private theorem q4 {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors := by
  obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel h).symm⟩, hn⟩

private theorem q5 {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
  have z14 := Nat.pos_of_mem_divisors (q4 hd)
  have hn := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  calc
    n / (n / d) = (n / d * d) / (n / d) := congrArg (fun z => z / (n / d)) hn.symm
    _ = d := Nat.mul_div_cancel_left d z14

private theorem q6 {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (he : (n / d) % 2 = 0) : 2 * d ∣ n ∧ n / (2 * d) = n / d / 2 := by
  have z0 : n / d = 2 * (n / d / 2) := by omega
  have z1 : (2 * d) * (n / d / 2) = n := by
    calc
      (2 * d) * (n / d / 2) = (2 * (n / d / 2)) * d := by ac_rfl
      _ = n / d * d := congrArg (· * d) z0.symm
      _ = n := Nat.div_mul_cancel hd
  exact ⟨⟨_, z1.symm⟩, by
    calc
      n / (2 * d) = ((2 * d) * (n / d / 2)) / (2 * d) :=
        congrArg (· / (2 * d)) z1.symm
      _ = _ := Nat.mul_div_cancel_left _ (by have := q1 hn hd; omega)⟩

private theorem divisor_count (n : ℕ) (hn : 0 < n) :
    (D n).card = (n.divisors.filter fun d => d % 4 ≠ 2).card := by
  by_cases he : n % 2 = 0
  · let z4 := n.divisors.filter fun d => d % 2 = 0
    calc
      (D n).card = z4.card := by
        apply Finset.card_bij' (fun k _ => n / k) (fun k _ => n / k)
        · intro k hk
          obtain ⟨hk, hq⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨q4 hk, hq.trans he⟩
        · intro q hq
          obtain ⟨hq, hqe⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨q4 hq, by rw [q5 hq, hqe, he]⟩
        · intro k hk
          exact q5 (Finset.mem_filter.mp hk).1
        · intro q hq
          exact q5 (Finset.mem_filter.mp hq).1
      _ = (n.divisors.filter fun d => d % 4 ≠ 2).card := by
        refine Finset.card_bij' (s := z4) (t := n.divisors.filter fun d => d % 4 ≠ 2)
          (fun d _ => if d % 4 = 2 then d / 2 else d)
          (fun d _ => if d % 2 = 1 then 2 * d else d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd, hde⟩ := Finset.mem_filter.mp hd
          by_cases hr : d % 4 = 2
          · have z10 : d / 2 ∣ d := ⟨2, by omega⟩
            have z3 : d / 2 % 4 ≠ 2 := by omega
            simp only [if_pos hr]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨z10.trans (Nat.dvd_of_mem_divisors hd), hn.ne'⟩, z3⟩
          · simp only [if_neg hr]
            exact Finset.mem_filter.mpr ⟨hd, hr⟩
        · intro d hd
          obtain ⟨hd, _⟩ := Finset.mem_filter.mp hd
          by_cases hr : d % 2 = 1
          · have z5 := Nat.dvd_of_mem_divisors hd
            have hq : (n / d) % 2 = 0 := by
              apply q3 (b := d) _ hr
              rwa [Nat.div_mul_cancel z5]
            simp only [if_pos hr]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨(q6 hn z5 hq).1, hn.ne'⟩, by omega⟩
          · simp only [if_neg hr]
            exact Finset.mem_filter.mpr ⟨hd, by omega⟩
        · intro d hd
          have hde := (Finset.mem_filter.mp hd).2
          by_cases hr : d % 4 = 2
          · have z3 : d / 2 % 2 = 1 := by omega
            simp only [if_pos hr, if_pos z3]
            omega
          · have z20 : d % 2 ≠ 1 := by omega
            simp [hr, z20]
        · intro d hd
          have z16 := (Finset.mem_filter.mp hd).2
          by_cases hr : d % 2 = 1
          · have h2 : (2 * d) % 4 = 2 := by omega
            simp [hr, h2]
          · simp [hr, z16]
  · have z15 : n % 2 = 1 := by omega
    have z6 {d} (hd : d ∈ n.divisors) : (n / d) % 2 = 1 ∧ d % 2 = 1 := by
      apply q2
      rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    have hD : D n = n.divisors := by
      ext d
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun h => Finset.mem_filter.mpr ⟨h, (z6 h).1.trans z15.symm⟩⟩
    have z9 : (n.divisors.filter fun d => d % 4 ≠ 2) = n.divisors := by
      ext d
      refine ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, ?_⟩⟩
      have := (z6 h).2
      omega
    rw [hD, z9]

private theorem partition_classes (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
    ∃! k, k ∈ D n ∧ C n k m := by
  let g := n.gcd m
  have hd : g ∣ n := Nat.gcd_dvd_left n m
  have hg : g ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  have z2 {k : ℕ} (hk : k ∈ D n) (z12 : (n / k) % 4 = 2)
      (hkg : g = 2 * k) : g ∉ D n := by
    have z18 : (n / k) % 2 = 0 := by omega
    have z19 := (Finset.mem_filter.mp hk).2
    have z5 := (q6 hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1) z18).2
    intro h
    have hp := (Finset.mem_filter.mp h).2
    rw [hkg, z5] at hp
    omega
  by_cases h : g ∈ D n
  · refine ⟨g, ⟨h, hm, Or.inl rfl⟩, ?_⟩
    intro k hk
    rcases hk.2.2 with z0 | ⟨z12, z0⟩
    · exact z0.symm
    · exact (z2 hk.1 z12 z0 h).elim
  · have z21 : (n / g) % 2 ≠ n % 2 := fun z0 => h (Finset.mem_filter.mpr ⟨hg, z0⟩)
    have z1 := Nat.div_mul_cancel hd
    have z19 : n % 2 = 0 := by
      by_contra! hno
      have z3 : (n / g * g) % 2 = 1 := by rw [z1]; omega
      have := (q2 z3).1
      omega
    have z17 : (n / g) % 2 = 1 := by omega
    have z22 : g % 2 = 0 := by
      apply q3 (b := n / g) _ z17
      rwa [mul_comm, z1]
    let k := g / 2
    have z0 : g = 2 * k := by dsimp [k]; omega
    have z13 : k ∣ n := (show k ∣ g from ⟨2, by omega⟩).trans hd
    have z11 := q1 hn z13
    have z8 : n / k = 2 * (n / g) := by
      calc
        n / k = (k * (2 * (n / g))) / k := by
          congr 1
          calc
            n = (n / g) * g := z1.symm
            _ = k * (2 * (n / g)) := by rw [z0]; ac_rfl
        _ = _ := Nat.mul_div_cancel_left _ z11
    refine ⟨k, ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨z13, hn.ne'⟩, by rw [z8]; omega⟩,
      hm, Or.inr ⟨by rw [z8]; omega, z0⟩⟩, ?_⟩
    intro j hj
    rcases hj.2.2 with z7 | ⟨_, z7⟩
    · change g = j at z7
      exact (h (z7.symm ▸ hj.1)).elim
    · change g = 2 * j at z7
      omega

end OMA.S_arxiv_2003_04134

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04134.main := by
  intro n hn
  exact ⟨OMA.S_arxiv_2003_04134.divisor_count n hn,
    OMA.S_arxiv_2003_04134.partition_classes n hn⟩
