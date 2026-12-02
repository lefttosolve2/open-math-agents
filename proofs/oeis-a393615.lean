import OMAStatements.S_oeis_a393615

open OMA.S_oeis_a393615

namespace A393615Proof

private def Q0 (s : Multiset ℕ) : ℕ := (s.map fun a => a ^ 2).sum

private def Q1 (n k : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card = n ∧ (∀ a ∈ s, a ≤ n) ∧ Q0 s = k

private theorem Q2 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    ∃ c : Fin n → ℕ, (∑ i, c i) ≤ s.card ∧ (∑ i, c i * (i.val + 1) ^ 2) = Q0 s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [Q0]⟩
  | cons a s ih =>
    obtain ⟨c, hcard, hsum⟩ := ih fun b h => hb b (Multiset.mem_cons_of_mem h)
    by_cases ha : a = 0
    · refine ⟨c, hcard.trans (by simp), ?_⟩
      simpa [Q0, ha] using hsum
    · have hal : a ≤ n := hb a (Multiset.mem_cons_self _ _)
      let j : Fin n := ⟨a - 1, by omega⟩
      have hj : j.val + 1 = a := by dsimp [j]; omega
      refine ⟨fun i => c i + if i = j then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Multiset.card_cons]
        omega
      · simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, hj, hsum, Q0,
          Multiset.map_cons, Multiset.sum_cons]
        omega

private theorem Q3 (n k : ℕ) : Rep n k ↔ Q1 n k := by
  constructor
  · rintro ⟨c, hc, hsum⟩
    let s : Multiset ℕ := ∑ i : Fin n, Multiset.replicate (c i) (i.val + 1)
    have hsCard : s.card = ∑ i, c i := by simp [s]
    have hsSum : Q0 s = k := by
      let f := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun a : ℕ => a ^ 2))
      change f s = k
      rw [show s = ∑ i : Fin n, Multiset.replicate (c i) (i.val + 1) from rfl, map_sum]
      simpa [f, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] using hsum
    let padded := s + Multiset.replicate (n - s.card) 0
    refine ⟨padded, ?_, ?_, ?_⟩
    · simp only [padded, Multiset.card_add, Multiset.card_replicate]
      omega
    · intro a ha
      change a ∈ s + Multiset.replicate (n - s.card) 0 at ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp ha
        have := (Multiset.mem_replicate.mp hi).2
        omega
      · have := (Multiset.mem_replicate.mp ha).2
        omega
    · simpa [padded, Q0, Multiset.map_replicate, Multiset.sum_replicate] using hsSum
  · rintro ⟨s, hcard, hb, hsum⟩
    obtain ⟨c, hc, hs⟩ := Q2 n s hb
    exact ⟨c, hc.trans_eq hcard, hs.trans hsum⟩

private def Q4 (n a : ℕ) : ℕ := a * (2 * n - a)

private def Q5 (n : ℕ) (s : Multiset ℕ) : ℕ := (s.map (Q4 n)).sum

private def Q6 (n D : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card ≤ n ∧ (∀ a ∈ s, a ≤ n) ∧ Q5 n s = D

private theorem Q7 {n a : ℕ} (ha : a ≤ n) :
    (n - a) ^ 2 + Q4 n a = n ^ 2 := by
  rw [Q4, show 2 * n - a = n + (n - a) by omega]
  generalize hb : n - a = b
  have hn : n = b + a := by omega
  rw [hn]
  ring

private theorem Q8 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    Q0 (s.map fun a => n - a) + Q5 n s = s.card * n ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Q0, Q5]
  | cons a s ih =>
    have h := ih fun b hb' => hb b (Multiset.mem_cons_of_mem hb')
    have ha := Q7 (hb a (Multiset.mem_cons_self _ _))
    simp only [Q0, Q5, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.add_mul, one_mul] at h ⊢
    omega

private theorem Q9 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    (s.map fun a => n - a).map (fun a => n - a) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro a ha
  have h := hb a ha
  simp only [Function.comp_apply, id_eq]
  omega

private theorem Q10 {n D : ℕ} (hn : D ≤ n ^ 3) : Q6 n D ↔ Rep n (n ^ 3 - D) := by
  constructor
  · rintro ⟨s, hcard, hb, hsum⟩
    let p := s + Multiset.replicate (n - s.card) 0
    have hpCard : p.card = n := by
      simp only [p, Multiset.card_add, Multiset.card_replicate]
      omega
    have hpBound (a : ℕ) (ha : a ∈ p) : a ≤ n := by
      change a ∈ s + Multiset.replicate (n - s.card) 0 at ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact hb a ha
      · have := (Multiset.mem_replicate.mp ha).2
        omega
    have hpSum : Q5 n p = D := by
      simpa [p, Q5, Q4, Multiset.map_replicate, Multiset.sum_replicate] using hsum
    have h := Q8 n p hpBound
    rw [hpCard, hpSum, ← (show n ^ 3 = n * n ^ 2 from by ring)] at h
    apply (Q3 _ _).mpr
    exact ⟨p.map (fun a => n - a), by simp [hpCard], by
      intro a ha
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
      omega, by omega⟩
  · intro h
    obtain ⟨s, hcard, hb, hsum⟩ := (Q3 _ _).mp h
    let d := s.map fun a => n - a
    have hdB (a : ℕ) (ha : a ∈ d) : a ≤ n := by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
      omega
    have hd := Q8 n d hdB
    rw [show d.map (fun a => n - a) = s from Q9 n s hb,
      show d.card = n by simp [d, hcard], ← (show n ^ 3 = n * n ^ 2 from by ring), hsum] at hd
    refine ⟨d, by simp [d, hcard], hdB, ?_⟩
    omega

private theorem Q11 {n k : ℕ} (hk : Rep n k) : k ≤ n ^ 3 := by
  obtain ⟨s, hcard, hb, hsum⟩ := (Q3 _ _).mp hk
  have h := Q8 n (s.map fun a => n - a) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    omega)
  rw [Q9 n s hb, Multiset.card_map, hcard, hsum, ← (show n ^ 3 = n * n ^ 2 from by ring)] at h
  omega

private def Q12 (n : ℕ) : Set ℕ :=
  {m | ∀ k, 1 ≤ k → k ≤ m → Rep n k}

private theorem Q13 (n : ℕ) : BddAbove (Q12 n) := by
  refine ⟨n ^ 3, ?_⟩
  intro m hm
  by_cases hz : m = 0
  · omega
  · exact Q11 (hm m (by omega) le_rfl)

private theorem Q14 (n : ℕ) : (Q12 n).Nonempty :=
  ⟨0, by intro k hk hk'; omega⟩

private theorem Q15 (n : ℕ) : a n ≤ n ^ 3 := by
  exact csSup_le (Q14 n) (fun m hm => by
    by_cases hz : m = 0
    · omega
    · exact Q11 (hm m (by omega) le_rfl))

private theorem Q16 {n m : ℕ} (hm : ∀ k, 1 ≤ k → k ≤ m → Rep n k) : m ≤ a n :=
  le_csSup (Q13 n) hm

private theorem Q17 {n k : ℕ} (hk : 1 ≤ k) (hMiss : ¬ Rep n k) : a n < k := by
  have h : a n ∈ Q12 n := Nat.sSup_mem (Q14 n) (Q13 n)
  by_contra! hh
  exact hMiss (h k hk hh)

end A393615Proof

namespace A393615Proof

private def Q18 (a : ℕ) : ℕ := a.choose 2

private theorem Q19 (a : ℕ) : 2 * Q18 a = a * (a - 1) := by
  simpa [Q18, Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose a 2).symm

private theorem Q20 (a : ℕ) : Q18 (a + 1) = Q18 a + a := by
  unfold Q18
  rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right, Nat.add_comm]

private theorem Q21 (M : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ Q18 r ≤ M ∧ M - Q18 r < r := by
  have hex : ∃ a, M < Q18 a := by
    refine ⟨M + 2, ?_⟩
    have h := Q19 (M + 2)
    have he : M + 2 - 1 = M + 1 := by omega
    rw [he] at h
    nlinarith
  let k := Nat.find hex
  have hk : M < Q18 k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp [Q18] at hk
  let r := k - 1
  have hr : r + 1 = k := by dsimp only [r]; omega
  have hle : Q18 r ≤ M := by
    have h := Nat.find_min hex (by change r < k; omega)
    omega
  refine ⟨r, by omega, hle, ?_⟩
  rw [← hr, Q20] at hk
  omega

private theorem Q22 (a M B : ℕ) (h : Q18 a ≤ M) (hb : 2 * M < B ^ 2) : a ≤ B := by
  by_contra! hn
  have h₀ : B ≤ a - 1 := by omega
  have hp : B ^ 2 ≤ (a - 1) ^ 2 := Nat.pow_le_pow_left h₀ 2
  have hm : (a - 1) ^ 2 ≤ a * (a - 1) := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [← Q19] at hm
  omega

private def Q23 (s : Multiset ℕ) : ℕ := (s.map Q18).sum

private theorem Q24 (s : Multiset ℕ) (h : ∀ a ∈ s, 1 ≤ a) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hl := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have ha := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem Q25 (n M : ℕ) (hM : M < 2 * n) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) ∧ Q23 s = M ∧
      s.sum ≤ 2 * n.sqrt + 6 * n.sqrt.sqrt + 11 := by
  obtain ⟨r, hrpos, hrle, hR⟩ := Q21 M
  let R := M - Q18 r
  obtain ⟨t, htpos, htle, hT⟩ := Q21 R
  let T := R - Q18 t
  let u := n.sqrt
  let v := u.sqrt
  have hu : n < (u + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hv : u < (v + 1) ^ 2 := Nat.lt_succ_sqrt' u
  have hr : r ≤ 2 * u + 2 := Q22 r M _ hrle (by nlinarith)
  have htr : R < r := hR
  have hRlin : R ≤ 2 * u + 1 := by omega
  have hv' : u + 1 ≤ (v + 1) ^ 2 := by omega
  have ht : t ≤ 2 * v + 3 := Q22 t R _ htle (calc
    2 * R ≤ 2 * (2 * u + 1) := Nat.mul_le_mul_left _ hRlin
    _ < 4 * (u + 1) := by omega
    _ ≤ 4 * (v + 1) ^ 2 := Nat.mul_le_mul_left _ hv'
    _ ≤ (2 * v + 3) ^ 2 := by
      have h : 4 * (v + 1) ^ 2 + (4 * v + 5) = (2 * v + 3) ^ 2 := by ring
      omega)
  let s := r ::ₘ t ::ₘ Multiset.replicate T 2
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    simp only [s, Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hrpos
    · exact htpos
    · have h := (Multiset.mem_replicate.mp ha).2
      omega
  · have hTwo : Q18 2 = 1 := by decide
    simp only [s, Q23, Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
      Multiset.sum_replicate, hTwo, smul_eq_mul, mul_one]
    dsimp only [T, R]
    omega
  · change s.sum ≤ 2 * u + 6 * v + 11
    simp only [s, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    change T < t at hT
    omega

private theorem Q26 (n M A : ℕ) (hM : M < 2 * n)
    (hA : 2 * n.sqrt + 6 * n.sqrt.sqrt + 11 ≤ A) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) ∧ s.sum = A ∧ Q23 s = M := by
  obtain ⟨s, hpos, htri, hcost⟩ := Q25 n M hM
  let t := s + Multiset.replicate (A - s.sum) 1
  refine ⟨t, ?_, ?_, ?_⟩
  · intro a ha
    change a ∈ s + Multiset.replicate (A - s.sum) 1 at ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact hpos a ha
    · have he := (Multiset.mem_replicate.mp ha).2
      omega
  · simp only [t, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · have hOne : Q18 1 = 0 := by decide
    simpa [t, Q23, Multiset.map_replicate, Multiset.sum_replicate, hOne] using htri

private theorem Q27 {n a : ℕ} (ha : a ≤ n) :
    Q4 n a + 2 * Q18 a = (2 * n - 1) * a := by
  by_cases hz : a = 0
  · simp [Q4, Q18, hz]
  · rw [Q4, Q19, ← Nat.mul_add, show (2 * n - a) + (a - 1) = 2 * n - 1 by omega]
    exact Nat.mul_comm _ _

private theorem Q28 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    Q5 n s + 2 * Q23 s = (2 * n - 1) * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Q5, Q23]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have ha := Q27 (hb a (Multiset.mem_cons_self _ _))
    simp only [Q5, Q23, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem Q29 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    Q5 n s + Q0 s = 2 * n * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Q5, Q0]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have hal := hb a (Multiset.mem_cons_self _ _)
    have ha : Q4 n a + a ^ 2 = 2 * n * a := by
      rw [Q4, pow_two, ← Nat.mul_add, Nat.sub_add_cancel (by omega : a ≤ 2*n), Nat.mul_comm a]
    simp only [Q5, Q0, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem Q30 (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    n * s.sum ≤ Q5 n s := by
  induction s using Multiset.induction_on with
  | empty => simp [Q5]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have hal := hb a (Multiset.mem_cons_self _ _)
    have ha : n * a ≤ Q4 n a := by
      rw [Q4, Nat.mul_comm n a]
      exact Nat.mul_le_mul_left a (by omega)
    simp only [Q5, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem Q31 (s : Multiset ℕ) : Q0 s ≤ s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Q0]
  | cons a s ih =>
    simp only [Q0, Multiset.map_cons, Multiset.sum_cons] at *
    calc
      a ^ 2 + (s.map fun a => a ^ 2).sum ≤ a ^ 2 + s.sum ^ 2 := Nat.add_le_add_left ih _
      _ ≤ (a + s.sum) ^ 2 := by
        have h : a ^ 2 + s.sum ^ 2 + 2 * a * s.sum = (a + s.sum) ^ 2 := by ring
        omega

end A393615Proof


namespace A393615Proof

private def Q32 (n : ℕ) : ℕ := 2 * n - 1
private def Q33 (n : ℕ) : ℕ := 2 * n.sqrt + 6 * n.sqrt.sqrt + 11
private def Q34 (n : ℕ) : ℕ := Q32 n * (2 * n.sqrt - 4) + 2
private def Q35 (n : ℕ) : ℕ := Q32 n * Q33 n

private theorem Q36 {n : ℕ} (hn : 10000 ≤ n) : 100 ≤ n.sqrt := by
  exact Nat.le_sqrt.mpr (by omega)

private theorem Q37 {n : ℕ} (hn : 10000 ≤ n) : 2 * Q35 n ≤ n ^ 2 := by
  let u := n.sqrt
  have h100 : 100 ≤ u := Q36 hn
  have hu : u ^ 2 ≤ n := Nat.sqrt_le' n
  have hv : u.sqrt ≤ u := Nat.sqrt_le_self _
  have hbu : Q33 n ≤ 8 * u + 11 := by unfold Q33; change 2 * u + 6 * u.sqrt + 11 ≤ _; omega
  have hmul : 100 * u ≤ u ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h100
  have hbn : 4 * Q33 n ≤ n := by omega
  unfold Q35 Q32
  calc
    2 * ((2 * n - 1) * Q33 n) ≤ 2 * ((2 * n) * Q33 n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = n * (4 * Q33 n) := by ring
    _ ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hbn

private theorem Q38 {n : ℕ} (hn : 10000 ≤ n) : ¬ Q6 n (Q34 n) := by
  rintro ⟨s, _, hb, hsum⟩
  let u := n.sqrt
  let t := 2 * u - 4
  let A := s.sum
  let c := Q32 n
  have hu : 100 ≤ u := Q36 hn
  have hut : t + 4 = 2 * u := by dsimp [t]; omega
  have hu2 : u ^ 2 ≤ n := Nat.sqrt_le' n
  have hc : c + 1 = 2 * n := by unfold c Q32; omega
  have hT : c * t + 2 + 2 * Q23 s = c * A := by
    simpa only [hsum, Q34, c, t, u, A, Q32] using Q28 n s hb
  have hB : c * t + 2 + Q0 s = 2 * n * A := by
    simpa only [hsum, Q34, c, t, u, A] using Q29 n s hb
  have hbound : n * A ≤ c * t + 2 := by
    simpa only [hsum, Q34, c, t, u, A] using Q30 n s hb
  have hBA : Q0 s ≤ A ^ 2 := Q31 s
  have hAt : t < A := by
    by_contra! h
    have hh := Nat.mul_le_mul_left c h
    omega
  have hpar : A % 2 = t % 2 := by
    have hparC : c % 2 = 1 := by omega
    have hcong := congrArg (· % 2) hT
    change (c * t + 2 + 2 * Q23 s) % 2 = (c * A) % 2 at hcong
    have hOddMul (x : ℕ) : c * x % 2 = x % 2 := by
      rw [Nat.mul_mod, hparC, one_mul, Nat.mod_mod]
    have hEven : (2 + 2 * Q23 s) % 2 = 0 := by omega
    rw [Nat.add_assoc, Nat.add_mod (c * t), hOddMul t, hEven, add_zero,
      Nat.mod_mod, hOddMul A] at hcong
    exact hcong.symm
  have htA : t + 2 ≤ A := by omega
  have hsm : c * t + 2 < n ^ 2 := by
    have hu100 : 100 * u ≤ u ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu
    have hct : c * t ≤ (2 * n) * t := Nat.mul_le_mul_right _ (by omega)
    have hnn := Nat.mul_le_mul_left n (show 2 * t + 1 ≤ n by omega)
    have hex : (2 * n) * t + n = n * (2 * t + 1) := by ring
    rw [← hex, ← pow_two] at hnn
    omega
  have hAn : A ≤ n := by
    by_contra! h
    have hle : n ^ 2 ≤ n * A := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hmon : 2 * n * (t + 2) + A ^ 2 ≤ 2 * n * A + (t + 2) ^ 2 := by
    zify
    have hh : (0 : ℤ) ≤ ((A : ℤ) - ((t : ℤ) + 2)) * (2 * (n : ℤ) - A - (t + 2)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hstrict : c * t + 2 + (t + 2) ^ 2 < 2 * n * (t + 2) := by
    have ht2 : (t + 2) ^ 2 + 4 * (t + 2) + 4 = 4 * (u ^ 2) := by
      have h := congrArg (· ^ 2) hut
      calc
        _ = (t + 4) ^ 2 := by ring
        _ = (2 * u) ^ 2 := h
        _ = _ := by ring
    have hct : c * t + t = 2 * n * t := by rw [← hc]; ring
    have he : 2 * n * (t + 2) = 2 * n * t + 4 * n := by ring
    omega
  omega

private theorem Q39 {n : ℕ} (hn : 10000 ≤ n) : n ^ 2 < n ^ 3 := by
  have hsq : 0 < n ^ 2 := by positivity
  have hm := Nat.mul_lt_mul_of_pos_left (show 1 < n by omega) hsq
  rwa [mul_one, ← (show n ^ 3 = n ^ 2 * n from by ring)] at hm

private theorem Q40 {n : ℕ} (hn : 10000 ≤ n) : Q34 n ≤ n ^ 3 - a n := by
  have hsmall := Q37 hn
  have hLu : Q34 n ≤ Q35 n := by
    have hgap : 2 * n.sqrt - 4 + 1 ≤ Q33 n := by unfold Q33; omega
    have hc : 2 ≤ Q32 n := by unfold Q32; omega
    have h := Nat.mul_le_mul_left (Q32 n) hgap
    rw [Nat.mul_add, mul_one] at h
    unfold Q34 Q35
    omega
  have hpow := Q39 hn
  have hpos : 1 ≤ n ^ 3 - Q34 n := by omega
  have hrep : ¬ Rep n (n ^ 3 - Q34 n) :=
    fun h => Q38 hn ((Q10 (by omega)).mpr h)
  have hlt := Q17 hpos hrep
  omega

end A393615Proof

namespace A393615Proof

private theorem Q41 {n d : ℕ} (hn : 10000 ≤ n) (hd₁ : Q35 n ≤ d)
    (hd₂ : 2 * d ≤ 3 * n ^ 2) :
    ∃ s : Multiset ℕ, s.card ≤ n - 3 ∧ (∀ a ∈ s, a ≤ n) ∧ Q5 n s = d := by
  let c := Q32 n
  let q := d / c
  let A := q + 1 + (d + q + 1) % 2
  have hc : c + 1 = 2 * n := by unfold c Q32; omega
  have hcp : 0 < c := by omega
  have hq₁ : c * q ≤ d := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hq₂ : d < c * (q + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hcp).mp (by change q < q + 1; omega)
  have hA₁ : d ≤ c * A := le_trans (Nat.le_of_lt hq₂) (Nat.mul_le_mul_left _ (by unfold A; omega))
  have hA₂ : c * A ≤ d + 2 * c := by
    have h := Nat.mul_le_mul_left c (show A ≤ q + 2 by unfold A; omega)
    have he : c * (q + 2) = c * q + 2 * c := by ring
    omega
  have hApar : c * A % 2 = d % 2 := by
    have hp : c % 2 = 1 := by omega
    rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
    unfold A
    omega
  let M := (c * A - d) / 2
  have hM₂ : 2 * M + d = c * A := by unfold M; omega
  have hM : M < 2 * n := by omega
  have hA₃ : Q33 n ≤ A := by
    have h : Q33 n ≤ q := by
      apply (Nat.le_div_iff_mul_le hcp).mpr
      simpa [Q35, c, Nat.mul_comm] using hd₁
    unfold A
    omega
  have hA₄ : A ≤ n - 3 := by
    have h₁ : 7 * n ≤ 4 * c := by omega
    have h₂ : 7 * n ≤ 8 * (n - 4) := by omega
    have hm := Nat.mul_le_mul h₁ h₂
    have hl : (7 * n) * (7 * n) = 49 * n ^ 2 := by ring
    have hr : (4 * c) * (8 * (n - 4)) = 32 * (c * (n - 4)) := by ring
    rw [hl, hr] at hm
    have hp : 0 < n ^ 2 := by positivity
    have hlim : d < c * (n - 4) := by omega
    have hq : q < n - 4 := by
      apply (Nat.div_lt_iff_lt_mul hcp).mpr
      rwa [Nat.mul_comm]
    unfold A
    omega
  obtain ⟨s, hpos, hsum, htri⟩ := Q26 n M A hM hA₃
  have hcard := Q24 s hpos
  have hbound (a : ℕ) (ha : a ∈ s) : a ≤ n := by
    have hs := Multiset.le_sum_of_mem ha
    omega
  refine ⟨s, by omega, hbound, ?_⟩
  have he := Q28 n s hbound
  change Q5 n s + 2 * Q23 s = c * s.sum at he
  rw [hsum, htri] at he
  omega

private theorem Q42 {n D : ℕ} (hn : 10000 ≤ n) (hD : D ≤ n ^ 3)
    (hLarge : 4 * n ^ 2 ≤ D) : Rep n (n ^ 3 - D) := by
  let k := n ^ 3 - D
  let q := k / n ^ 2
  let r := k % n ^ 2
  have hdiv : n ^ 2 * q + r = k :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div k _)
  have hkd : k + D = n ^ 3 := by unfold k; omega
  have hn₂ : 0 < n ^ 2 := by positivity
  have hr : r < n ^ 2 := Nat.mod_lt _ hn₂
  change Rep n k
  clear_value r q k
  have hq : q + 4 ≤ n := by
    have he : n ^ 3 = n ^ 2 * n := by ring
    have hq' : n ^ 2 * (q + 4) ≤ n ^ 2 * n := by
      rw [← he, Nat.mul_add, Nat.mul_comm (n ^ 2) 4]
      omega
    exact Nat.le_of_mul_le_mul_left hq' hn₂
  obtain ⟨a, b, c, e, hs⟩ := Nat.sum_four_squares r
  have hroot (x : ℕ) (hx : x ^ 2 ≤ r) : x ≤ n := by
    by_contra! h
    have he : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  let roots := (a ::ₘ b ::ₘ c ::ₘ e ::ₘ Multiset.replicate q n) +
    Multiset.replicate (n - (q + 4)) 0
  apply (Q3 _ _).mpr
  refine ⟨roots, ?_, ?_, ?_⟩
  · simp only [roots, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
    omega
  · intro x hx
    simp only [roots, Multiset.mem_add, Multiset.mem_cons] at hx
    rcases hx with (rfl | rfl | rfl | rfl | h) | h
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact (Multiset.mem_replicate.mp h).2.le
    · exact (Multiset.mem_replicate.mp h).2.le.trans (Nat.zero_le _)
  · simp only [roots, Q0, Multiset.map_add, Multiset.map_cons, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    rw [Nat.mul_comm q]
    omega

private theorem Q43 {n D : ℕ} (hn : 10000 ≤ n) (hD : D ≤ n ^ 3)
    (hAbove : Q35 n ≤ D) (hSmall : D < 4 * n ^ 2) : Rep n (n ^ 3 - D) := by
  let q := D / n ^ 2
  let r := D % n ^ 2
  have hn₂ : 0 < n ^ 2 := by positivity
  have hq : q < 4 := by
    apply (Nat.div_lt_iff_lt_mul hn₂).mpr
    simpa [Nat.mul_comm] using hSmall
  have hr : r < n ^ 2 := Nat.mod_lt _ hn₂
  have hdiv : q * n ^ 2 + r = D := by
    calc
      q * n ^ 2 + r = r + n ^ 2 * q := by ac_rfl
      _ = D := Nat.mod_add_div D (n ^ 2)
  clear_value q r
  have hs := Q37 hn
  have hchoice : ∃ j d, j ≤ 3 ∧ Q35 n ≤ d ∧ 2 * d ≤ 3 * n ^ 2 ∧ j * n ^ 2 + d = D := by
    by_cases h : Q35 n ≤ r
    · exact ⟨q, r, by omega, h, by omega, hdiv⟩
    · have hqp : 0 < q := by
        by_contra! hz
        have he : q = 0 := by omega
        rw [he, zero_mul, zero_add] at hdiv
        omega
      refine ⟨q - 1, n ^ 2 + r, by omega, by omega, by omega, ?_⟩
      have hdiff : q - 1 + 1 = q := by omega
      rw [← hdiff, Nat.add_mul, one_mul] at hdiv
      omega
  obtain ⟨j, d, hj, hd₁, hd₂, hd⟩ := hchoice
  obtain ⟨s, hsCard, hsB, hsD⟩ := Q41 hn hd₁ hd₂
  have hFull : Q4 n n = n ^ 2 := by
    simpa using (Q7 (le_rfl : n ≤ n))
  apply (Q10 hD).mp
  refine ⟨Multiset.replicate j n + s, ?_, ?_, ?_⟩
  · simp only [Multiset.card_add, Multiset.card_replicate]
    omega
  · intro a ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact (Multiset.mem_replicate.mp ha).2.le
    · exact hsB a ha
  · simpa [Q5, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hFull,
      show (s.map (Q4 n)).sum = d from hsD] using hd

private theorem Q44 {n : ℕ} (hn : 10000 ≤ n) : n ^ 3 - a n ≤ Q35 n := by
  have hsmall := Q37 hn
  have hpow := (Q39 hn).le
  have hrep : n ^ 3 - Q35 n ≤ a n := by
    apply Q16
    intro k hk hku
    let D := n ^ 3 - k
    have hD : D ≤ n ^ 3 := Nat.sub_le _ _
    have he : n ^ 3 - D = k := by unfold D; omega
    rw [← he]
    by_cases hLarge : 4 * n ^ 2 ≤ D
    · exact Q42 hn hD hLarge
    · exact Q43 hn hD (by unfold D; omega) (by omega)
  omega

end A393615Proof

open Filter Topology

namespace A393615Proof

private theorem Q45 (n : ℕ) :
    (n.sqrt : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n < (n.sqrt : ℝ) + 1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n

private theorem Q46 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem Q47 :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q46
  have hl : Tendsto (fun n : ℕ => 1 - 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    rw [le_div_iff₀ hp, sub_mul, one_mul, div_mul_cancel₀ 1 hp.ne']
    linarith [(Q45 n).2]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    exact (div_le_one hp).mpr (Q45 n).1

private theorem Q48 :
    Tendsto (fun n : ℕ => (n.sqrt.sqrt : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Q46
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hpp : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.2 hp
    have hmono : (n.sqrt.sqrt : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
      (Q45 n.sqrt).1.trans (Real.sqrt_le_sqrt (Q45 n).1)
    calc
      _ ≤ Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt n := div_le_div_of_nonneg_right hmono hp.le
      _ = 1 / Real.sqrt (Real.sqrt (n : ℝ)) := by
        apply (div_eq_div_iff hp.ne' hpp.ne').mpr
        simpa only [one_mul] using Real.mul_self_sqrt hp.le

private theorem Q49 :
    Tendsto (fun n : ℕ => (Q32 n : ℝ) / n) atTop (𝓝 2) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => 2 - (1 : ℝ) / n) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Q32, Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    sub_div, mul_div_cancel_right₀ 2 hp]

private theorem Q50 :
    Tendsto (fun n : ℕ => (Q35 n : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
  have hconst : Tendsto (fun n : ℕ => (11 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q46
  have hr := ((Q47.const_mul (2 : ℝ)).add (Q48.const_mul 6)).add hconst
  have hr' : Tendsto (fun n : ℕ => (Q33 n : ℝ) / Real.sqrt n) atTop (𝓝 2) := by
    have hr'' : Tendsto (fun n : ℕ => 2 * ((n.sqrt : ℝ) / Real.sqrt n) +
        6 * ((n.sqrt.sqrt : ℝ) / Real.sqrt n) + 11 / Real.sqrt n) atTop (𝓝 2) := by
      simpa using hr
    apply hr''.congr
    intro n
    unfold Q33
    push_cast
    ring
  have hh : Tendsto (fun n : ℕ => ((Q32 n : ℝ) / (n : ℝ)) *
      ((Q33 n : ℝ) / Real.sqrt n)) atTop (𝓝 4) := by
    convert Q49.mul hr' using 1
    norm_num
  apply hh.congr
  intro n
  simp only [Q35, Nat.cast_mul, div_mul_div_comm]

private theorem Q51 :
    Tendsto (fun n : ℕ => (Q34 n : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
  have hconst : Tendsto (fun n : ℕ => (4 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q46
  have hr : Tendsto (fun n : ℕ => 2 * ((n.sqrt : ℝ) / Real.sqrt n) - 4 / Real.sqrt n) atTop (𝓝 2) := by
    simpa using (Q47.const_mul (2 : ℝ)).sub hconst
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt n) atTop atTop := hn.atTop_mul_atTop₀ Q46
  have hc : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hh := (Q49.mul hr).add hc
  have hh' : Tendsto (fun n : ℕ => (Q32 n : ℝ) / n *
      (2 * ((n.sqrt : ℝ) / Real.sqrt n) - 4 / Real.sqrt n) +
      2 / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
    convert hh using 1
    norm_num
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  have hu := Q36 hn
  have h : 4 ≤ 2 * n.sqrt := by omega
  rw [Q34, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h, Nat.cast_mul]
  push_cast
  rw [add_div, ← div_mul_div_comm]
  ring

private theorem exact_constant :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (n : ℝ) ^ 3 - (a n : ℝ))
        (fun n : ℕ => 4 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3 - (a n : ℝ)) / ((n : ℝ) * Real.sqrt n))
      atTop (𝓝 4) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' Q51 Q50 ?_ ?_
    · filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : (Q34 n : ℝ) ≤ ((n ^ 3 - a n : ℕ) : ℝ) := by exact_mod_cast Q40 hn
      simpa only [Nat.cast_sub (Q15 n), Nat.cast_pow] using h
    · filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : ((n ^ 3 - a n : ℕ) : ℝ) ≤ (Q35 n : ℝ) := by exact_mod_cast Q44 hn
      simpa only [Nat.cast_sub (Q15 n), Nat.cast_pow] using h
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hh : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3 - (a n : ℝ)) /
      ((n : ℝ) * Real.sqrt n) / 4) atTop (𝓝 1) := by
    convert hs.div_const (4 : ℝ) using 1
    norm_num
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change _ = ((n : ℝ) ^ 3 - (a n : ℝ)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2))
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
    ← Real.sqrt_eq_rpow, div_div, mul_comm 4]

end A393615Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a393615.main :=
  ⟨4, by norm_num, A393615Proof.exact_constant⟩
