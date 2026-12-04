import OMAReductions.R_oeis_a205649_R1

-- Step oeis-a205649.R1.H1: hypothesis H1 of reduction oeis-a205649.R1
-- Credit: @walterreade

namespace OeisA205649H1

private def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else
  match e with
  | 0 => 1
  | e + 1 =>
    let half := powMod a ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * a) % m
termination_by e

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    ((powMod a e m : ℕ) : ZMod m) = ((a : ℕ) : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    have hnot : ¬ m ≤ 1 := by omega
    rw [if_neg hnot]
    cases e with
    | zero => simp
    | succ k =>
      dsimp only
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ihh := ih ((k + 1) / 2) hlt
      by_cases hev : (k + 1) % 2 = 0
      · rw [if_pos hev, ZMod.natCast_mod, Nat.cast_mul, ihh, ← pow_add]
        congr 1; omega
      · rw [if_neg hev, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ihh,
          ← pow_add, ← pow_succ]
        congr 1; omega

private lemma prime_by_lucas (p a : ℕ) (hp1 : 1 < p) (qs : List ℕ)
    (hqs_prime : ∀ q ∈ qs, q.Prime)
    (hqs_cover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (hpow1 : powMod a (p - 1) p = 1)
    (hpowq : ∀ q ∈ qs, powMod a ((p - 1) / q) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod_eq a (p - 1) p hp1, hpow1, Nat.cast_one]
  · intro q hqp hqdvd
    have hqmem : q ∈ qs := hqs_cover q hqp hqdvd
    have hne : powMod a ((p - 1) / q) p ≠ 1 := hpowq q hqmem
    intro heq
    rw [← powMod_eq a ((p - 1) / q) p hp1] at heq
    have hlt : powMod a ((p - 1) / q) p < p := by
      have : ∀ x e, 1 < p → powMod x e p < p := by
        intro x e hp'
        cases e with
        | zero => unfold powMod; rw [if_neg (by omega)]; exact hp'
        | succ k =>
          unfold powMod; rw [if_neg (by omega)]; dsimp only
          split_ifs <;> exact Nat.mod_lt _ (by omega)
      exact this a ((p - 1) / q) hp1
    have hval : ((powMod a ((p - 1) / q) p : ℕ) : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val heq
    have : Fact (1 < p) := ⟨hp1⟩
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hne hval

private lemma dvd_list_mem {q : ℕ} (hq : q.Prime) :
    ∀ (l : List ℕ), (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l := by
  intro l hpr hdvd
  induction l with
  | nil =>
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | cons r rs ih =>
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hr := hpr r List.mem_cons_self
      rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hqr]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem r (ih (fun x hx => hpr x (List.mem_cons_of_mem r hx)) hqrs)

private lemma prime_p1 : Nat.Prime 1744293593087 := by
  apply prime_by_lucas 1744293593087 5 (by norm_num) [2, 11, 29, 73, 1163, 32203]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq hdvd
    have hprod : 1744293593087 - 1 = ([2, 11, 29, 73, 1163, 32203] : List ℕ).prod := by norm_num
    rw [hprod] at hdvd
    exact dvd_list_mem hq _ (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hdvd
  · decide +kernel
  · decide +kernel

private lemma prime_p2 : Nat.Prime (1744293593087 + 2) := by
  apply prime_by_lucas 1744293593089 13 (by norm_num) [2, 3, 19]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro q hq hdvd
    have hprod : 1744293593089 - 1 = 2 ^ 29 * 3 ^ 2 * 19 ^ 2 := by norm_num
    rw [hprod] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h19
    · rcases hq.dvd_mul.mp h1 with h2 | h3
      · have := hq.dvd_of_dvd_pow h2
        have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp this
        simp [this]
      · have := hq.dvd_of_dvd_pow h3
        have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp this
        simp [this]
    · have := hq.dvd_of_dvd_pow h19
      have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp this
      simp [this]
  · decide +kernel
  · decide +kernel

end OeisA205649H1

theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨1744293593087, OeisA205649H1.prime_p1, OeisA205649H1.prime_p2, ?_⟩
  have h : OMA.S_oeis_a205649.hammingDist2 1744293593087 (1744293593087 + 2) = 29 := by decide +kernel
  omega
