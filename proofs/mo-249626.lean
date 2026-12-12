import OMAStatements.S_mo_249626
import Mathlib
open OMA.S_mo_249626

theorem OMA.S_mo_249626.replace_sum (f : ℕ × ℕ → ℕ) (d₀ ν₀ ν₁ : ℕ) :
    ∀ cs : List (ℕ × ℕ), (d₀, ν₀) ∈ cs →
      ((replaceFirst d₀ ν₀ ν₁ cs).map f).sum + f (d₀, ν₀) = (cs.map f).sum + f (d₀, ν₁)
  | [], h => absurd h (List.not_mem_nil)
  | p :: ps, h => by
    by_cases hp : p = (d₀, ν₀)
    · subst hp
      simp only [replaceFirst, if_true, List.map_cons, List.sum_cons]
      ring
    · have hm : (d₀, ν₀) ∈ ps := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hp
        · exact h
      have ih := OMA.S_mo_249626.replace_sum f d₀ ν₀ ν₁ ps hm
      simp only [replaceFirst, hp, if_false, List.map_cons, List.sum_cons]
      omega

theorem OMA.S_mo_249626.replace_valid (d₀ ν₀ ν₁ : ℕ) (hd : 1 ≤ d₀) :
    ∀ cs : List (ℕ × ℕ), validCenters cs → validCenters (replaceFirst d₀ ν₀ ν₁ cs)
  | [], _ => by simp [replaceFirst, validCenters]
  | p :: ps, h => by
    have hp : 1 ≤ p.1 := h p (List.mem_cons_self ..)
    have hps : validCenters ps := fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hpe : p = (d₀, ν₀)
    · simp only [replaceFirst, hpe, if_true]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hd
      · exact hps q hq
    · simp only [replaceFirst, hpe, if_false]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact OMA.S_mo_249626.replace_valid d₀ ν₀ ν₁ hd ps hps q hq

theorem OMA.S_mo_249626.nf (d n c s : ℕ) (cs : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hq : sumQuad cs + c = d * n ^ 2) (hl : sumLinear cs + s = d * n) (hcs : c < s * n) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  have hex : ∃ p ∈ cs, n < p.2 := by
    by_contra hc
    push_neg at hc
    have hle : sumQuad cs ≤ n * sumLinear cs := by
      simp only [sumQuad, sumLinear]
      rw [← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro p hp
      have := hc p hp
      calc p.1 * p.2 ^ 2 = (p.1 * p.2) * p.2 := by ring
        _ ≤ (p.1 * p.2) * n := Nat.mul_le_mul_left _ this
        _ = n * (p.1 * p.2) := by ring
    have h2 : n * sumLinear cs + n * s = d * n ^ 2 := by
      rw [← mul_add, hl]; ring
    nlinarith
  obtain ⟨p, hp, hpn⟩ := hex
  refine ⟨p, hp, hpn, ?_⟩
  have hle : p.1 * p.2 ^ 2 ≤ sumQuad cs := by
    simp only [sumQuad]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  by_contra hd
  push_neg at hd
  have h1 : n ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hpn (by norm_num)
  have h2 : d * n ^ 2 < d * p.2 ^ 2 := by
    have : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        have hs0 : s = 0 := by rw [zero_mul] at hl; omega
        subst hs0; simp at hcs
      · exact h
    exact Nat.mul_lt_mul_of_pos_left h1 this
  have h3 : d * p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right _ hd
  omega

theorem OMA.S_mo_249626.foldl_eq {r : ℕ} (f : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (acc : ℤ), l.foldl (fun acc i => acc + f i) acc = acc + (l.map f).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, OMA.S_mo_249626.foldl_eq f l, List.map_cons, List.sum_cons]; ring

theorem OMA.S_mo_249626.dpPair_eq {r : ℕ} (v w : ℤ × (Fin r → ℤ)) :
    dpPair v w = v.1 * w.1 - ∑ i, v.2 i * w.2 i := by
  rw [dpPair, OMA.S_mo_249626.foldl_eq, Fin.sum_univ_def, zero_add]

/-- Noether–Fano: if all multiplicities were ≤ n then Σdν² ≤ nΣdν contradicts the two equations,
and d_jν_j² ≤ dn² < dν_j² forces d_j < d; for d = 2, 3 the maximal centres have small degree, the
Bertini/Geiser involutions preserve the invariants (ring identities) and strictly lower n, so
strong induction on n gives the descent; the lattice facts are direct sums over Fin r. -/
theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  have P2nf : ∀ d n cs, satisfiesP2 d n cs → ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
    intro d n cs ⟨hn, _, hq, hl⟩
    exact OMA.S_mo_249626.nf d n 1 3 cs hn hq hl (by omega)
  have Cnf : ∀ d n cs, satisfiesConic d n cs → ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
    intro d n cs ⟨hn, _, hq, hl⟩
    exact OMA.S_mo_249626.nf d n 0 2 cs hn (by simpa using hq) hl (by omega)
  refine ⟨⟨P2nf, Cnf⟩, ⟨fun n cs h => ?_, fun n cs h => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, -, hd⟩ := P2nf 1 n cs h
    have := h.2.1 p hp; omega
  · obtain ⟨p, hp, -, hd⟩ := Cnf 1 n cs h
    have := h.2.1 p hp; omega
  · intro n cs h p hp hpn
    have h1 := h.2.1 p hp
    obtain ⟨q, hq, hqn, hqd⟩ := P2nf 2 n cs h
    have hle : p.1 * p.2 ^ 2 ≤ sumQuad cs := by
      simp only [sumQuad]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 := h.2.2.1
    by_contra hne
    have : 2 ≤ p.1 := by omega
    have : 2 * p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right _ this
    have : n ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hpn (by norm_num)
    omega
  · intro n cs h
    obtain ⟨p, hp, hpn, -⟩ := P2nf 2 n cs h
    have hmem : p ∈ cs.filter (fun p => decide (n < p.2)) := List.mem_filter.mpr ⟨hp, by simpa⟩
    have hsub : ((cs.filter (fun p => decide (n < p.2))).map (fun p => p.1 * p.2 ^ 2)).sum ≤
        sumQuad cs := by
      simp only [sumQuad]
      exact (List.Sublist.map _ List.filter_sublist).sum_le_sum (fun _ _ => Nat.zero_le _)
    have h2 := h.2.2.1
    rcases hF : cs.filter (fun p => decide (n < p.2)) with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hF] at hmem; simp at hmem
    · simp [hF]
    · exfalso
      rw [hF] at hsub
      have ha : a ∈ cs.filter (fun p => decide (n < p.2)) := by rw [hF]; simp
      have hb : b ∈ cs.filter (fun p => decide (n < p.2)) := by rw [hF]; simp
      obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
      obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
      simp only [decide_eq_true_eq] at ha2 hb2
      have hva := h.2.1 a ha1
      have hvb := h.2.1 b hb1
      simp only [List.map_cons, List.sum_cons] at hsub
      have e1 : (n + 1) ^ 2 ≤ a.1 * a.2 ^ 2 := by
        calc (n + 1) ^ 2 ≤ a.2 ^ 2 := Nat.pow_le_pow_left ha2 2
          _ ≤ a.1 * a.2 ^ 2 := Nat.le_mul_of_pos_left _ hva
      have e2 : (n + 1) ^ 2 ≤ b.1 * b.2 ^ 2 := by
        calc (n + 1) ^ 2 ≤ b.2 ^ 2 := Nat.pow_le_pow_left hb2 2
          _ ≤ b.1 * b.2 ^ 2 := Nat.le_mul_of_pos_left _ hvb
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
  · intro n ν
    simp only [bertini2]
    refine ⟨by ext <;> simp <;> ring, by ring, by ring⟩
  · intro isMobile hM n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      obtain ⟨p, hp, hpn, hpd⟩ := P2nf 2 n cs hs
      have h1 := hs.2.1 p hp
      obtain ⟨d₀, ν⟩ := p
      simp only at hpn hpd h1
      obtain rfl : d₀ = 1 := by omega
      obtain ⟨h3, hm'⟩ := hM n cs hm hs ν hp hpn
      obtain ⟨hn, hv, hq, hl⟩ := hs
      apply ih (3 * n - 2 * ν) (by omega) _ hm'
      refine ⟨by omega, OMA.S_mo_249626.replace_valid 1 ν _ le_rfl cs hv, ?_, ?_⟩
      · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2 ^ 2) 1 ν (4 * n - 3 * ν) cs hp
        simp only [sumQuad] at hq ⊢
        zify [show 2 * ν ≤ 3 * n by omega, show 3 * ν ≤ 4 * n by omega] at e hq ⊢
        push_cast at e
        linear_combination e + hq
      · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2) 1 ν (4 * n - 3 * ν) cs hp
        simp only [sumLinear] at hl ⊢
        zify [show 2 * ν ≤ 3 * n by omega, show 3 * ν ≤ 4 * n by omega] at e hl ⊢
        push_cast at e
        linear_combination e + hl
  · intro n cs h p hp hpn
    obtain ⟨q, -, -, -⟩ := P2nf 3 n cs h
    have h1 := h.2.1 p hp
    have hle : p.1 * p.2 ^ 2 ≤ sumQuad cs := by
      simp only [sumQuad]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 := h.2.2.1
    by_contra hne
    have : 3 ≤ p.1 := by omega
    have : 3 * p.2 ^ 2 ≤ p.1 * p.2 ^ 2 := Nat.mul_le_mul_right _ this
    have : n ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hpn (by norm_num)
    omega
  · intro n ν
    simp only [geiser3]
    refine ⟨by ext <;> simp <;> ring, by ring, by ring⟩
  · intro n ν
    simp only [bertini3]
    refine ⟨by ext <;> simp <;> ring, by ring, by ring⟩
  · intro isMobile hM n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      obtain ⟨p, hp, hpn, hpd⟩ := P2nf 3 n cs hs
      have h1 := hs.2.1 p hp
      obtain ⟨d₀, ν⟩ := p
      simp only at hpn hpd h1
      obtain ⟨hG, hB⟩ := hM n cs hm hs
      rcases (show d₀ = 1 ∨ d₀ = 2 by omega) with rfl | rfl
      · obtain ⟨h3, hm'⟩ := hG ν hp hpn
        obtain ⟨hn, hv, hq, hl⟩ := hs
        apply ih (2 * n - ν) (by omega) _ hm'
        refine ⟨by omega, OMA.S_mo_249626.replace_valid 1 ν _ le_rfl cs hv, ?_, ?_⟩
        · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2 ^ 2) 1 ν (3 * n - 2 * ν) cs hp
          simp only [sumQuad] at hq ⊢
          zify [show ν ≤ 2 * n by omega, show 2 * ν ≤ 3 * n by omega] at e hq ⊢
          push_cast at e
          linear_combination e + hq
        · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2) 1 ν (3 * n - 2 * ν) cs hp
          simp only [sumLinear] at hl ⊢
          zify [show ν ≤ 2 * n by omega, show 2 * ν ≤ 3 * n by omega] at e hl ⊢
          push_cast at e
          linear_combination e + hl
      · obtain ⟨h3, hm'⟩ := hB ν hp hpn
        obtain ⟨hn, hv, hq, hl⟩ := hs
        apply ih (5 * n - 4 * ν) (by omega) _ hm'
        refine ⟨by omega, OMA.S_mo_249626.replace_valid 2 ν _ (by norm_num) cs hv, ?_, ?_⟩
        · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2 ^ 2) 2 ν (6 * n - 5 * ν) cs hp
          simp only [sumQuad] at hq ⊢
          zify [show 4 * ν ≤ 5 * n by omega, show 5 * ν ≤ 6 * n by omega] at e hq ⊢
          push_cast at e
          linear_combination e + hq
        · have e := OMA.S_mo_249626.replace_sum (fun p => p.1 * p.2) 2 ν (6 * n - 5 * ν) cs hp
          simp only [sumLinear] at hl ⊢
          zify [show 4 * ν ≤ 5 * n by omega, show 5 * ν ≤ 6 * n by omega] at e hl ⊢
          push_cast at e
          linear_combination e + hl
  · refine ⟨⟨le_rfl, fun p hp => ?_, by decide, by decide⟩,
      ⟨by norm_num, fun p hp => ?_, by decide, by decide⟩,
      by decide, by decide, by decide, fun r k => ?_, fun v w => ?_, ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp; exact le_rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact le_rfl
    · simp only [OMA.S_mo_249626.dpPair_eq, dpExceptional, dpCanonical]
      simp
    · simp only [OMA.S_mo_249626.dpPair_eq, dpBlowUp67, dpExceptional]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp
      · rw [Fin.sum_univ_castSucc]
        simp [Fin.ext_iff]
        exact Finset.sum_eq_zero fun x _ => if_neg (by have := x.isLt; omega)
    · simp only [dpBlowUp67, dpCanonical, dpExceptional, Prod.mk.injEq, true_and]
      funext i
      fin_cases i <;> rfl
