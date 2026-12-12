import OMAStatements.S_mo_249626
import Mathlib

/-!
Noether-Fano: if every multiplicity were at most n, the quadratic sum would be at most
n times the linear sum, contradicting the two equations; a centre with multiplicity
above n has degree below d because its contribution is bounded by the linear sum.
Uniqueness in degree 2 bounds (n+1) times the number of large centres by the linear sum.
The descent statements follow by strong induction on n: replacing one centre changes
the two sums in the way prescribed by the involution, so the equations are preserved
while n strictly decreases.  The lattice statements are finite sums over Fin r.
-/

open OMA.S_mo_249626 in
theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  have hLc : ∀ (p : ℕ × ℕ) (cs : List (ℕ × ℕ)),
      sumLinear (p :: cs) = p.1 * p.2 + sumLinear cs := fun _ _ => rfl
  have hQc : ∀ (p : ℕ × ℕ) (cs : List (ℕ × ℕ)),
      sumQuad (p :: cs) = p.1 * p.2 ^ 2 + sumQuad cs := fun _ _ => rfl
  have hR_cons : ∀ (d₀ ν₀ ν₁ : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)),
      replaceFirst d₀ ν₀ ν₁ (p :: ps) =
        if p = (d₀, ν₀) then (d₀, ν₁) :: ps else p :: replaceFirst d₀ ν₀ ν₁ ps :=
    fun _ _ _ _ _ => rfl
  have A : ∀ (n : ℕ) (cs : List (ℕ × ℕ)), (∀ p ∈ cs, p.2 ≤ n) →
      sumQuad cs ≤ n * sumLinear cs := by
    intro n cs
    induction cs with
    | nil =>
      intro _
      exact Nat.zero_le _
    | cons p cs ih =>
      intro h
      have h1 := h p (List.mem_cons.mpr (Or.inl rfl))
      have h2 := ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))
      have h3 : p.1 * p.2 ^ 2 ≤ n * (p.1 * p.2) := by
        calc p.1 * p.2 ^ 2 = (p.1 * p.2) * p.2 := by ring
          _ ≤ (p.1 * p.2) * n := Nat.mul_le_mul_left _ h1
          _ = n * (p.1 * p.2) := by ring
      rw [hQc, hLc, mul_add]
      exact Nat.add_le_add h3 h2
  have B : ∀ (cs : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ cs → p.1 * p.2 ≤ sumLinear cs := by
    intro cs p
    induction cs with
    | nil =>
      intro h
      cases h
    | cons q cs ih =>
      intro hp
      rw [hLc]
      rcases List.mem_cons.mp hp with h | h
      · rw [h]
        exact Nat.le_add_right _ _
      · exact le_trans (ih h) (Nat.le_add_left _ _)
  have MS : ∀ (d n k : ℕ) (cs : List (ℕ × ℕ)) (p : ℕ × ℕ), 0 < k →
      sumLinear cs + k = d * n → p ∈ cs → n < p.2 → p.1 < d := by
    intro d n k cs p hk hl hp hlt
    by_contra hge
    have h1 := B cs p hp
    have h2 : d * n ≤ p.1 * p.2 := Nat.mul_le_mul (not_lt.mp hge) hlt.le
    omega
  have NF : ∀ (d n j k : ℕ) (cs : List (ℕ × ℕ)), 1 ≤ n → j < k →
      sumQuad cs + j = d * n ^ 2 → sumLinear cs + k = d * n →
      ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
    intro d n j k cs hn hjk hq hl
    by_contra hcon
    have hall : ∀ p ∈ cs, p.2 ≤ n := by
      intro p hp
      by_contra hlt
      exact hcon ⟨p, hp, not_le.mp hlt, MS d n k cs p (by omega) hl hp (not_le.mp hlt)⟩
    have hA := A n cs hall
    have e : d * n ^ 2 = n * sumLinear cs + k * n := by
      have e' : d * n ^ 2 = n * (d * n) := by ring
      rw [e', ← hl]
      ring
    have hk : k ≤ k * n := Nat.le_mul_of_pos_right k hn
    omega
  have C : ∀ (n : ℕ) (cs : List (ℕ × ℕ)), validCenters cs →
      (n + 1) * (cs.filter (fun p => decide (n < p.2))).length ≤ sumLinear cs := by
    intro n cs
    induction cs with
    | nil =>
      intro _
      exact le_of_eq rfl
    | cons p cs ih =>
      intro hv
      have ih' := ih (fun q hq => hv q (List.mem_cons.mpr (Or.inr hq)))
      have hp1 := hv p (List.mem_cons.mpr (Or.inl rfl))
      rw [hLc]
      by_cases hp : n < p.2
      · have e : List.filter (fun q : ℕ × ℕ => decide (n < q.2)) (p :: cs) =
            p :: List.filter (fun q : ℕ × ℕ => decide (n < q.2)) cs :=
          List.filter_cons_of_pos (decide_eq_true hp)
        rw [e, List.length_cons, Nat.mul_add_one]
        have h1 : 1 * (n + 1) ≤ p.1 * p.2 := Nat.mul_le_mul hp1 hp
        omega
      · have e : List.filter (fun q : ℕ × ℕ => decide (n < q.2)) (p :: cs) =
            List.filter (fun q : ℕ × ℕ => decide (n < q.2)) cs :=
          List.filter_cons_of_neg (fun h => hp (of_decide_eq_true h))
        rw [e]
        omega
  have RL : ∀ (d₀ ν₀ ν₁ : ℕ) (cs : List (ℕ × ℕ)), (d₀, ν₀) ∈ cs →
      sumLinear (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ = sumLinear cs + d₀ * ν₁ := by
    intro d₀ ν₀ ν₁ cs
    induction cs with
    | nil =>
      intro h
      cases h
    | cons p ps ih =>
      intro h
      rw [hR_cons]
      by_cases hp : p = (d₀, ν₀)
      · rw [if_pos hp]
        subst hp
        change d₀ * ν₁ + sumLinear ps + d₀ * ν₀ = d₀ * ν₀ + sumLinear ps + d₀ * ν₁
        omega
      · rw [if_neg hp]
        have hm : (d₀, ν₀) ∈ ps := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hp
          · exact h'
        have ih' := ih hm
        change p.1 * p.2 + sumLinear (replaceFirst d₀ ν₀ ν₁ ps) + d₀ * ν₀ =
          p.1 * p.2 + sumLinear ps + d₀ * ν₁
        omega
  have RQ : ∀ (d₀ ν₀ ν₁ : ℕ) (cs : List (ℕ × ℕ)), (d₀, ν₀) ∈ cs →
      sumQuad (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ ^ 2 = sumQuad cs + d₀ * ν₁ ^ 2 := by
    intro d₀ ν₀ ν₁ cs
    induction cs with
    | nil =>
      intro h
      cases h
    | cons p ps ih =>
      intro h
      rw [hR_cons]
      by_cases hp : p = (d₀, ν₀)
      · rw [if_pos hp]
        subst hp
        change d₀ * ν₁ ^ 2 + sumQuad ps + d₀ * ν₀ ^ 2 = d₀ * ν₀ ^ 2 + sumQuad ps + d₀ * ν₁ ^ 2
        omega
      · rw [if_neg hp]
        have hm : (d₀, ν₀) ∈ ps := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hp
          · exact h'
        have ih' := ih hm
        change p.1 * p.2 ^ 2 + sumQuad (replaceFirst d₀ ν₀ ν₁ ps) + d₀ * ν₀ ^ 2 =
          p.1 * p.2 ^ 2 + sumQuad ps + d₀ * ν₁ ^ 2
        omega
  have RV : ∀ (d₀ ν₀ ν₁ : ℕ) (cs : List (ℕ × ℕ)), 1 ≤ d₀ → validCenters cs →
      validCenters (replaceFirst d₀ ν₀ ν₁ cs) := by
    intro d₀ ν₀ ν₁ cs
    induction cs with
    | nil =>
      intro _ hv
      exact hv
    | cons p ps ih =>
      intro hd hv
      rw [hR_cons]
      by_cases hp : p = (d₀, ν₀)
      · rw [if_pos hp]
        intro q hq
        rcases List.mem_cons.mp hq with h' | h'
        · rw [h']
          exact hd
        · exact hv q (List.mem_cons.mpr (Or.inr h'))
      · rw [if_neg hp]
        intro q hq
        rcases List.mem_cons.mp hq with h' | h'
        · exact hv q (List.mem_cons.mpr (Or.inl h'))
        · exact ih hd (fun r hr => hv r (List.mem_cons.mpr (Or.inr hr))) q h'
  have STEP : ∀ (d d₀ n ν n' ν' : ℕ) (cs : List (ℕ × ℕ)), satisfiesP2 d n cs →
      (d₀, ν) ∈ cs → 1 ≤ n' → d * n ^ 2 + d₀ * ν' ^ 2 = d * n' ^ 2 + d₀ * ν ^ 2 →
      d * n + d₀ * ν' = d * n' + d₀ * ν → satisfiesP2 d n' (replaceFirst d₀ ν ν' cs) := by
    intro d d₀ n ν n' ν' cs hs hmem hn' E1 E2
    obtain ⟨_, hv, hq, hl⟩ := hs
    have r1 := RL d₀ ν ν' cs hmem
    have r2 := RQ d₀ ν ν' cs hmem
    exact ⟨hn', RV d₀ ν ν' cs (hv _ hmem) hv, by omega, by omega⟩
  have F : ∀ (r : ℕ) (f : Fin r → ℤ),
      (List.finRange r).foldl (fun acc i => acc + f i) 0 = ∑ i, f i := by
    intro r f
    have gen : ∀ (l : List (Fin r)) (z : ℤ),
        l.foldl (fun acc i => acc + f i) z = z + (l.map f).sum := by
      intro l
      induction l with
      | nil =>
        intro z
        rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      | cons a l ih =>
        intro z
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        ring
    rw [gen, zero_add, Fin.sum_univ_def]
  have hdp : ∀ (r : ℕ) (v w : ℤ × (Fin r → ℤ)),
      dpPair v w = v.1 * w.1 - ∑ i, v.2 i * w.2 i := by
    intro r v w
    change v.1 * w.1 - (List.finRange r).foldl (fun acc i => acc + v.2 i * w.2 i) 0 =
      v.1 * w.1 - ∑ i, v.2 i * w.2 i
    rw [F r (fun i => v.2 i * w.2 i)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d n cs hs
    obtain ⟨hn, _, hq, hl⟩ := hs
    exact NF d n 1 3 cs hn (by norm_num) hq hl
  · intro d n cs hs
    obtain ⟨hn, _, hq, hl⟩ := hs
    exact NF d n 0 2 cs hn (by norm_num) hq hl
  · intro n cs hs
    obtain ⟨hn, hv, hq, hl⟩ := hs
    obtain ⟨p, hp, _, hpd⟩ := NF 1 n 1 3 cs hn (by norm_num) hq hl
    have h1 := hv p hp
    omega
  · intro n cs hs
    obtain ⟨hn, hv, hq, hl⟩ := hs
    obtain ⟨p, hp, _, hpd⟩ := NF 1 n 0 2 cs hn (by norm_num) hq hl
    have h1 := hv p hp
    omega
  · intro n cs hs p hp hlt
    obtain ⟨_, hv, _, hl⟩ := hs
    have h1 := hv p hp
    have h2 := MS 2 n 3 cs p (by norm_num) hl hp hlt
    omega
  · intro n cs hs
    obtain ⟨hn, hv, hq, hl⟩ := hs
    obtain ⟨p, hp, hlt, _⟩ := NF 2 n 1 3 cs hn (by norm_num) hq hl
    have h1 : 0 < (cs.filter (fun p => decide (n < p.2))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩)
    have h2 := C n cs hv
    by_contra hne
    have h3 : 2 ≤ (cs.filter (fun p => decide (n < p.2))).length := by omega
    have h4 := Nat.mul_le_mul_left (n + 1) h3
    omega
  · intro n ν
    refine ⟨?_, ?_, ?_⟩
    · change ((3 * (3 * n - 2 * ν) - 2 * (4 * n - 3 * ν),
        4 * (3 * n - 2 * ν) - 3 * (4 * n - 3 * ν)) : ℤ × ℤ) = (n, ν)
      rw [Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · change 2 * (3 * n - 2 * ν) ^ 2 - (4 * n - 3 * ν) ^ 2 = 2 * n ^ 2 - ν ^ 2
      ring
    · change 2 * (3 * n - 2 * ν) - (4 * n - 3 * ν) = 2 * n - ν
      ring
  · intro isMobile hstep n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      have hs' := hs
      obtain ⟨hn, hv, hq, hl⟩ := hs'
      obtain ⟨p, hp, hlt, hpd⟩ := NF 2 n 1 3 cs hn (by norm_num) hq hl
      have hp1 := hv p hp
      obtain ⟨d₀, ν⟩ := p
      have hd : d₀ = 1 := by
        have h1 : 1 ≤ d₀ := hp1
        have h2 : d₀ < 2 := hpd
        omega
      subst hd
      have hlt' : n < ν := hlt
      obtain ⟨h3, hm'⟩ := hstep n cs hm hs ν hp hlt'
      obtain ⟨a, ha⟩ : ∃ a, a + 2 * ν = 3 * n := ⟨3 * n - 2 * ν, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, b + 3 * ν = 4 * n := ⟨4 * n - 3 * ν, by omega⟩
      have ea : 3 * n - 2 * ν = a := by omega
      have eb : 4 * n - 3 * ν = b := by omega
      rw [ea, eb] at hm'
      have E1 : 2 * n ^ 2 + 1 * b ^ 2 = 2 * a ^ 2 + 1 * ν ^ 2 := by
        have h1 : (n : ℤ) = 3 * a - 2 * b := by omega
        have h2 : (ν : ℤ) = 4 * a - 3 * b := by omega
        have hZ : (2 * (n : ℤ) ^ 2 + 1 * (b : ℤ) ^ 2) = 2 * (a : ℤ) ^ 2 + 1 * (ν : ℤ) ^ 2 := by
          rw [h1, h2]
          ring
        exact_mod_cast hZ
      exact ih a (by omega) (replaceFirst 1 ν b cs) hm'
        (STEP 2 1 n ν a b cs hs hp (by omega) E1 (by omega))
  · intro n cs hs p hp hlt
    obtain ⟨_, hv, _, hl⟩ := hs
    have h1 := hv p hp
    have h2 := MS 3 n 3 cs p (by norm_num) hl hp hlt
    omega
  · intro n ν
    refine ⟨?_, ?_, ?_⟩
    · change ((2 * (2 * n - ν) - (3 * n - 2 * ν),
        3 * (2 * n - ν) - 2 * (3 * n - 2 * ν)) : ℤ × ℤ) = (n, ν)
      rw [Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · change 3 * (2 * n - ν) ^ 2 - (3 * n - 2 * ν) ^ 2 = 3 * n ^ 2 - ν ^ 2
      ring
    · change 3 * (2 * n - ν) - (3 * n - 2 * ν) = 3 * n - ν
      ring
  · intro n ν
    refine ⟨?_, ?_, ?_⟩
    · change ((5 * (5 * n - 4 * ν) - 4 * (6 * n - 5 * ν),
        6 * (5 * n - 4 * ν) - 5 * (6 * n - 5 * ν)) : ℤ × ℤ) = (n, ν)
      rw [Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · change 3 * (5 * n - 4 * ν) ^ 2 - 2 * (6 * n - 5 * ν) ^ 2 = 3 * n ^ 2 - 2 * ν ^ 2
      ring
    · change 3 * (5 * n - 4 * ν) - 2 * (6 * n - 5 * ν) = 3 * n - 2 * ν
      ring
  · intro isMobile hstep n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      have hs' := hs
      obtain ⟨hn, hv, hq, hl⟩ := hs'
      obtain ⟨p, hp, hlt, hpd⟩ := NF 3 n 1 3 cs hn (by norm_num) hq hl
      have hp1 := hv p hp
      obtain ⟨d₀, ν⟩ := p
      have hd : d₀ = 1 ∨ d₀ = 2 := by
        have h1 : 1 ≤ d₀ := hp1
        have h2 : d₀ < 3 := hpd
        omega
      have hlt' : n < ν := hlt
      obtain ⟨hG, hB⟩ := hstep n cs hm hs
      rcases hd with hd | hd
      · subst hd
        obtain ⟨h3, hm'⟩ := hG ν hp hlt'
        obtain ⟨a, ha⟩ : ∃ a, a + ν = 2 * n := ⟨2 * n - ν, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, b + 2 * ν = 3 * n := ⟨3 * n - 2 * ν, by omega⟩
        have ea : 2 * n - ν = a := by omega
        have eb : 3 * n - 2 * ν = b := by omega
        rw [ea, eb] at hm'
        have E1 : 3 * n ^ 2 + 1 * b ^ 2 = 3 * a ^ 2 + 1 * ν ^ 2 := by
          have h1 : (n : ℤ) = 2 * a - b := by omega
          have h2 : (ν : ℤ) = 3 * a - 2 * b := by omega
          have hZ : (3 * (n : ℤ) ^ 2 + 1 * (b : ℤ) ^ 2) =
              3 * (a : ℤ) ^ 2 + 1 * (ν : ℤ) ^ 2 := by
            rw [h1, h2]
            ring
          exact_mod_cast hZ
        exact ih a (by omega) (replaceFirst 1 ν b cs) hm'
          (STEP 3 1 n ν a b cs hs hp (by omega) E1 (by omega))
      · subst hd
        obtain ⟨h3, hm'⟩ := hB ν hp hlt'
        obtain ⟨a, ha⟩ : ∃ a, a + 4 * ν = 5 * n := ⟨5 * n - 4 * ν, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, b + 5 * ν = 6 * n := ⟨6 * n - 5 * ν, by omega⟩
        have ea : 5 * n - 4 * ν = a := by omega
        have eb : 6 * n - 5 * ν = b := by omega
        rw [ea, eb] at hm'
        have E1 : 3 * n ^ 2 + 2 * b ^ 2 = 3 * a ^ 2 + 2 * ν ^ 2 := by
          have h1 : (n : ℤ) = 5 * a - 4 * b := by omega
          have h2 : (ν : ℤ) = 6 * a - 5 * b := by omega
          have hZ : (3 * (n : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2) =
              3 * (a : ℤ) ^ 2 + 2 * (ν : ℤ) ^ 2 := by
            rw [h1, h2]
            ring
          exact_mod_cast hZ
        exact ih a (by omega) (replaceFirst 2 ν b cs) hm'
          (STEP 3 2 n ν a b cs hs hp (by omega) E1 (by omega))
  · unfold satisfiesP2 validCenters
    decide
  · unfold satisfiesP2 validCenters
    decide
  · rw [hdp]
    change (-3 : ℤ) * (-3) - ∑ _i : Fin 6, (1 : ℤ) * 1 = 3
    rw [Fin.sum_univ_six]
    norm_num
  · rw [hdp]
    change (-3 : ℤ) * (-3) - ∑ _i : Fin 7, (1 : ℤ) * 1 = 2
    rw [Fin.sum_univ_seven]
    norm_num
  · rw [hdp]
    change (-3 : ℤ) * (-3) - ∑ _i : Fin 8, (1 : ℤ) * 1 = 1
    rw [Fin.sum_univ_eight]
    norm_num
  · intro r k
    have hmul : ∀ i : Fin r, (if i = k then (1 : ℤ) else 0) * (if i = k then (1 : ℤ) else 0) =
        if i = k then (1 : ℤ) else 0 := by
      intro i
      by_cases h : i = k
      · rw [if_pos h, mul_one]
      · rw [if_neg h, mul_zero]
    have hsum1 : ∑ i : Fin r, (if i = k then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (1 : ℤ)), if_pos (Finset.mem_univ k)]
    constructor
    · rw [hdp]
      change (0 : ℤ) * 0 - ∑ i : Fin r,
        (if i = k then (1 : ℤ) else 0) * (if i = k then (1 : ℤ) else 0) = -1
      rw [Finset.sum_congr rfl (fun i _ => hmul i), hsum1]
      norm_num
    · rw [hdp]
      change (-3 : ℤ) * 0 - ∑ i : Fin r, (1 : ℤ) * (if i = k then (1 : ℤ) else 0) = -1
      rw [Finset.sum_congr rfl (fun i _ => one_mul _), hsum1]
      norm_num
  · intro v w
    have e1 : dpPair (dpBlowUp67 v) (dpBlowUp67 w) = v.1 * w.1 -
        (v.2 0 * w.2 0 + v.2 1 * w.2 1 + v.2 2 * w.2 2 + v.2 3 * w.2 3 + v.2 4 * w.2 4 +
          v.2 5 * w.2 5 + 0 * 0) := by
      rw [hdp, Fin.sum_univ_seven]
      rfl
    have e2 : dpPair v w = v.1 * w.1 -
        (v.2 0 * w.2 0 + v.2 1 * w.2 1 + v.2 2 * w.2 2 + v.2 3 * w.2 3 + v.2 4 * w.2 4 +
          v.2 5 * w.2 5) := by
      rw [hdp, Fin.sum_univ_six]
    have e3 : dpPair (dpBlowUp67 v) (dpExceptional (⟨6, by omega⟩ : Fin 7)) = v.1 * 0 -
        (v.2 0 * 0 + v.2 1 * 0 + v.2 2 * 0 + v.2 3 * 0 + v.2 4 * 0 + v.2 5 * 0 + 0 * 1) := by
      rw [hdp, Fin.sum_univ_seven]
      rfl
    constructor
    · rw [e1, e2]
      ring
    · rw [e3]
      ring
  · refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
