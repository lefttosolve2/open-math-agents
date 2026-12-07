import OMAReductions.R_oeis_a250844_R1_H1_R1

namespace A250844ShortGapSieve

open OMA.S_oeis_a250844

private def category (x : ℕ) : Fin 3 :=
  if x = 1 then 0 else if x % 2 = 0 then 1 else 2

private def exponentResidue (c : Fin 3) (r : ℕ) : Prop :=
  if c = 0 then r = 1 else r % 2 = (if c = 1 then 0 else 1)

private instance exponentResidueDecidable (c : Fin 3) (r : ℕ) : Decidable (exponentResidue c r) := by
  unfold exponentResidue
  split <;> infer_instance

private theorem exponent_residue (x : ℕ) : exponentResidue (category x) (x%6) := by
  by_cases h : x = 1
  · subst x
    decide
  · by_cases h0 : x % 2 = 0
    · simp [category, h, h0, exponentResidue, show x % 6 % 2 = 0 by omega]
    · simp [category, h, h0, exponentResidue, show x % 6 % 2 = 1 by omega]

private theorem reduce_power {m : ℕ} (period : 7^6 ≡ 1 [MOD m]) (x : ℕ) :
    7^x ≡ 7^(x%6) [MOD m] := by
  have expand : 7^x = (7^6)^(x/6)*7^(x%6) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg (fun j : ℕ => 7^j) (by omega)
  rw [expand]
  simpa only [one_pow, one_mul] using (period.pow (x/6)).mul (Nat.ModEq.refl _)

private def residues16 (c : Fin 3) : List ℕ :=
  if c = 1 then [1] else [7]

private def residues49 (c : Fin 3) : List ℕ :=
  if c = 0 then [6, 8, 25, 26, 37, 38] else [1, 18, 19, 30, 31, 48]

private def residues43 (c : Fin 3) : List ℕ :=
  if c = 0 then [1, 6, 7, 8, 13, 14]
  else if c = 1 then [1, 2, 5, 6, 7, 8, 12, 13, 29, 30, 35, 36, 37, 38, 42]
  else [1, 5, 6, 7, 8, 13, 14, 30, 31, 35, 36, 37, 38, 41, 42]

private theorem certificate16 : ∀ (c : Fin 3) (r : Fin 6), exponentResidue c r.val →
    7^r.val % 16 ∈ residues16 c := by decide +kernel

private theorem certificate49 : ∀ (c : Fin 3) (r : Fin 49), r.val % 7 ≠ 0 →
    ((if c = 0 then 7 else 0) + r.val^7) % 49 ∈ residues49 c := by decide +kernel

private theorem certificate43 : ∀ (c : Fin 3) (r : Fin 6) (s : Fin 43),
    exponentResidue c r.val → (7^r.val+s.val^7)%43 ≠ 0 →
    (7^r.val+s.val^7)%43 ∈ residues43 c := by decide +kernel

private theorem prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (hl : q < p) :
    p % q ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega

private theorem residue_exists (p : ℕ) (h : IsTerm p) :
    ∃ c : Fin 3, p % 16 ∈ residues16 c ∧ p % 49 ∈ residues49 c ∧ p % 43 ∈ residues43 c := by
  obtain ⟨hp,x,y,hx,hy,rfl⟩ := h
  let c := category x
  let r : Fin 6 := ⟨x%6, Nat.mod_lt _ (by decide)⟩
  have hr : exponentResidue c r.val := exponent_residue x
  have hx7 : 7 ≤ 7^x := by simpa using Nat.pow_le_pow_right (by decide : 0 < 7) hx
  have hp2 := hp.odd_of_ne_two (by omega)
  have hpow2 : Odd (7^x) := (show Odd (7:ℕ) from by decide).pow
  have hy2 : 2 ∣ y := by
    apply Nat.dvd_of_mod_eq_zero
    have h := Nat.odd_iff.mp hp2
    have h' := Nat.odd_iff.mp hpow2
    have hy' : y^7 % 2 = y%2 := by
      rw [Nat.pow_mod y 7 2]
      have hb : ∀ i : Fin 2, i.val^7%2 = i.val := by decide
      exact hb ⟨y%2,Nat.mod_lt _ (by decide)⟩
    omega
  have hy16 : y^7 ≡ 0 [MOD 16] := by
    obtain ⟨k, rfl⟩ := hy2
    rw [Nat.modEq_zero_iff_dvd, mul_pow]
    exact dvd_mul_of_dvd_left (by decide : 16 ∣ 2^7) _
  have hy128 : 128 ≤ y^7 := by
    change 2^7 ≤ y^7
    exact Nat.pow_le_pow_left (Nat.le_of_dvd hy hy2) 7
  have hxmod7 : 7 ∣ 7^x := by simpa using Nat.pow_dvd_pow 7 hx
  have hy7 : y % 7 ≠ 0 := by
    intro h
    exact prime_mod_ne_zero hp (by decide : 1 < 7) (by omega)
      ((Nat.dvd_iff_mod_eq_zero).mp (Nat.dvd_add hxmod7 (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide))))
  have hx49 : 7^x ≡ (if c = 0 then 7 else 0) [MOD 49] := by
    by_cases h : x=1
    · subst x
      decide
    · have h' : c ≠ 0 := by
        unfold c category
        simp [h]
        split_ifs <;> decide
      rw [if_neg h', Nat.modEq_zero_iff_dvd]
      exact Nat.pow_dvd_pow 7 (show 2 ≤ x by omega)
  have hy49mod7 : (y%49)%7 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd y (by decide : 7 ∣ 49)]
  have h16 : (7^x + y^7)%16 = 7^r.val%16 := by
    change 7^x + y^7 ≡ 7^(x%6) [MOD 16]
    simpa only [add_zero] using (reduce_power (m := 16) (by decide) x).add hy16
  have hy49 : y^7 ≡ (y%49)^7 [MOD 49] := Nat.pow_mod y 7 49
  have h49 : (7^x + y^7)%49 = ((if c = 0 then 7 else 0)+(y%49)^7)%49 := hx49.add hy49
  have hy43 : y^7 ≡ (y%43)^7 [MOD 43] := Nat.pow_mod y 7 43
  have h43 : (7^x+y^7)%43 = (7^r.val+(y%43)^7)%43 :=
    (reduce_power (m := 43) (by decide) x).add hy43
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [h16]
    exact certificate16 c r hr
  · rw [h49]
    exact certificate49 c ⟨y%49, Nat.mod_lt _ (by decide)⟩ hy49mod7
  · rw [h43]
    apply certificate43 c r ⟨y%43, Nat.mod_lt _ (by decide)⟩ hr
    rw [← h43]
    exact prime_mod_ne_zero hp (by decide) (by omega)

private def feasible (m : ℕ) (mask : Fin 3 → List ℕ) (c d : Fin 3) (g : ℕ) : Bool :=
  (List.range m).any fun r => decide (r ∈ mask c ∧ (r+g)%m ∈ mask d)

private theorem feasible_of_mem {m p q g : ℕ} {mask : Fin 3 → List ℕ} {c d : Fin 3}
    (hm : 0 < m) (hp : p%m ∈ mask c) (hq : q%m ∈ mask d) (h : q = p+g) :
    feasible m mask c d g = true := by
  apply List.any_eq_true.mpr
  refine ⟨p%m, List.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  apply decide_eq_true
  refine ⟨hp, ?_⟩
  have he : (p%m+g)%m = (p+g)%m := by
    conv_rhs => rw [Nat.add_mod p g m]
    conv_lhs => rw [Nat.add_mod (p%m) g m, Nat.mod_mod]
  rwa [he, ← h]

private theorem gap_table : ∀ (c d : Fin 3) (g : Fin 42), 0 < g.val →
    feasible 16 residues16 c d g.val = true → feasible 49 residues49 c d g.val = true →
    feasible 43 residues43 c d g.val = true → g.val = 6 ∨ g.val = 32 ∨ g.val = 38 := by
  decide +kernel

theorem solution : OMA.R_oeis_a250844_R1_H1_R1.H1 := by
  intro p q g hp hq hg h42 h
  obtain ⟨c,hc16,hc49,hc43⟩ := residue_exists p hp
  obtain ⟨d,hd16,hd49,hd43⟩ := residue_exists q hq
  exact gap_table c d ⟨g,h42⟩ hg
    (feasible_of_mem (by decide) hc16 hd16 h)
    (feasible_of_mem (by decide) hc49 hd49 h)
    (feasible_of_mem (by decide) hc43 hd43 h)

end A250844ShortGapSieve

theorem OMA.solution : OMA.R_oeis_a250844_R1_H1_R1.H1 :=
  A250844ShortGapSieve.solution
