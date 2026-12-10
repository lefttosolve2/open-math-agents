import OMAReductions.R_oeis_a070931_R1

/-!
For k ≥ 121 a common zero gap forces a sixth power, by comparing prime
exponents in the cube and square identities. A checked scan excludes positive
common gaps for 121 ≤ k < 65657. The remaining hypotheses concern positive
solutions between consecutive cube and square powers, split by the parity of k.
-/

namespace OMA.R_oeis_a070931_R1_H1_R1

open OMA.S_oeis_a070931

private noncomputable def gap (e n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ z : ℤ, z ^ e - (n : ℤ) = v}

private theorem gap_candidate {e n u : ℕ} (hu : n ≤ u ^ e) :
    u ^ e - n ∈ {v : ℕ | ∃ z : ℤ, z ^ e - (n : ℤ) = v} := by
  refine ⟨(u : ℤ), ?_⟩
  simpa only [Nat.cast_pow] using (Nat.cast_sub (R := ℤ) hu).symm

private theorem bracket {e n u : ℕ} (he : 0 < e) (hn : 0 < n) (hu : n ≤ u ^ e) :
    ∃ c : ℕ, (c - 1) ^ e < n ∧ c ^ e = n + gap e n := by
  have hm : gap e n ∈ {v : ℕ | ∃ z : ℤ, z ^ e - (n : ℤ) = v} :=
    Nat.sInf_mem ⟨u ^ e - n, gap_candidate hu⟩
  obtain ⟨z, hz⟩ := hm
  have hz' : z ^ e = ((n + gap e n : ℕ) : ℤ) := by
    push_cast
    linarith
  have hc : z.natAbs ^ e = n + gap e n := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hz'
  refine ⟨z.natAbs, ?_, hc⟩
  have hcpos : 0 < z.natAbs := by
    by_contra! h
    have hz0 : z.natAbs = 0 := by omega
    simp [hz0, he.ne'] at hc
    omega
  by_contra! h
  have hb : gap e n ≤ (z.natAbs - 1) ^ e - n := Nat.sInf_le (gap_candidate h)
  have hlt : (z.natAbs - 1) ^ e < z.natAbs ^ e :=
    Nat.pow_lt_pow_left (by omega) he.ne'
  omega

private theorem sixth_of_zero {k c y : ℕ} (hk : k ≠ 0)
    (hc : c ^ 3 = k ^ 2) (hy : y ^ 2 = k ^ 3) : ∃ t : ℕ, k = t ^ 6 := by
  let f := k.factorization.mapRange (fun v => v / 6) rfl
  have hf : f ≤ k.factorization := fun p => Nat.div_le_self _ _
  let t := f.prod (· ^ ·)
  have ht : t ≠ 0 := by
    intro h
    have hd : t ∣ k := Nat.prod_pow_dvd_of_le_factorization hf
    simp [h, hk] at hd
  refine ⟨t, Nat.eq_of_factorization_eq hk (pow_ne_zero _ ht) ?_⟩
  intro p
  have hc' := congrArg (fun n : ℕ => n.factorization p) hc
  have hy' := congrArg (fun n : ℕ => n.factorization p) hy
  change (c ^ 3).factorization p = (k ^ 2).factorization p at hc'
  change (y ^ 2).factorization p = (k ^ 3).factorization p at hy'
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at hc' hy' ⊢
  change k.factorization p = 6 * (f.prod (· ^ ·)).factorization p
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hf]
  change k.factorization p = 6 * (k.factorization p / 6)
  omega

private def residue64 (n : ℕ) : Bool :=
  [0, 1, 4, 9, 16, 17, 25, 33, 36, 41, 49, 57].contains (n % 64)

private def residue63 (n : ℕ) : Bool :=
  [0, 1, 4, 7, 9, 16, 18, 22, 25, 28, 36, 37, 43, 46, 49, 58].contains (n % 63)

private theorem residue64_sq (y : ℕ) : residue64 (y ^ 2) = true := by
  have check : ∀ x : Fin 64, residue64 (x.val ^ 2) = true := by decide +kernel
  unfold residue64 at *
  rw [Nat.pow_mod]
  exact check ⟨y % 64, Nat.mod_lt _ (by decide)⟩

private theorem residue63_sq (y : ℕ) : residue63 (y ^ 2) = true := by
  have check : ∀ x : Fin 63, residue63 (x.val ^ 2) = true := by decide +kernel
  unfold residue63 at *
  rw [Nat.pow_mod]
  exact check ⟨y % 63, Nat.mod_lt _ (by decide)⟩

private def valid (k c : ℕ) : Bool :=
  let z := k ^ 3 + c ^ 3 - k ^ 2
  decide ((c - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ c ^ 3) &&
    (decide (k ^ 2 = c ^ 3) || !residue64 z || !residue63 z || decide (z.sqrt ^ 2 ≠ z))

private def advance (k c : ℕ) : ℕ := if k ^ 2 ≤ c ^ 3 then c else c + 1

private def scan (k c : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      let d := advance k c
      valid k d && scan (k + 1) d n

private def bisect (target lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | n + 1 =>
      let mid := (lo + hi) / 2
      if target ≤ mid ^ 3 then bisect target lo mid n
      else bisect target (mid + 1) hi n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock (b : ℕ) (hb : b < 64) :
    let k := 121 + b * 1024
    scan k (bisect (k ^ 2) 0 k 17) 1024 = true := by
  interval_cases b <;> decide +kernel

private theorem cube_unique {k c d : ℕ}
    (hc₁ : (c - 1) ^ 3 < k ^ 2) (hc₂ : k ^ 2 ≤ c ^ 3)
    (hd₁ : (d - 1) ^ 3 < k ^ 2) (hd₂ : k ^ 2 ≤ d ^ 3) : c = d := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hpow := Nat.pow_le_pow_left (show c ≤ d - 1 by omega) 3
    omega
  · have hpow := Nat.pow_le_pow_left (show d ≤ c - 1 by omega) 3
    omega

private theorem scan_excludes {k c n : ℕ} (h : scan k c n = true) {j d y : ℕ}
    (hj₁ : k ≤ j) (hj₂ : j < k + n) (hd₁ : (d - 1) ^ 3 < j ^ 2)
    (hd₂ : j ^ 2 < d ^ 3) (hy : y ^ 2 = j ^ 3 + d ^ 3 - j ^ 2) : False := by
  induction n generalizing k c with
  | zero => omega
  | succ n ih =>
      change (valid k (advance k c) && scan (k + 1) (advance k c) n) = true at h
      obtain ⟨hvalid, hnext⟩ := Bool.and_eq_true_iff.mp h
      by_cases hj : j = k
      · subst j
        obtain ⟨hbr, hsq⟩ := Bool.and_eq_true_iff.mp hvalid
        have hbr' : (advance k c - 1) ^ 3 < k ^ 2 ∧ k ^ 2 ≤ (advance k c) ^ 3 :=
          of_decide_eq_true hbr
        have hd : advance k c = d := cube_unique hbr'.1 hbr'.2 hd₁ hd₂.le
        change (decide (k ^ 2 = (advance k c) ^ 3) ||
          !residue64 (k ^ 3 + (advance k c) ^ 3 - k ^ 2) ||
          !residue63 (k ^ 3 + (advance k c) ^ 3 - k ^ 2) ||
          decide ((k ^ 3 + (advance k c) ^ 3 - k ^ 2).sqrt ^ 2 ≠
            k ^ 3 + (advance k c) ^ 3 - k ^ 2)) = true at hsq
        rw [hd, ← hy] at hsq
        have hroot : (y ^ 2).sqrt = y := (Nat.eq_sqrt'.mpr
          ⟨le_rfl, Nat.pow_lt_pow_left (by omega) (by decide)⟩).symm
        simp [hd₂.ne, residue64_sq, residue63_sq, hroot] at hsq
      · exact ih hnext (by omega) (by omega)

private theorem finite_exclusion {k c y : ℕ} (hk : 121 ≤ k) (hb : k < 65657)
    (hc₁ : (c - 1) ^ 3 < k ^ 2) (hc₂ : k ^ 2 < c ^ 3)
    (hy : y ^ 2 = k ^ 3 + c ^ 3 - k ^ 2) : False := by
  let b := (k - 121) / 1024
  have hblock : b < 64 := by dsimp [b]; omega
  exact scan_excludes (checkedBlock b hblock) (by dsimp [b]; omega)
    (by dsimp [b]; omega) hc₁ hc₂ hy

/-- Positive common gaps with even k beyond the verified range. -/
def H1 : Prop :=
  ∀ k c y : ℕ, 65657 ≤ k → k % 2 = 0 → (c - 1) ^ 3 < k ^ 2 → k ^ 2 < c ^ 3 →
    (y - 1) ^ 2 < k ^ 3 → y ^ 2 = k ^ 3 + c ^ 3 - k ^ 2 → False

/-- Positive common gaps with odd k beyond the verified range. -/
def H2 : Prop :=
  ∀ k c y : ℕ, 65657 ≤ k → k % 2 = 1 → (c - 1) ^ 3 < k ^ 2 → k ^ 2 < c ^ 3 →
    (y - 1) ^ 2 < k ^ 3 → y ^ 2 = k ^ 3 + c ^ 3 - k ^ 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a070931_R1.H1 := by
  intro evenCase oddCase k hk hp
  have hk0 : 0 < k := by omega
  have hcBound : k ^ 2 ≤ k ^ 3 := by
    calc
      k ^ 2 ≤ k ^ 2 * k := Nat.le_mul_of_pos_right _ hk0
      _ = k ^ 3 := (pow_succ k 2).symm
  have hyBound : k ^ 3 ≤ (k ^ 3) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (pow_pos hk0 3)
  obtain ⟨c, hc₁, hc₂⟩ := bracket (by decide : 0 < 3) (pow_pos hk0 2) hcBound
  obtain ⟨y, hy₁, hy₂⟩ := bracket (by decide : 0 < 2) (pow_pos hk0 3) hyBound
  have he : gap 3 (k ^ 2) = gap 2 (k ^ 3) := by
    simpa only [gap, Nat.cast_pow, minCube, minSquare] using hp.2
  by_cases hz : gap 3 (k ^ 2) = 0
  · exact sixth_of_zero hk0.ne' (by simpa [hz] using hc₂) (by simpa [← he, hz] using hy₂)
  · have hc : k ^ 2 < c ^ 3 := by omega
    have hy : y ^ 2 = k ^ 3 + c ^ 3 - k ^ 2 := by omega
    exfalso
    by_cases hb : k < 65657
    · exact finite_exclusion hk hb hc₁ hc hy
    · by_cases parity : k % 2 = 0
      · exact evenCase k c y (by omega) parity hc₁ hc hy₁ hy
      · exact oddCase k c y (by omega) (by omega) hc₁ hc hy₁ hy

end OMA.R_oeis_a070931_R1_H1_R1
