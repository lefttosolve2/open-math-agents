import OMAStatements.S_oeis_a331548

open OMA.S_oeis_a331548

private theorem raise (r : ℕ) (hr : 1 ≤ r) (u v : ℤ)
    (h : u ≡ v [ZMOD 15^r]) : u^45 ≡ v^45 [ZMOD 15^(r+1)] := by
  let P := (u^2+u*v+v^2) * (u^6+u^3*v^3+v^6) *
    (u^36+u^27*v^9+u^18*v^18+u^9*v^27+v^36)
  have hm : u ≡ v [ZMOD 15] :=
    Int.ModEq.of_dvd (by simpa using pow_dvd_pow (15:ℤ) hr) h
  have hz : (u : ZMod 15) = (v : ZMod 15) :=
    (ZMod.intCast_eq_intCast_iff u v 15).2 hm
  have hP : (15:ℤ) ∣ P := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd P 15).mp
    dsimp [P]
    push_cast
    rw [hz]
    calc
      _ = (45 : ZMod 15) * (v : ZMod 15)^44 := by ring
      _ = 0 := by rw [show (45:ZMod 15) = 0 by decide +kernel, zero_mul]
  apply Int.modEq_iff_dvd.mpr
  rw [show v^45-u^45=(v-u)*P by dsimp [P]; ring, pow_succ]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp h) hP

private def seq (a : ℤ) : ℕ → ℤ
  | 0 => a
  | r+1 => (seq a r)^45

private theorem stable (a : ℤ) (ha : a ≡ a^45 [ZMOD 15]) (r : ℕ) :
    seq a r ≡ seq a (r+1) [ZMOD 15^(r+1)] := by
  induction r with
  | zero => simpa [seq] using ha
  | succ r ih => exact raise (r+1) (by omega) _ _ ih

private theorem root (a : ℤ) (ha : a ≡ a^5 [ZMOD 15]) (r : ℕ) :
    seq a r ≡ (seq a r)^5 [ZMOD 15^(r+1)] := by
  induction r with
  | zero => simpa [seq] using ha
  | succ r ih =>
      simpa only [seq, ← pow_mul, show 5*45=45*5 by decide] using
        raise (r+1) (by omega) _ _ ih

private def lift (a : ℤ) (ha : a ≡ a^45 [ZMOD 15]) : adicIntegers 15 :=
  ⟨fun r => (seq a r : ZMod (15^r)), by
    intro r s hrs
    change reduction 15 hrs (seq a s : ZMod (15^s)) = (seq a r : ZMod (15^r))
    rw [map_intCast]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    push_cast
    induction s, hrs using Nat.le_induction with
    | base => exact Int.ModEq.refl _
    | succ s hrs ih =>
      exact (Int.ModEq.of_dvd (pow_dvd_pow 15 (show r ≤ s+1 by omega))
        (stable a ha s)).symm.trans ih⟩

private theorem qualifies (a : ℤ) (hs : a ≡ a^45 [ZMOD 15]) (hr : a ≡ a^5 [ZMOD 15])
    (h₂ : (a : ZMod 15)^2 ≠ (a : ZMod 15))
    (h₃ : (a : ZMod 15)^3 ≠ (a : ZMod 15))
    (h₄ : (a : ZMod 15)^4 ≠ (a : ZMod 15)) : Qualifies (lift a hs) := by
  have ha : ((lift a hs).val 1 : ZMod 15) = a :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr hs.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    funext r
    change ((seq a r : ZMod (15^r))^5) = (seq a r : ZMod (15^r))
    rw [← Int.cast_pow]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    push_cast
    exact Int.ModEq.of_dvd (pow_dvd_pow 15 (show r ≤ r+1 by omega)) (root a hr r).symm
  all_goals
    intro he
    have hc := congrArg (fun (x : adicIntegers 15) => (x.val 1 : ZMod 15)) he
    change ((lift a hs).val 1 : ZMod 15)^_ = (lift a hs).val 1 at hc
    rw [ha] at hc
    first | exact h₂ hc | exact h₃ hc | exact h₄ hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331548.main) := by
  intro h
  have hs : (3:ℤ) ≡ 3^45 [ZMOD 15] := by decide +kernel
  have ht : (8:ℤ) ≡ 8^45 [ZMOD 15] := by decide +kernel
  let x : {x : adicIntegers 15 // Qualifies x} :=
    ⟨lift 3 hs, qualifies 3 hs (by decide +kernel) (by decide) (by decide) (by decide)⟩
  let y : {x : adicIntegers 15 // Qualifies x} :=
    ⟨lift 8 ht, qualifies 8 ht (by decide +kernel) (by decide) (by decide) (by decide)⟩
  have hc : ENat.card (Quotient (signSetoid 15)) ≤ 1 := by
    rw [(h 15 (by decide)).2, show primeCount 15 = 1 by decide +kernel]
    simp
  haveI := (ENat.card_le_one_iff_subsingleton _).mp hc
  have he : (⟦x⟧ : Quotient (signSetoid 15)) = ⟦y⟧ := Subsingleton.elim _ _
  have hne : (signSetoid 15).r x y := Quotient.eq.mp he
  change x.val = y.val ∨ x.val = -y.val at hne
  rcases hne with hxy | hxy
  · have hy := congrArg (fun (z : adicIntegers 15) => (z.val 1 : ZMod 15)) hxy
    change ((3:ℤ)^45 : ZMod 15) = ((8:ℤ)^45 : ZMod 15) at hy
    exact (by decide +kernel :
      ((3:ℤ)^45 : ZMod 15) ≠ ((8:ℤ)^45 : ZMod 15)) hy
  · have hy := congrArg (fun (z : adicIntegers 15) => (z.val 1 : ZMod 15)) hxy
    change ((3:ℤ)^45 : ZMod 15) = -((8:ℤ)^45 : ZMod 15) at hy
    exact (by decide +kernel :
      ((3:ℤ)^45 : ZMod 15) ≠ -((8:ℤ)^45 : ZMod 15)) hy