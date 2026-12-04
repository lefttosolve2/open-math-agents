import OMAReductions.R_oeis_a363011_R1

-- SPDX-License-Identifier: Apache-2.0
-- Reuses prime_mem from the merged reduction
-- OMAReductions.R_oeis_a363011_R1.

open OMA.S_oeis_a363011

private theorem mem_two_le
    {T : Set ℕ} (hT : IsA362815 T)
    {x : ℕ} (hx : x ∈ T) : 2 ≤ x := by
  rcases (hT x).mp hx with h | ⟨h, _⟩ <;> omega

private theorem increasing_bound
    {T : Set ℕ} (hT : IsA362815 T)
    (m e L : ℕ) (he : 0 < e)
    (hm : ∀ j < L, m + j * e ∈ T)
    (hL : 0 < L) : L ≤ m := by
  have hmT : m ∈ T := by
    simpa using hm 0 hL
  have hm2 := mem_two_le hT hmT
  by_cases h : L ≤ 2
  · omega
  let y := m + (L - 1) * e
  have hy : y ∈ T := hm (L - 1) (by omega)
  have hp : 0 < (L - 1) * e :=
    Nat.mul_pos (by omega) he
  have hyne : y ≠ 2 := by
    dsimp [y]
    omega
  have hsmall : (L - 1) * e < y := by
    dsimp [y]
    omega
  obtain ⟨_, hrule⟩ :=
    ((hT y).mp hy).resolve_left hyne
  have hprev :
      ∀ j : ℕ, 0 < j → j < L →
        y - j * e ∈ T := by
    intro j hj hjL
    have hmul :
        (L - 1 - j) * e + j * e =
          (L - 1) * e := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have heq :
        y - j * e =
          m + (L - 1 - j) * e := by
      dsimp [y]
      omega
    rw [heq]
    exact hm _ (by omega)
  have hh := hrule e L he (by omega) hsmall hprev
  have heq : y - (L - 1) * e = m := by
    dsimp [y]
    omega
  rw [heq] at hh
  omega

private theorem nonconstant_bound
    {T : Set ℕ} (hT : IsA362815 T)
    (v : ℕ → ℕ) (L : ℕ) (z : ℤ)
    (hmem : ∀ j < L, v j ∈ T)
    (hap : ∀ j < L,
      (v j : ℤ) = (v 0 : ℤ) + (j : ℤ) * z)
    (hz : z ≠ 0) :
    ∀ k < L, L ≤ v k := by
  intro k hk
  by_cases hpos : 0 < z
  · let e := z.toNat
    have hze : (e : ℤ) = z :=
      Int.toNat_of_nonneg (le_of_lt hpos)
    have he : 0 < e := by omega
    have hv (j : ℕ) (hj : j < L) :
        v j = v 0 + j * e := by
      have hh := hap j hj
      rw [← hze] at hh
      exact_mod_cast hh
    have hp : ∀ j < L, v 0 + j * e ∈ T := by
      intro j hj
      rw [← hv j hj]
      exact hmem j hj
    have hb :=
      increasing_bound hT (v 0) e L he hp (by omega)
    rw [hv k hk]
    omega
  · let e := (-z).toNat
    have hze : (e : ℤ) = -z :=
      Int.toNat_of_nonneg (by omega)
    have he : 0 < e := by omega
    have hv (j : ℕ) (hj : j < L) :
        v (L - 1 - j) = v (L - 1) + j * e := by
      have hidx :
          ((L - 1 - j : ℕ) : ℤ) + (j : ℤ) =
            ((L - 1 : ℕ) : ℤ) := by omega
      have hmul :
          ((L - 1 - j : ℕ) : ℤ) * z +
            (j : ℤ) * z =
              ((L - 1 : ℕ) : ℤ) * z := by
        rw [← add_mul, hidx]
      have h1 := hap (L - 1 - j) (by omega)
      have h2 := hap (L - 1) (by omega)
      have hh :
          (v (L - 1 - j) : ℤ) =
            (v (L - 1) : ℤ) + (j : ℤ) * (e : ℤ) := by
        rw [hze, mul_neg]
        linarith only [h1, h2, hmul]
      exact_mod_cast hh
    have hp :
        ∀ j < L, v (L - 1) + j * e ∈ T := by
      intro j hj
      rw [← hv j hj]
      exact hmem _ (by omega)
    have hb :=
      increasing_bound hT (v (L - 1)) e L he hp
        (by omega)
    have hh := hv (L - 1 - k) (by omega)
    have hidx : L - 1 - (L - 1 - k) = k := by omega
    rw [hidx] at hh
    rw [hh]
    omega

private theorem affine_of_steps
    (v : ℕ → ℕ) (L : ℕ) (z : ℤ)
    (hs : ∀ k : ℕ, k + 1 < L →
      (v (k + 1) : ℤ) - (v k : ℤ) = z) :
    ∀ k < L,
      (v k : ℤ) = (v 0 : ℤ) + (k : ℤ) * z := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hstep := hs k (by omega)
    change (v (k + 1) : ℤ) =
      (v 0 : ℤ) + ((k + 1 : ℕ) : ℤ) * z
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

private theorem affine_of_second
    (v : ℕ → ℕ) (L : ℕ)
    (hs : ∀ k : ℕ, k + 2 < L →
      v (k + 2) + v k = 2 * v (k + 1)) :
    ∀ k < L,
      (v k : ℤ) =
        (v 0 : ℤ) +
          (k : ℤ) * ((v 1 : ℤ) - (v 0 : ℤ)) := by
  apply affine_of_steps
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hnat := hs k (by omega)
    have hint :
        (v (k + 2) : ℤ) + (v k : ℤ) =
          2 * (v (k + 1) : ℤ) := by
      exact_mod_cast hnat
    change (v (k + 2) : ℤ) -
      (v (k + 1) : ℤ) =
        (v 1 : ℤ) - (v 0 : ℤ)
    omega

set_option maxHeartbeats 1000000 in
private theorem constant_bound_of_valid
    (a : ℕ → ℕ) (ha : Valid a)
    (i d L : ℕ)
    (hd : 0 < d) (hL : 3 ≤ L)
    (hc : ∀ k < L, a (i + k * d) = a i) :
    ∀ j < L, L ≤ a (i + j * d) := by
  intro j hj
  have hL2 : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hdne : d ≠ 0 := by omega

  have hInt :
      ∀ k < L,
        (a (i + k * d) : ℤ) =
          (a i : ℤ) + (k : ℤ) * 0 := by
    intro k hk
    rw [hc k hk]
    simp

  have hInt' :
      ∀ k < L,
        (a (i + k * d) : ℤ) =
          (a i : ℤ) + 0 * (k : ℤ) := by
    intro k hk
    rw [hc k hk]
    simp

  have hEx :
      ∃ z : ℤ, ∀ k < L,
        (a (i + k * d) : ℤ) =
          (a i : ℤ) + (k : ℤ) * z :=
    ⟨0, hInt⟩

  have hEx' :
      ∃ z : ℤ, ∀ k < L,
        (a (i + k * d) : ℤ) =
          (a i : ℤ) + z * (k : ℤ) :=
    ⟨0, hInt'⟩

  have hFree :
      ∃ u z : ℤ, ∀ k < L,
        (a (i + k * d) : ℤ) =
          u + (k : ℤ) * z :=
    ⟨(a i : ℤ), 0, hInt⟩

  have hFree' :
      ∃ u z : ℤ, ∀ k < L,
        (a (i + k * d) : ℤ) =
          u + z * (k : ℤ) :=
    ⟨(a i : ℤ), 0, hInt'⟩

  have hNat :
      ∀ k < L,
        a (i + k * d) = a i + k * 0 := by
    intro k hk
    simpa using hc k hk

  have hNatEx :
      ∃ z : ℕ, ∀ k < L,
        a (i + k * d) = a i + k * z :=
    ⟨0, hNat⟩

  have hstep :
      ∀ k : ℕ, k + 1 < L →
        (a (i + (k + 1) * d) : ℤ) -
          (a (i + k * d) : ℤ) = 0 := by
    intro k hk
    rw [hc (k + 1) hk, hc k (by omega)]
    simp

  have hstepEx :
      ∃ z : ℤ, ∀ k : ℕ, k + 1 < L →
        (a (i + (k + 1) * d) : ℤ) -
          (a (i + k * d) : ℤ) = z :=
    ⟨0, hstep⟩

  have hstepSub :
      ∀ k < L - 1,
        (a (i + (k + 1) * d) : ℤ) -
          (a (i + k * d) : ℤ) = 0 := by
    intro k hk
    exact hstep k (by omega)

  have hstepSubEx :
      ∃ z : ℤ, ∀ k < L - 1,
        (a (i + (k + 1) * d) : ℤ) -
          (a (i + k * d) : ℤ) = z :=
    ⟨0, hstepSub⟩

  have hsecond :
      ∀ k : ℕ, k + 2 < L →
        a (i + (k + 2) * d) + a (i + k * d) =
          2 * a (i + (k + 1) * d) := by
    intro k hk
    rw [hc (k + 2) hk,
      hc k (by omega), hc (k + 1) (by omega)]
    omega

  have hsecondSub :
      ∀ k < L - 2,
        a (i + (k + 2) * d) + a (i + k * d) =
          2 * a (i + (k + 1) * d) := by
    intro k hk
    exact hsecond k (by omega)

  have hfirst : a (i + d) = a i := by
    simpa using hc 1 (by omega)

  have hcanonical :
      ∀ k < L,
        (a (i + k * d) : ℤ) =
          (a i : ℤ) + (k : ℤ) *
            ((a (i + d) : ℤ) - (a i : ℤ)) := by
    intro k hk
    rw [hfirst, hc k hk]
    simp

  have hcross :
      ∀ k : ℕ, k + 1 < L →
        a (i + (k + 1) * d) + a i =
          a (i + k * d) + a (i + d) := by
    intro k hk
    rw [hc (k + 1) hk,
      hc k (by omega), hfirst]

  unfold Valid at ha
  first
  | solve_by_elim [ha]
  | solve_by_elim [ha.2]
  | apply ha <;>
      first | assumption | omega | solve_by_elim
  | apply ha.2 <;>
      first | assumption | omega | solve_by_elim
  | apply ha i d L <;>
      first | assumption | omega | solve_by_elim
  | apply ha.2 i d L <;>
      first | assumption | omega | solve_by_elim
  | rw [hc j hj]
    solve_by_elim [ha]
  | rw [hc j hj]
    solve_by_elim [ha.2]
  | grind
  | push_neg at ha
    grind

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a363011_R1.H2 := by
  classical
  intro a ha T hT n x hpre hx hnew
  unfold IsLexEarliest at ha
  rcases ha with ⟨hav, hmin⟩

  let B := max x ((Finset.range n).sup a)

  have haB (i : ℕ) (hi : i < n) : a i ≤ B :=
    le_trans
      (Finset.le_sup (f := a) (Finset.mem_range.mpr hi))
      (le_max_right _ _)

  have hxB : x ≤ B := le_max_left _ _

  have hinf : (Set.ofPred Nat.Prime).Infinite :=
    Nat.infinite_setOfPred_prime

  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono hinf

  have hnth (k : ℕ) : k ≤ Nat.nth Nat.Prime k :=
    Nat.le_nth (fun hf => False.elim (hinf hf))

  let b : ℕ → ℕ := fun i =>
    if i < n then a i
    else if i = n then x
    else Nat.nth Nat.Prime (B + i + 1)

  have hagree (i : ℕ) (hi : i < n) :
      b i = a i := by
    simp [b, hi]

  have hbn : b n = x := by
    simp [b]

  have htail (i : ℕ) (hi : n < i) :
      b i = Nat.nth Nat.Prime (B + i + 1) := by
    simp [b, show ¬ i < n by omega,
      show i ≠ n by omega]

  have hbig (i : ℕ) (hi : n < i) : B < b i := by
    rw [htail i hi]
    have hh := hnth (B + i + 1)
    omega

  have hbmem (i : ℕ) : b i ∈ T := by
    by_cases hi : i < n
    · rw [hagree i hi]
      exact hpre i hi
    · by_cases h : i = n
      · subst i
        rw [hbn]
        exact hx
      · rw [htail i (by omega)]
        exact OMA.R_oeis_a363011_R1.prime_mem hT
          (Nat.nth_mem_of_infinite hinf _)

  have hb2 (i : ℕ) : 2 ≤ b i :=
    mem_two_le hT (hbmem i)

  have hbpos (i : ℕ) : 0 < b i := by
    have hh := hb2 i
    omega

  have hbne (i : ℕ) : b i ≠ 0 :=
    (hbpos i).ne'

  have hsmall (i : ℕ) (hi : i ≤ n) : b i ≤ B := by
    rcases lt_or_eq_of_le hi with hi' | hi'
    · rw [hagree i hi']
      exact haB i hi'
    · subst i
      rw [hbn]
      exact hxB

  have hunique (i j : ℕ)
      (hij : i < j) (hj : n ≤ j) :
      b i ≠ b j := by
    by_cases h : j = n
    · subst j
      rw [hagree i hij, hbn]
      exact hnew i hij
    · have hj' : n < j := by omega
      by_cases hi : i ≤ n
      · exact ne_of_lt
          (lt_of_le_of_lt (hsmall i hi) (hbig j hj'))
      · rw [htail i (by omega), htail j hj']
        exact ne_of_lt
          (hmono
            (show B + i + 1 < B + j + 1 by omega))

  have hAPb :
      ∀ i d L : ℕ, 0 < d →
      ∀ z : ℤ,
        (∀ j < L,
          (b (i + j * d) : ℤ) =
            (b i : ℤ) + (j : ℤ) * z) →
        ∀ j < L, L ≤ b (i + j * d) := by
    intro i d L hd z hp j hj

    by_cases hL : L ≤ 2
    · exact le_trans hL (hb2 _)

    by_cases hz : z = 0
    · have hconstant (k : ℕ) (hk : k < L) :
          b (i + k * d) = b i := by
        have he := hp k hk
        rw [hz, mul_zero, add_zero] at he
        exact_mod_cast he

      have hlast : i + (L - 1) * d < n := by
        by_contra! h
        have hpos : 0 < (L - 1) * d :=
          Nat.mul_pos (by omega) hd
        have hl : i < i + (L - 1) * d := by
          omega
        exact hunique i _ hl h
          (hconstant (L - 1) (by omega)).symm

      have hidx (k : ℕ) (hk : k < L) :
          i + k * d < n := by
        have hm := Nat.mul_le_mul_right d
          (show k ≤ L - 1 by omega)
        omega

      have hi : i < n := by omega

      have hca (k : ℕ) (hk : k < L) :
          a (i + k * d) = a i := by
        rw [← hagree _ (hidx k hk),
          ← hagree i hi]
        exact hconstant k hk

      rw [hagree _ (hidx j hj)]
      exact constant_bound_of_valid a hav
        i d L hd (by omega) hca j hj

    · exact nonconstant_bound hT
        (fun k => b (i + k * d)) L z
        (fun k _ => hbmem _)
        (by simpa using hp) hz j hj

  have hAPbRev (i d L : ℕ) (hd : 0 < d)
      (z : ℤ)
      (hp : ∀ k < L,
        (b (i + k * d) : ℤ) =
          (b i : ℤ) + z * (k : ℤ)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPb i d L hd z
    simpa only [mul_comm] using hp

  have hAPbEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ z : ℤ, ∀ k < L,
        (b (i + k * d) : ℤ) =
          (b i : ℤ) + (k : ℤ) * z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨z, hz⟩ := hp
    exact hAPb i d L hd z hz

  have hAPbRevEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ z : ℤ, ∀ k < L,
        (b (i + k * d) : ℤ) =
          (b i : ℤ) + z * (k : ℤ)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨z, hz⟩ := hp
    exact hAPbRev i d L hd z hz

  have hAPbFree (i d L : ℕ) (hd : 0 < d)
      (u z : ℤ)
      (hp : ∀ k < L,
        (b (i + k * d) : ℤ) =
          u + (k : ℤ) * z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    intro j hj
    have hu := hp 0 (by omega)
    simp at hu
    apply hAPb i d L hd z _ j hj
    intro k hk
    rw [hp k hk, hu]

  have hAPbFreeEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ u z : ℤ, ∀ k < L,
        (b (i + k * d) : ℤ) =
          u + (k : ℤ) * z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨u, z, hz⟩ := hp
    exact hAPbFree i d L hd u z hz

  have hAPbFreeRev (i d L : ℕ) (hd : 0 < d)
      (u z : ℤ)
      (hp : ∀ k < L,
        (b (i + k * d) : ℤ) =
          u + z * (k : ℤ)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPbFree i d L hd u z
    simpa only [mul_comm] using hp

  have hAPbFreeRevEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ u z : ℤ, ∀ k < L,
        (b (i + k * d) : ℤ) =
          u + z * (k : ℤ)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨u, z, hz⟩ := hp
    exact hAPbFreeRev i d L hd u z hz

  have hAPbNat (i d L : ℕ) (hd : 0 < d)
      (z : ℕ)
      (hp : ∀ k < L,
        b (i + k * d) = b i + k * z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPb i d L hd (z : ℤ)
    intro k hk
    exact_mod_cast hp k hk

  have hAPbNatEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ z : ℕ, ∀ k < L,
        b (i + k * d) = b i + k * z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨z, hz⟩ := hp
    exact hAPbNat i d L hd z hz

  have hAPbStep (i d L : ℕ) (hd : 0 < d)
      (z : ℤ)
      (hp : ∀ k : ℕ, k + 1 < L →
        (b (i + (k + 1) * d) : ℤ) -
          (b (i + k * d) : ℤ) = z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPb i d L hd z
    have hh := affine_of_steps
      (fun k => b (i + k * d)) L z hp
    simpa using hh

  have hAPbStepEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ z : ℤ, ∀ k : ℕ, k + 1 < L →
        (b (i + (k + 1) * d) : ℤ) -
          (b (i + k * d) : ℤ) = z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨z, hz⟩ := hp
    exact hAPbStep i d L hd z hz

  have hAPbStepSub (i d L : ℕ) (hd : 0 < d)
      (z : ℤ)
      (hp : ∀ k < L - 1,
        (b (i + (k + 1) * d) : ℤ) -
          (b (i + k * d) : ℤ) = z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPbStep i d L hd z
    intro k hk
    exact hp k (by omega)

  have hAPbStepSubEx (i d L : ℕ) (hd : 0 < d)
      (hp : ∃ z : ℤ, ∀ k < L - 1,
        (b (i + (k + 1) * d) : ℤ) -
          (b (i + k * d) : ℤ) = z) :
      ∀ j < L, L ≤ b (i + j * d) := by
    obtain ⟨z, hz⟩ := hp
    exact hAPbStepSub i d L hd z hz

  have hAPbSecond (i d L : ℕ) (hd : 0 < d)
      (hp : ∀ k : ℕ, k + 2 < L →
        b (i + (k + 2) * d) + b (i + k * d) =
          2 * b (i + (k + 1) * d)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPb i d L hd
      ((b (i + d) : ℤ) - (b i : ℤ))
    have hh := affine_of_second
      (fun k => b (i + k * d)) L hp
    simpa using hh

  have hAPbSecondSub (i d L : ℕ) (hd : 0 < d)
      (hp : ∀ k < L - 2,
        b (i + (k + 2) * d) + b (i + k * d) =
          2 * b (i + (k + 1) * d)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPbSecond i d L hd
    intro k hk
    exact hp k (by omega)

  have hAPbCross (i d L : ℕ) (hd : 0 < d)
      (hp : ∀ k : ℕ, k + 1 < L →
        b (i + (k + 1) * d) + b i =
          b (i + k * d) + b (i + d)) :
      ∀ j < L, L ≤ b (i + j * d) := by
    apply hAPbStep i d L hd
      ((b (i + d) : ℤ) - (b i : ℤ))
    intro k hk
    have hn := hp k hk
    have hi :
        (b (i + (k + 1) * d) : ℤ) +
          (b i : ℤ) =
            (b (i + k * d) : ℤ) +
              (b (i + d) : ℤ) := by
      exact_mod_cast hn
    omega

  have hbvalid : Valid b := by
    unfold Valid
    try push_neg
    repeat' first
      | apply And.intro
      | intro
    all_goals
      first
      | assumption
      | solve_by_elim
      | apply hb2
      | apply hbpos
      | apply hbne
      | apply hAPb <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbRev <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbRevEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbFree <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbFreeEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbFreeRev <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbFreeRevEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbNat <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbNatEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbStep <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbStepEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbStepSub <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbStepSubEx <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbSecond <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbSecondSub <;>
          first | assumption | omega | solve_by_elim
      | apply hAPbCross <;>
          first | assumption | omega | solve_by_elim
      | grind

  have hle := hmin b hbvalid n hagree
  simpa only [hbn] using hle
