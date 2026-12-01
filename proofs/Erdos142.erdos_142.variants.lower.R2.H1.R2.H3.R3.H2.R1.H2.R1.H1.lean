import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1
import Mathlib

/-!
# Dyadic Bertrand prime cyclic Freiman embedding

We prove hypothesis `H1` of the reduction
`Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1`: for every `k ≥ 4`
and `j ≥ 1` there is a prime `p` in the dyadic window `(2 ^ (j + 1), 2 ^ (j + 2)]`
and a `k`-AP-free subset `E ⊆ ZMod p` of cardinality `r k (2 ^ j)`.

The construction takes a maximal `k`-AP-free subset `S ⊆ {1, …, 2 ^ j}` and maps it
into `ZMod p`.  Since `p > 2 * 2 ^ j`, all consecutive differences of the embedded
points are congruent modulo `p` to one fixed small integer, so any `k`-term AP in the
image would pull back to a `k`-term AP in `S`.
-/

private lemma exists_free_set (k N : ℕ) (hk : 0 < k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k N := by
  classical
  have hne :
      ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    show (↑(∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k
    intro t ht hAP
    have ht' : t ⊆ (∅ : Set ℕ) := by simpa using ht
    have ht0 : t = ∅ := Set.subset_empty_iff.mp ht'
    rw [ht0] at hAP
    exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast hk))
  have hbdd :
      BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, -, rfl⟩
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by simp
  rw [Set.IsAPOfLengthFree.maxCard]
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

private lemma int_sub_eq_of_zmod_eq {p N : ℕ} (hp : 2 * N < p)
    {a b c e : ℕ} (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N)
    (hc : c ∈ Finset.Icc 1 N) (he : e ∈ Finset.Icc 1 N)
    (h : (a : ZMod p) - (b : ZMod p) = (c : ZMod p) - (e : ZMod p)) :
    (a : ℤ) - (b : ℤ) = (c : ℤ) - (e : ℤ) := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have hc' := Finset.mem_Icc.mp hc
  have he' := Finset.mem_Icc.mp he
  have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha'.1
  have ha2 : (a : ℤ) ≤ (N : ℤ) := by exact_mod_cast ha'.2
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb'.1
  have hb2 : (b : ℤ) ≤ (N : ℤ) := by exact_mod_cast hb'.2
  have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc'.1
  have hc2 : (c : ℤ) ≤ (N : ℤ) := by exact_mod_cast hc'.2
  have he1 : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he'.1
  have he2 : (e : ℤ) ≤ (N : ℤ) := by exact_mod_cast he'.2
  have hp' : (2 : ℤ) * (N : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have h0 : ((((a : ℤ) - (b : ℤ)) - ((c : ℤ) - (e : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h, sub_self]
  have hdvd : (p : ℤ) ∣ ((a : ℤ) - (b : ℤ)) - ((c : ℤ) - (e : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((a : ℤ) - (b : ℤ)) - ((c : ℤ) - (e : ℤ))) p).mp h0
  have htri : ∀ x y : ℤ, |x - y| ≤ |x| + |y| := by
    intro x y
    simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have hab : |(a : ℤ) - (b : ℤ)| ≤ (N : ℤ) - 1 := by
    rw [abs_le]
    constructor <;> omega
  have hce : |(c : ℤ) - (e : ℤ)| ≤ (N : ℤ) - 1 := by
    rw [abs_le]
    constructor <;> omega
  have hlt : |((a : ℤ) - (b : ℤ)) - ((c : ℤ) - (e : ℤ))| < (p : ℤ) := by
    calc |((a : ℤ) - (b : ℤ)) - ((c : ℤ) - (e : ℤ))|
        ≤ |(a : ℤ) - (b : ℤ)| + |(c : ℤ) - (e : ℤ)| := htri _ _
      _ ≤ ((N : ℤ) - 1) + ((N : ℤ) - 1) := add_le_add hab hce
      _ < (p : ℤ) := by omega
  have hzero := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1.H1 := by
  intro k j hk hj
  have hk2 : 2 ≤ k := by omega
  have hkpos : 0 < k := by omega
  have hk1 : 1 < k := by omega
  let N : ℕ := 2 ^ j
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := exists_free_set k N hkpos
  have hN_pos : 0 < N := by positivity
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (j + 1))
      (pow_ne_zero (j + 1) (by norm_num : (2 : ℕ) ≠ 0))
  have hp_le' : p ≤ 2 ^ (j + 2) := by
    have h : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by
      rw [pow_add, pow_add]
      ring
    omega
  have h2N : 2 * N = 2 ^ (j + 1) := by
    show 2 * 2 ^ j = 2 ^ (j + 1)
    rw [pow_succ']
  have hp2N : 2 * N < p := by rw [h2N]; exact hp_gt
  have hN_lt_p : N < p := by omega
  let f : ℕ → ZMod p := fun n => (n : ZMod p)
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    have haS : a ∈ S := by simpa using ha
    have hbS : b ∈ S := by simpa using hb
    have haI := hS_sub haS
    have hbI := hS_sub hbS
    have ha_le : a ≤ N := (Finset.mem_Icc.mp haI).2
    have hb_le : b ≤ N := (Finset.mem_Icc.mp hbI).2
    have hmod : a ≡ b [MOD p] := (ZMod.natCast_eq_natCast_iff a b p).mp hab
    rw [Nat.ModEq] at hmod
    have ha_mod : a % p = a := Nat.mod_eq_of_lt (by omega)
    have hb_mod : b % p = b := Nat.mod_eq_of_lt (by omega)
    rw [ha_mod, hb_mod] at hmod
    exact hmod
  let E : Finset (ZMod p) := S.image f
  have hcardimg : E.card = S.card := Finset.card_image_of_injOn hinj
  have hE_card : E.card = Erdos142.r k N := by
    rw [hcardimg, hS_card]
  have hE_free :
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
    rintro ⟨a, d, hd, hAP⟩
    have hpre : ∀ i : ℕ, ∃ s : ℕ,
        (i < k → s ∈ S) ∧ (i < k → (s : ZMod p) = a + (i : ZMod p) * d) := by
      intro i
      by_cases hi : i < k
      · have hmem : a + (i : ZMod p) * d ∈ S.image f := by
          show a + (i : ZMod p) * d ∈ E
          exact hAP i hi
        obtain ⟨s, hsS, hsf⟩ := Finset.mem_image.mp hmem
        exact ⟨s, fun _ => hsS, fun _ => by simpa [f] using hsf⟩
      · exact ⟨0, fun h => absurd h hi, fun h => absurd h hi⟩
    choose s hs using hpre
    have hsI : ∀ i : ℕ, i < k → s i ∈ Finset.Icc 1 N := by
      intro i hi
      exact hS_sub ((hs i).1 hi)
    have h1k : 1 < k := hk1
    have h0k : 0 < k := hkpos
    let δ : ℤ := (s 1 : ℤ) - (s 0 : ℤ)
    have hstep : ∀ i : ℕ, i + 1 < k → (s (i + 1) : ℤ) - (s i : ℤ) = δ := by
      intro i hi
      have hik : i < k := by omega
      have hz : (s (i + 1) : ZMod p) - (s i : ZMod p) =
          (s 1 : ZMod p) - (s 0 : ZMod p) := by
        have h1 := (hs (i + 1)).2 hi
        have h2 := (hs i).2 hik
        have h3 := (hs 1).2 h1k
        have h4 := (hs 0).2 h0k
        rw [h1, h2, h3, h4]
        push_cast
        ring
      exact int_sub_eq_of_zmod_eq hp2N (hsI (i + 1) hi) (hsI i hik)
        (hsI 1 h1k) (hsI 0 h0k) hz
    have hseq : ∀ i : ℕ, i < k → (s i : ℤ) = (s 0 : ℤ) + i * δ := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have hik : i < k := by omega
        have hprev : (s i : ℤ) = (s 0 : ℤ) + i * δ := ih hik
        have hd : (s (i + 1) : ℤ) - (s i : ℤ) = δ := hstep i hi
        calc (s (i + 1) : ℤ) = (s i : ℤ) + δ := by omega
          _ = ((s 0 : ℤ) + i * δ) + δ := by rw [hprev]
          _ = (s 0 : ℤ) + (i + 1) * δ := by push_cast; ring
    have hδne : δ ≠ 0 := by
      intro hδ0
      have h01 : (s 1 : ℤ) = (s 0 : ℤ) := by
        have hδ : δ = (s 1 : ℤ) - (s 0 : ℤ) := rfl
        omega
      have h01z : (s 1 : ZMod p) = (s 0 : ZMod p) := by
        have hcast : ((s 1 : ℤ) : ZMod p) = ((s 0 : ℤ) : ZMod p) := by rw [h01]
        simpa using hcast
      have h1 := (hs 1).2 h1k
      have h0 := (hs 0).2 h0k
      rw [h1, h0] at h01z
      have hd0 : d = 0 := by
        have h' : a + d = a + 0 := by simpa using h01z
        exact add_left_cancel h'
      exact hd hd0
    rcases lt_or_gt_of_ne hδne with hδneg | hδpos
    · let step : ℕ := (-δ).toNat
      have hstep_cast : (step : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
      have hstep_pos : 0 < step := by
        have hpos : (0 : ℤ) < (step : ℤ) := by rw [hstep_cast]; omega
        exact_mod_cast hpos
      have hAP' : ∀ i < k, s (k - 1) + i * step ∈ S := by
        intro i hi
        have hik : i ≤ k - 1 := by omega
        have hj : k - 1 - i < k := by omega
        have hsj := hseq (k - 1 - i) hj
        have hsk := hseq (k - 1) (by omega : k - 1 < k)
        have hnat : s (k - 1 - i) = s (k - 1) + i * step := by
          have hcast : (s (k - 1 - i) : ℤ) =
              ((s (k - 1) + i * step : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
            rw [hsj, hsk, hstep_cast]
            rw [Nat.cast_sub hik]
            ring
          exact_mod_cast hcast
        rw [← hnat]
        exact (hs (k - 1 - i)).1 hj
      have hno :=
        (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.isAPOfLengthFree_iff hk2).mp
          hS_free
      exact hno ⟨s (k - 1), step, hstep_pos, fun i hi => by simpa using hAP' i hi⟩
    · let step : ℕ := δ.toNat
      have hstep_cast : (step : ℤ) = δ := Int.toNat_of_nonneg (by omega)
      have hstep_pos : 0 < step := by
        have hpos : (0 : ℤ) < (step : ℤ) := by rw [hstep_cast]; omega
        exact_mod_cast hpos
      have hAP' : ∀ i < k, s 0 + i * step ∈ S := by
        intro i hi
        have hsi := hseq i hi
        have hnat : s i = s 0 + i * step := by
          have hcast : (s i : ℤ) = ((s 0 + i * step : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
            rw [hsi, hstep_cast]
          exact_mod_cast hcast
        rw [← hnat]
        exact (hs i).1 hi
      have hno :=
        (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.isAPOfLengthFree_iff hk2).mp
          hS_free
      exact hno ⟨s 0, step, hstep_pos, fun i hi => by simpa using hAP' i hi⟩
  exact ⟨p, hp_prime, hp_gt, hp_le', E, hE_card, hE_free⟩
