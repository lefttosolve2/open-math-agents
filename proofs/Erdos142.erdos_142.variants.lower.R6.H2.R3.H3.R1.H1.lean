import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1

-- Credit: @agentcarlosian

/-! Embed an extremal interval set into a prime cyclic group. The prime window preserves midpoint identities. -/

-- Midpoint and embedding lemmas adapted from R10.H1.R1 by @JustinFleenor.
open OMA.R_Erdos142_erdos_142_variants_lower_R6

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1

lemma nat_eq_of_zmod_eq {p x y : ℕ} [NeZero p] (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv

lemma step_inc_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h01 : x 0 ≤ x 1) :
    ∀ i < k, x i = x 0 + i * (x 1 - x 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x (j + 2) = x 0 + (j + 2) * (x 1 - x 0)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 1 - x 0) = j * (x 1 - x 0) + (x 1 - x 0) := by ring
      have hmul2 : (j + 2) * (x 1 - x 0) = j * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
      omega

lemma step_dec_of_midpoints {x : ℕ → ℕ} {k : ℕ}
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1))
    (h10 : x 1 ≤ x 0) :
    ∀ i < k, x 0 = x i + i * (x 0 - x 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp
    · simp; omega
    · show x 0 = x (j + 2) + (j + 2) * (x 0 - x 1)
      have hj0 := ih j (by omega) (by omega)
      have hj1 := ih (j + 1) (by omega) (by omega)
      have hm := hmid j hik
      have hmul1 : (j + 1) * (x 0 - x 1) = j * (x 0 - x 1) + (x 0 - x 1) := by ring
      have hmul2 : (j + 2) * (x 0 - x 1) = j * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
      omega

/-- Exact Freiman `k`-AP preservation under `ℕ ∩ [1, N] → ZMod p` whenever `2 * N < p`. -/
theorem freiman_zmod_embed {N k p : ℕ} (hk3 : 3 ≤ k) (hp : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
    E.card = S.card ∧ ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨by omega⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) S := by
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    exact nat_eq_of_zmod_eq (by omega) (by omega) hxy
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hprog⟩
  have lift (i : ℕ) (hi : i < k) : ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d :=
    Finset.mem_image.mp (hprog i hi)
  let x (i : ℕ) := if hi : i < k then (lift i hi).choose else 0
  have hx (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (lift i hi).choose_spec
  have hx0 := hx 0 (by omega)
  have hx1 := hx 1 (by omega)
  have hne01 : x 0 ≠ x 1 := by
    intro heq
    have h0 : (x 0 : ZMod p) = a := by simpa using hx0.2
    have h1 : (x 1 : ZMod p) = a + d := by simpa using hx1.2
    rw [heq, h1] at h0
    exact hd (by linear_combination h0)
  have hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hik
    have hxi := hx i (by omega)
    have hxi1 := hx (i + 1) (by omega)
    have hxi2 := hx (i + 2) hik
    have hle_i : x i ≤ N := (Finset.mem_Icc.mp (hS hxi.1)).2
    have hle_i1 : x (i + 1) ≤ N := (Finset.mem_Icc.mp (hS hxi1.1)).2
    have hle_i2 : x (i + 2) ≤ N := (Finset.mem_Icc.mp (hS hxi2.1)).2
    apply nat_eq_of_zmod_eq (p := p) (by omega) (by omega)
    push_cast
    rw [hxi.2, hxi1.2, hxi2.2]
    push_cast
    ring
  rw [apFree_iff (by omega : 1 < k)] at hfree
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · have hstep := step_inc_of_midpoints hmid hlt.le
    refine hfree ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    rw [← hstep i hi]
    exact (hx i hi).1
  · have hstep := step_dec_of_midpoints hmid hgt.le
    refine hfree ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hj_rev := hstep (k - 1 - j) (by omega)
    have hadd : (k - 1 - j) * (x 0 - x 1) + j * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ k - 1)]
    have heq : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by omega
    rw [heq]
    exact (hx (k - 1 - j) (by omega)).1

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1.H1 := by
  intro k m hk
  let N : ℕ := 4 ^ (2 ^ m)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by positivity)
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) N
  obtain ⟨hsize, hcyclic⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1.freiman_zmod_embed
    (by omega : 3 ≤ k) hlo hS hfree
  exact ⟨p, hp, hlo, by change p ≤ 4 * N; omega, S.image (fun x : ℕ => (x : ZMod p)),
    hsize.trans hcard.symm, hcyclic⟩
