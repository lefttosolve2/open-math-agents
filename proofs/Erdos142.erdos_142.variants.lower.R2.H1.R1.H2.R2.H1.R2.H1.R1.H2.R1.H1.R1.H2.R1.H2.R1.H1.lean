import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

namespace M1ShortBlocks0056

lemma block_exclusion {N a d h w : ℕ} {Z : Finset ℕ}
    (hw : w ^ 2 ≤ N) (hd : N < d ^ 2)
    (hfree : ∀ b e : ℕ, 0 < e → b ∈ Z → b + e ∈ Z → b + 2 * e ∈ Z → False)
    (h0 : (a + h) % (2 * w) < w ∧ (a + h) / (2 * w) ∈ Z)
    (h1 : (a + d + h) % (2 * w) < w ∧ (a + d + h) / (2 * w) ∈ Z)
    (h2 : (a + 2 * d + h) % (2 * w) < w ∧ (a + 2 * d + h) / (2 * w) ∈ Z) :
    False := by
  have hwpos : 0 < w := by omega
  have hdw : w < d := by nlinarith
  let L := 2 * w
  let x0 := a + h
  let x1 := a + d + h
  let x2 := a + 2 * d + h
  let q0 := x0 / L
  let q1 := x1 / L
  let q2 := x2 / L
  have hL : 0 < L := by dsimp [L]; omega
  have hx : x0 + x2 = 2 * x1 := by dsimp [x0, x1, x2]; omega
  have hx01 : x1 = x0 + d := by dsimp [x0, x1]; omega
  have hr0 : x0 % L < w := h0.1
  have hr1 : x1 % L < w := h1.1
  have hr2 : x2 % L < w := h2.1
  have hr02 : x0 % L + x2 % L < L := by
    change x0 % L + x2 % L < 2 * w
    omega
  have hr11 : 2 * (x1 % L) < L := by
    change 2 * (x1 % L) < 2 * w
    omega
  have htwomod : (2 * x1) % L = (2 * (x1 % L)) % L := by
    simpa only [two_mul] using Nat.add_mod x1 x1 L
  have hrem : x0 % L + x2 % L = 2 * (x1 % L) := by
    have hh := congrArg (fun x => x % L) hx
    rw [Nat.add_mod, htwomod, Nat.mod_eq_of_lt hr02, Nat.mod_eq_of_lt hr11] at hh
    exact hh
  have e0 : x0 % L + L * q0 = x0 := Nat.mod_add_div x0 L
  have e1 : x1 % L + L * q1 = x1 := Nat.mod_add_div x1 L
  have e2 : x2 % L + L * q2 = x2 := Nat.mod_add_div x2 L
  have hprod : L * (q0 + q2) = L * (2 * q1) := by
    nlinarith only [e0, e1, e2, hx, hrem]
  have hq : q0 + q2 = 2 * q1 := Nat.eq_of_mul_eq_mul_left hL hprod
  have hmono : q0 ≤ q1 := Nat.div_le_div_right (show x0 ≤ x1 by omega)
  have hstrict : q0 < q1 := by
    by_contra hn
    have heq : q1 = q0 := by omega
    rw [heq] at e1
    have hh : d + x0 % L = x1 % L := by omega
    omega
  have hz0 : q0 ∈ Z := h0.2
  have hz1 : q1 ∈ Z := h1.2
  have hz2 : q2 ∈ Z := h2.2
  apply hfree q0 (q1 - q0) (by omega) hz0
  · have heq : q0 + (q1 - q0) = q1 := by omega
    rwa [heq]
  · have heq : q0 + 2 * (q1 - q0) = q2 := by omega
    rwa [heq]

end M1ShortBlocks0056

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  intro N A m hblocks
  rcases hblocks with ⟨w, h, Z, C, hCA, hw, hZ, hmem, hcard⟩
  refine ⟨A \ C, Finset.sdiff_subset, hcard, ?_⟩
  intro a d hd hdiv hsub
  by_contra miss
  have inC (x : ℕ) (hx : x ∈ ({a, a + d, a + 2 * d} : Finset ℕ)) : x ∈ C := by
    by_contra hxc
    exact miss ⟨x, hx, Finset.mem_sdiff.mpr ⟨hsub hx, hxc⟩⟩
  have ha : a ∈ C := inC a (by simp)
  have ha1 : a + d ∈ C := inC (a + d) (by simp)
  have ha2 : a + 2 * d ∈ C := inC (a + 2 * d) (by simp)
  have hr1 : (a + d) % (4 ^ m) = a % (4 ^ m) := by
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
  have hd2div : 4 ^ m ∣ 2 * d := by
    obtain ⟨t, ht⟩ := hdiv
    refine ⟨2 * t, ?_⟩
    rw [ht]
    ring
  have hr2 : (a + 2 * d) % (4 ^ m) = a % (4 ^ m) := by
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd2div]
  have h0 := hmem a ha
  have h1 := hmem (a + d) ha1
  have h2 := hmem (a + 2 * d) ha2
  rw [hr1] at h1
  rw [hr2] at h2
  exact M1ShortBlocks0056.block_exclusion (hw (a % (4 ^ m))) hd
    (hZ (a % (4 ^ m))) h0 h1 h2
