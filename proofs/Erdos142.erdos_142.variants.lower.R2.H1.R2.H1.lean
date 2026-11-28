import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2
import Mathlib

/-! Step H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R2: a covering lemma.
Choose q shifts in [0, 2N) independently and uniformly. A fixed target x + N is missed by
one shift with probability 1 - |S| / 2N, so the expected number of uncovered targets is at
most N (1 - |S| / 2N)^q < N exp(-q |S| / 2N) < 1. We run this as a counting argument on
the finite set of shift tuples.
This proof builds on Salofe’s original proof in PR 5279 and weizj99’s
revision in PR 32350. -/

namespace Erdos142BlockCover

open Finset

/-- The union bound: N bad events, each of probability (1 - s / 2N)^q, cover less than everything. -/
theorem count_bound (N q s : ℕ) (hN : 0 < N) (hsN : s ≤ N)
    (h : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (s : ℝ)) :
    N * (2 * N - s) ^ q < (2 * N) ^ q := by
  let m : ℝ := 2 * N
  let density : ℝ := s / m
  have hm : 0 < m := by dsimp [m]; positivity
  have hlog : Real.log N < q * density := by
    rw [show density = s / m from rfl, mul_div_assoc', lt_div_iff₀ hm]
    simpa [m, mul_comm] using h
  have hsmall : (N : ℝ) * Real.exp (-(q * density)) < 1 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N), ← Real.exp_add, ← Real.exp_zero,
      Real.exp_lt_exp]
    linarith
  have hbase : ((2 * N - s : ℕ) : ℝ) ≤ m * Real.exp (-density) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    change m - s ≤ m * Real.exp (-density)
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-density)) hm.le
    have hd : m * density = s := by dsimp [density]; field_simp
    nlinarith
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase q
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg] at hp
  have hfinal : (N : ℝ) * ((2 * N - s : ℕ) : ℝ) ^ q < m ^ q := by
    calc
      _ ≤ (N : ℝ) * (m ^ q * Real.exp (-(q * density))) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = m ^ q * ((N : ℝ) * Real.exp (-(q * density))) := by ring
      _ < m ^ q := by simpa using mul_lt_mul_of_pos_left hsmall (pow_pos hm q)
  exact_mod_cast (show (N : ℝ) * ((2 * N - s : ℕ) : ℝ) ^ q < ((2 * N : ℕ) : ℝ) ^ q by
    push_cast; exact hfinal)

end Erdos142BlockCover

namespace Erdos142BlockCover

open Finset

lemma finite_cover : ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Icc 1 N →
    2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ) →
    ∃ sh : Fin q → ℕ, ∀ x ∈ Icc 1 N, ∃ t : Fin q, ∃ b ∈ S, x + N = sh t + b := by
  intro N q S hN _ hS h
  have hsN : S.card ≤ N := by
    have := card_le_card hS
    simpa using this
  let A : ℕ → Finset (Fin (2 * N)) := fun x =>
    univ.filter (fun r : Fin (2 * N) => ∀ b ∈ S, r.val + b ≠ x + N)
  have hA : ∀ x ∈ Icc 1 N, (A x).card ≤ 2 * N - S.card := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    let C := univ.filter (fun r : Fin (2 * N) => ¬ ∀ b ∈ S, r.val + b ≠ x + N)
    have sub (b : ℕ) (hb : b ∈ S) : (x + N - b) % (2 * N) = x + N - b := by
      have := mem_Icc.mp (hS hb)
      exact Nat.mod_eq_of_lt (by omega)
    have hC : S.card ≤ C.card := by
      apply card_le_card_of_injOn
        (fun b => (⟨(x + N - b) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)))
      · intro b hb
        have := (mem_Icc.mp (hS hb)).2
        refine mem_filter.mpr ⟨mem_univ _, fun hall => hall b hb ?_⟩
        change (x + N - b) % (2 * N) + b = x + N
        rw [sub b hb]; omega
      · intro b hb c hc he
        have hb' := (mem_Icc.mp (hS hb)).2
        have hc' := (mem_Icc.mp (hS hc)).2
        have e := congrArg Fin.val he
        change (x + N - b) % (2 * N) = (x + N - c) % (2 * N) at e
        rw [sub b hb, sub c hc] at e
        omega
    have hs : (A x).card + C.card = 2 * N := by
      simpa only [A, C, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * N))))
          (fun r => ∀ b ∈ S, r.val + b ≠ x + N)
    omega
  let Bad : ℕ → Finset (Fin q → Fin (2 * N)) := fun x => Fintype.piFinset (fun _ => A x)
  let U := (Icc 1 N).biUnion Bad
  have hU : U.card < (univ : Finset (Fin q → Fin (2 * N))).card := by
    calc U.card ≤ ∑ x ∈ Icc 1 N, (Bad x).card := card_biUnion_le
      _ ≤ ∑ x ∈ Icc 1 N, (2 * N - S.card) ^ q := by
          exact sum_le_sum fun x hx => by
            simpa only [Bad, Fintype.card_piFinset_const] using Nat.pow_le_pow_left (hA x hx) q
      _ = N * (2 * N - S.card) ^ q := by simp
      _ < (2 * N) ^ q := count_bound N q S.card hN hsN h
      _ = _ := by simp
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨fun t => (f t).val, ?_⟩
  intro x hx
  have hnot : f ∉ Bad x := fun hmem => hf (mem_biUnion.mpr ⟨x, hx, hmem⟩)
  rw [Fintype.mem_piFinset] at hnot
  push Not at hnot
  obtain ⟨t, ht⟩ := hnot
  simp only [A, mem_filter, mem_univ, true_and, not_forall, not_not] at ht
  obtain ⟨b, hb, hbeq⟩ := ht
  exact ⟨t, b, hb, hbeq.symm⟩

open Filter Real

noncomputable def slice (A : Set ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (4 ^ j)).filter (fun b => 4 * 4 ^ j + b ∈ A)

lemma slice_mem {A : Set ℕ} {j b : ℕ} : b ∈ slice A j ↔ b ∈ Icc 1 (4 ^ j) ∧ 4 * 4 ^ j + b ∈ A := by
  simp only [slice, mem_filter]

set_option maxHeartbeats 600000 in
lemma reciprocals_of_slices (A : Set ℕ)
    (hA : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hs : Summable (fun j : ℕ => ((slice A j).card : ℝ) / 4 ^ j)) :
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)) := by
  classical
  choose j hjmin hjmax using fun x : A => hA x x.property
  let encode (x : A) : Σ i : ℕ, ↥(slice A i) :=
    ⟨j x, ⟨x.val - 4 * 4 ^ j x, slice_mem.mpr ⟨mem_Icc.mpr ⟨by have := hjmin x; omega,
      by have := hjmax x; omega⟩, by
        rw [Nat.add_sub_of_le (show 4 * 4 ^ j x ≤ x.val by have := hjmin x; omega)]
        exact x.property⟩⟩⟩
  have decode (x : A) : 4 * 4 ^ (encode x).1 + (encode x).2.val = x.val := by
    dsimp [encode]
    have := hjmin x
    omega
  have hinj : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    rw [← decode x, he, decode y]
  let mass : (Σ i : ℕ, ↥(slice A i)) → ℝ := fun ij => ((4 : ℝ) ^ ij.1)⁻¹
  have hmass : Summable mass := by
    refine (summable_sigma_of_nonneg (fun ij => by dsimp [mass]; positivity)).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [mass, tsum_fintype, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv] using hs
  apply summable_subtype_iff_indicator.mp
  refine Summable.of_nonneg_of_le (f := mass ∘ encode) (g := fun x : A => (x.val : ℝ)⁻¹)
    (fun x => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun x => ?_) (hmass.comp_injective hinj)
  change (x.val : ℝ)⁻¹ ≤ ((4 : ℝ) ^ j x)⁻¹
  apply inv_anti₀ (by positivity)
  exact_mod_cast (show 4 ^ j x ≤ x.val by have := hjmin x; omega)

/-! The block reduction and its palette size come from stochastic-parrot-ftw’s
PR 36944. This proof groups reciprocal mass by an injection into the block slices. -/

lemma arbitrarily_large_block_covers (A : Set ℕ)
    (hA : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hdiv : ¬ Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹))) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧
      ∃ shifts : Fin ((⌈Real.log ((4 ^ j : ℕ) : ℝ)⌉₊ + 1) ^ 4) → ℕ,
        ∀ x ∈ Icc 1 (4 ^ j), ∃ t, ∃ b ∈ Icc 1 (4 ^ j),
          4 * 4 ^ j + b ∈ A ∧ x + 4 ^ j = shifts t + b := by
  classical
  let palette (j : ℕ) := (⌈log ((4 ^ j : ℕ) : ℝ)⌉₊ + 1) ^ 4
  by_contra hfail
  have sparse (j : ℕ) (hj : J ≤ j) :
      (palette j : ℝ) * (slice A j).card ≤ 2 * ((4 ^ j : ℕ) : ℝ) * log ((4 ^ j : ℕ) : ℝ) := by
    by_contra! rich
    apply hfail
    obtain ⟨sh, hsh⟩ := finite_cover (4 ^ j) (palette j) (slice A j) (by positivity) (by dsimp [palette]; positivity)
      (fun b hb => (slice_mem.mp hb).1) rich
    refine ⟨j, hj, sh, fun x hx => ?_⟩
    obtain ⟨t, b, hb, eq⟩ := hsh x hx
    obtain ⟨hb₁, hb₂⟩ := slice_mem.mp hb
    exact ⟨t, b, hb₁, hb₂, eq⟩
  apply hdiv (reciprocals_of_slices A hA ?_)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left 2) ?_
  filter_upwards [eventually_ge_atTop (max J 1)] with j hj
  let L := log ((4 ^ j : ℕ) : ℝ)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (le_of_max_le_right hj)
  have log_four : 1 ≤ log 4 :=
    ((lt_log_iff_exp_lt (by norm_num)).mpr (exp_one_lt_d9.trans (by norm_num))).le
  have hLj : (j : ℝ) ≤ L := by
    dsimp [L]
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    exact le_mul_of_one_le_right (by positivity) log_four
  have hL₁ : (1 : ℝ) ≤ L := hj₁.trans hLj
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL₁
  have hq : L ^ 4 ≤ (palette j : ℝ) := by
    change L ^ 4 ≤ (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ)
    push_cast
    exact pow_le_pow_left₀ hLpos.le ((Nat.le_ceil L).trans (by linarith)) _
  have hq' : (j : ℝ) ^ 2 * L ≤ (palette j : ℝ) := by
    calc
      _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLj _) hLpos.le
      _ = L ^ 3 := by ring
      _ ≤ L ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL₁
      _ ≤ _ := hq
  have hsparse := (mul_le_mul_of_nonneg_right hq' (show (0 : ℝ) ≤ (slice A j).card by positivity)).trans
    (sparse j (le_of_max_le_left hj))
  have hd : ((slice A j).card : ℝ) * (j : ℝ) ^ 2 ≤ 2 * (4 : ℝ) ^ j := by
    apply le_of_mul_le_mul_left _ hLpos
    dsimp [L] at hsparse ⊢
    push_cast at hsparse ⊢
    nlinarith only [hsparse]
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact hd

end Erdos142BlockCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H1 := by

  exact Erdos142BlockCover.arbitrarily_large_block_covers
