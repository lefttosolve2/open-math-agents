import OMAStatements.S_oeis_a227631

-- Problem: oeis-a227631
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a227631.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open OMA.S_oeis_a227631

namespace A227631

theorem hSucc (m : ℕ) : H (m + 1) = H m + 1 / ((m : ℚ) + 1) := by
  simp only [H, Finset.sum_range_succ]

theorem hStrict : StrictMono H := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [hSucc]
  have : (0 : ℚ) < 1 / ((m : ℚ) + 1) := by positivity
  linarith

theorem hOne : H 1 = 1 := by norm_num [H]

theorem hHarmonic (m : ℕ) : H m = harmonic m := by
  simp [H, harmonic, Nat.cast_add, one_div]

theorem locExists (x : ℚ) (hx : 1 ≤ x) :
    ∃ m : ℕ, H m ≤ x ∧ x < H (m + 1) := by
  classical
  have hex : ∃ t : ℕ, x < H t := by
    let y := Real.exp ((x : ℝ) + 1)
    have h := log_le_harmonic_floor y (Real.exp_pos _).le
    change Real.log (Real.exp ((x : ℝ) + 1)) ≤ (harmonic ⌊y⌋₊ : ℝ) at h
    rw [Real.log_exp] at h
    refine ⟨⌊y⌋₊, ?_⟩
    rw [hHarmonic]
    exact_mod_cast (show (x : ℝ) < (harmonic ⌊y⌋₊ : ℝ) by linarith)
  have hh := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hh
    norm_num [H] at hh
    linarith
  obtain ⟨m, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨m, le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex)), by simpa [he] using hh⟩

def Candidate (m d : ℕ) : Prop :=
  0 < d ∧ ∃ c : ℤ, H m ≤ (c : ℚ) / d ∧ (c : ℚ) / d < H (m + 1)

theorem splitGood (m : ℕ) : Candidate m (splitter m) := by
  apply Nat.sInf_mem (s := {d : ℕ | Candidate m d})
  refine ⟨(H m).den, (H m).den_pos, (H m).num, ?_, ?_⟩
  · rw [Rat.num_div_den]
  · rw [Rat.num_div_den]
    exact hStrict (Nat.lt_succ_self m)

theorem splitLe {m d : ℕ} (hd : Candidate m d) : splitter m ≤ d :=
  Nat.sInf_le (s := {e : ℕ | Candidate m e}) hd

theorem uniqueRow (m : ℕ) (hm : 0 < m) : ∃! n : ℕ, 0 < n ∧ m ∈ row n := by
  exact ⟨splitter m, ⟨(splitGood m).1, hm, rfl⟩, fun _ h => h.2.2.symm⟩

theorem rowOne (m : ℕ) : m ∈ row 1 ↔
    ∃ k : ℕ, H m ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (m + 1) := by
  constructor
  · rintro ⟨hm, hs⟩
    have h := splitGood m
    rw [hs] at h
    obtain ⟨_, c, hc, hc'⟩ := h
    simp only [Nat.cast_one, div_one] at hc hc'
    have hone : (1 : ℚ) ≤ H m := hOne ▸ hStrict.monotone (show 1 ≤ m by omega)
    have hcpos : (1 : ℤ) ≤ c := by exact_mod_cast hone.trans hc
    let k := (c - 1).toNat
    have he : c = (k : ℤ) + 1 := by dsimp [k]; omega
    have he' : (c : ℚ) = (k : ℚ) + 1 := by exact_mod_cast he
    exact ⟨k, he' ▸ hc, he' ▸ hc'⟩
  · rintro ⟨k, hl, hu⟩
    have hm : 0 < m := by
      by_contra! hz
      obtain rfl : m = 0 := by omega
      rw [Nat.zero_add, hOne] at hu
      linarith [Nat.cast_nonneg (α := ℚ) k]
    have hg : Candidate m 1 := by
      refine ⟨Nat.zero_lt_one, (k : ℤ) + 1, ?_⟩
      simpa using And.intro hl hu
    exact ⟨hm, le_antisymm (splitLe hg) (splitGood m).1⟩

theorem noSmaller {n m j d : ℕ} (hn : 0 < n) (hd : d < n) (hm : n * n ≤ m)
    (hl : H m ≤ (j : ℚ) + 1 / n) (hu : (j : ℚ) + 1 / n < H (m + 1)) :
    ¬ Candidate m d := by
  rintro ⟨hdpos, c, hc, hc'⟩
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hq : (0 : ℚ) < d := by exact_mod_cast hdpos
  have hnd : n * d ≤ m := (Nat.mul_le_mul_left n hd.le).trans hm
  have hnd' : (n : ℚ) * d ≤ (m : ℚ) + 1 := by
    have h : (n : ℚ) * d ≤ (m : ℚ) := by exact_mod_cast hnd
    linarith
  have hwidth : 1 / ((m : ℚ) + 1) ≤ 1 / ((n : ℚ) * d) :=
    one_div_le_one_div_of_le (mul_pos hp hq) hnd'
  rw [hSucc] at hu hc'
  let z : ℤ := c * n - ((j : ℤ) * n + 1) * d
  have hz : (z : ℚ) = ((c : ℚ) / d - ((j : ℚ) + 1 / n)) * ((n : ℚ) * d) := by
    dsimp [z]
    push_cast
    field_simp
  have ha : (c : ℚ) / d - ((j : ℚ) + 1 / n) < 1 / ((n : ℚ) * d) := by linarith
  have hb : ((j : ℚ) + 1 / n) - (c : ℚ) / d < 1 / ((n : ℚ) * d) := by linarith
  have ha' := (lt_div_iff₀ (mul_pos hp hq)).mp ha
  have hb' := (lt_div_iff₀ (mul_pos hp hq)).mp hb
  have hz₁ : (z : ℚ) < 1 := by linarith only [hz, ha']
  have hz₂ : (-1 : ℚ) < z := by
    rw [← neg_sub ((c : ℚ) / d) ((j : ℚ) + 1 / n), neg_mul] at hb'
    linarith only [hz, hb']
  have hz₁' : z < 1 := by exact_mod_cast hz₁
  have hz₂' : -1 < z := by exact_mod_cast hz₂
  have he : z = 0 := by omega
  dsimp [z] at he
  have hdiv : (n : ℤ) ∣ (d : ℤ) := by
    refine ⟨c - (j : ℤ) * d, ?_⟩
    linear_combination -he
  have hdiv' : n ∣ d := by exact_mod_cast hdiv
  exact hd.not_ge (Nat.le_of_dvd hdpos hdiv')

theorem infiniteRow (n : ℕ) (hn : 0 < n) : (row n).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := max b (n * n)
  obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (H (t + 1)))
  have hj₁ : (1 : ℚ) ≤ j := (le_max_left ..).trans hj.le
  have hj₂ : H (t + 1) < (j : ℚ) := (le_max_right ..).trans_lt hj
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (1 : ℚ) ≤ (j : ℚ) + 1 / n := by linarith [one_div_pos.mpr hp]
  obtain ⟨m, hl, hu⟩ := locExists _ hx
  have htm : t < m := by
    by_contra! hh
    have hh' := hStrict.monotone (Nat.succ_le_succ hh)
    linarith [one_div_pos.mpr hp]
  have hbm : b < m := (le_max_left ..).trans_lt htm
  have hnm : n * n ≤ m := (le_max_right ..).trans htm.le
  have hg : Candidate m n := by
    refine ⟨hn, (j : ℤ) * n + 1, ?_⟩
    have he : ((((j : ℤ) * n + 1 : ℤ) : ℚ) / n) = j + 1 / (n : ℚ) := by
      push_cast
      field_simp
    rw [he]
    exact ⟨hl, hu⟩
  refine ⟨m, ⟨by omega, le_antisymm (splitLe hg) ?_⟩, hbm⟩
  by_contra! hd
  exact noSmaller hn hd hnm hl hu (splitGood m)

end A227631

namespace A227631

open Filter OMA.S_oeis_a227631
open scoped Topology

private theorem tailLocateUnique {m n : ℕ} {x : ℚ}
    (hm : H m ≤ x ∧ x < H (m + 1))
    (hn : H n ≤ x ∧ x < H (n + 1)) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim ((hm.2.trans_le (hStrict.monotone (by omega : m + 1 ≤ n))).not_ge hn.1)
  · exact h
  · exact False.elim ((hn.2.trans_le (hStrict.monotone (by omega : n + 1 ≤ m))).not_ge hm.1)

private theorem tailIncreasing (M : ℕ → ℕ)
    (hloc : ∀ k : ℕ, H (M k) ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (M k + 1)) :
    StrictMono M := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_contra! h
  have hbound := (hloc (k + 1)).2.trans_le (hStrict.monotone (Nat.add_le_add_right h 1))
  rw [hSucc] at hbound
  push_cast at hbound
  have hsmall : 1 / ((M k : ℚ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith [show 0 ≤ (M k : ℚ) by positivity]
  linarith [(hloc k).1]

private theorem tailEnumeration (M : ℕ → ℕ)
    (hloc : ∀ k : ℕ, H (M k) ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (M k + 1))
    (hrow : ∀ m : ℕ, m ∈ row 1 ↔ ∃ k : ℕ, H m ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (m + 1))
    (k : ℕ) : M k = Nat.nth (fun m => m ∈ row 1) k := by
  classical
  let p := fun m => m ∈ row 1
  have hrange : Set.range M = Set.ofPred p := by
    ext m
    change (∃ i, M i = m) ↔ m ∈ row 1
    constructor
    · rintro ⟨i, rfl⟩
      exact (hrow _).2 ⟨i, hloc i⟩
    · intro hm
      obtain ⟨i, hi⟩ := (hrow _).1 hm
      exact ⟨i, tailLocateUnique (hloc i) hi⟩
  have hmono := tailIncreasing M hloc
  have hinf : (Set.ofPred p).Infinite := hrange ▸ Set.infinite_range_of_injective hmono.injective
  have hall (i : ℕ) : ∀ hf : (Set.ofPred p).Finite, i < hf.toFinset.card :=
    fun hf => (hinf hf).elim
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) M _ _ (hmono.strictMonoOn _) (hall k)
  · intro m hm
    obtain ⟨i, rfl⟩ := hrange.ge hm
    exact ⟨i, hall i, rfl⟩
  · intro i _
    exact hrange.le ⟨i, rfl⟩

private theorem tailCenter (M : ℕ → ℕ)
    (hloc : ∀ k : ℕ, H (M k) ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (M k + 1)) :
    Tendsto (fun k : ℕ => (k : ℝ) + 1 - Real.log (M k)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ht := (tailIncreasing M hloc).tendsto_atTop
  have hgap : Tendsto (fun k : ℕ => (k : ℝ) + 1 - (H (M k) : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
    · intro k
      change 0 ≤ (k : ℝ) + 1 - (H (M k) : ℝ)
      apply sub_nonneg.mpr
      exact_mod_cast (hloc k).1
    · intro k
      change (k : ℝ) + 1 - (H (M k) : ℝ) ≤ 1 / ((M k : ℝ) + 1)
      have h := (hloc k).2
      rw [hSucc] at h
      have h' : (k : ℝ) + 1 < (H (M k) : ℝ) + 1 / ((M k : ℝ) + 1) := by
        simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).2 h
      linarith
  have hs := hgap.add (Real.tendsto_harmonic_sub_log.comp ht)
  rw [zero_add] at hs
  refine hs.congr fun k => ?_
  change (k : ℝ) + 1 - (H (M k) : ℝ) + ((harmonic (M k) : ℝ) - Real.log (M k)) = _
  rw [hHarmonic]
  ring

theorem firstRowLimit (M : ℕ → ℕ)
    (hloc : ∀ k : ℕ, H (M k) ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (M k + 1))
    (hrow : ∀ m : ℕ, m ∈ row 1 ↔ ∃ k : ℕ, H m ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (m + 1)) :
    Tendsto
      (fun k : ℕ => (Nat.nth (fun m => m ∈ row 1) (k + 1) : ℝ) /
        (Nat.nth (fun m => m ∈ row 1) k : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
  have hpos (k : ℕ) : 0 < (M k : ℝ) := by
    have h := (hloc k).2
    have hn : 0 < M k := by
      by_contra! h0
      rw [show M k = 0 by omega] at h
      norm_num [H] at h
      linarith [show 0 ≤ (k : ℚ) by positivity]
    exact_mod_cast hn
  have hc := tailCenter M hloc
  have hd := (hc.comp (tendsto_add_atTop_nat 1)).sub hc
  rw [sub_self] at hd
  have hcst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hd' := hcst.sub hd
  rw [sub_zero] at hd'
  have hlog : Tendsto (fun k : ℕ => Real.log (M (k + 1)) - Real.log (M k)) atTop (𝓝 1) := by
    refine hd'.congr fun k => ?_
    change 1 - ((((k + 1 : ℕ) : ℝ) + 1 - Real.log (M (k + 1))) -
      ((k : ℝ) + 1 - Real.log (M k))) = _
    push_cast
    ring
  simp only [← tailEnumeration M hloc hrow]
  refine hlog.rexp.congr fun k => ?_
  rw [Real.exp_sub, Real.exp_log (hpos (k + 1)), Real.exp_log (hpos k)]

end A227631

open OMA.S_oeis_a227631

theorem OMA.solution : type_of% @OMA.S_oeis_a227631.main := by
  refine ⟨A227631.infiniteRow, A227631.uniqueRow, ?_⟩
  have h (k : ℕ) : ∃ m : ℕ, H m ≤ (k : ℚ) + 1 ∧ (k : ℚ) + 1 < H (m + 1) :=
    A227631.locExists _ (by linarith [Nat.cast_nonneg (α := ℚ) k])
  exact A227631.firstRowLimit (fun k => Classical.choose (h k))
    (fun k => Classical.choose_spec (h k)) A227631.rowOne
