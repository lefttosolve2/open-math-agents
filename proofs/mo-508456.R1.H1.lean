import OMAReductions.R_mo_508456_R1

/-!
# Khintchine's Theorem (Divergence Case)

Proves `OMA.R_mo_508456_R1.H1`: for every positive antitone sequence `ψ : ℕ → ℝ` with
`¬ Summable ψ`, almost every `α : ℝ` satisfies `|(q : ℝ) * α - p| < ψ q` for arbitrarily large
denominators `q : ℕ` and integers `p : ℤ`.

## Proof outline
1. **Euler totient sum and Abel summation:** Using `∑_{d ∣ m} φ(d) = m` (`Nat.sum_totient`),
   establish `(n : ℝ) / 2 ≤ ∑_{d=1}^n φ(d) / d`, and apply Abel summation to antitone `ψ` to obtain
   `∑_{q=N₀}^N ψ(q) - 2 * N₀ * ψ(N₀) ≤ 2 * ∑_{q=N₀}^N (φ(q) / q) * ψ(q)`.
2. **Reduced-fraction approximation arcs and overlap bound:** For `0 < ψ ≤ 1/4`, let
   `Aset ψ q = ⋃_{1 ≤ a < q, gcd(a, q) = 1} ((a - ψ q)/q, (a + ψ q)/q) ⊆ [0, 1)`.
   Pairwise disjointness yields `volume (Aset ψ q) = 2 * (φ(q) / q) * ψ(q)`. For `2 ≤ r < s`,
   coprimality excludes `s' * a - r' * b = 0`, and fiber counting mod `r'` yields the overlap bound
   `volume (Aset ψ r ∩ Aset ψ s) ≤ 8 * ψ(r) * ψ(s)`.
3. **Second-moment (Paley–Zygmund) lower bound:** Expanding `∫ (A₀ * 1_U - B * Z)^2 ≥ 0` on
   finite blocks `Icc N₀ N` with large partial sum `S` gives `volume (⋃_{q ∈ Icc N₀ N} Aset ψ q) ≥ 1/36`,
   and continuity from above (`Antitone.measure_iInter`) gives `volume (limsupA ψ) ≥ 1/36`.
4. **Dyadic scaling and outer regularity:** For every dyadic interval `dyad k j = [j/2^k, (j+1)/2^k)`,
   applying step 3 to `φ(r) = min (ψ (2^k * r)) (1/4)` (divergent by `stride_diverges`) and
   pulling back along `α ↦ 2^k * α - j` shows `volume (Eᶜ ∩ dyad k j) ≤ (35/36) * volume (dyad k j)`.
   Decomposing any open set `U` into maximal disjoint dyadic intervals gives
   `volume (Eᶜ ∩ U) ≤ (35/36) * volume U`, and outer regularity (`Set.exists_isOpen_lt_of_lt`)
   forces `volume (Eᶜ ∩ [-R, R]) = 0` for all `R : ℕ`, hence `volume Eᶜ = 0`.

## Attribution
- Khintchine's theorem: Aleksandr Ya. Khintchine (1924); zero-one / second-moment method
  following Cassels (1950), Gallagher (1961), and Harman (*Metric Number Theory*, 1998).
- Problem `mo-508456`: https://mathoverflow.net/questions/508456/, upstream statement and
  reduction `mo-508456.R1`.
- Lean 4 formalization of `OMA.R_mo_508456_R1.H1`: `@bdolan02`.
-/

namespace OMA.P_mo_508456_R1_H1

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

/-! ### Section 1: Euler totient sum and Abel summation -/

private lemma sum_Icc_nat (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert hmem, ih]
    push_cast
    ring

private noncomputable def totientSum (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ)

private lemma totientSum_succ (n : ℕ) :
    totientSum (n + 1) - totientSum n = (Nat.totient (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  dsimp [totientSum]
  have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert hmem]
  ring

private lemma totientSum_le (n : ℕ) : totientSum n ≤ (n : ℝ) := by
  dsimp [totientSum]
  have hle : ∀ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ≤ 1 := by
    intro d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : 0 < d)
    exact (div_le_one hdpos).mpr (by exact_mod_cast Nat.totient_le d)
  calc ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ)
      ≤ ∑ _d ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum hle
    _ = ((Finset.Icc 1 n).card : ℝ) := by simp
    _ = (n : ℝ) := by simp [Nat.card_Icc]

private lemma sum_totient_div_ge (n : ℕ) : (n : ℝ) / 2 ≤ totientSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [totientSum]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdouble :
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) =
        ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ) := by
    have h1 : ∀ m ∈ Finset.Icc 1 n,
        (m : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ m then (Nat.totient d : ℝ) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ m) = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨hdpos, hdle.trans hmn⟩, hd⟩
      rw [← Finset.sum_filter, hdiv, ← Nat.cast_sum, Nat.sum_totient]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hmult : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa [mul_comm] using hmn)
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
        · nlinarith
        · have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hkn
          linarith
    rw [hmult, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h),
      Nat.card_Icc]
    simp
  have hub :
      (∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ)) ≤
        (n : ℝ) * totientSum n := by
    dsimp [totientSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : 0 < d)
    have hdivle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self n d
    have hmul := mul_le_mul_of_nonneg_left hdivle (Nat.cast_nonneg (Nat.totient d))
    calc (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ)
        ≤ (Nat.totient d : ℝ) * ((n : ℝ) / (d : ℝ)) := hmul
      _ = (n : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ)) := by ring
  have hmain : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * totientSum n := by
    rw [← sum_Icc_nat, hdouble]; exact hub
  have h1 : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * totientSum n := by nlinarith
  exact le_of_mul_le_mul_left h1 hnR

private lemma abel_identity (T ψ : ℕ → ℝ) (N₀ k : ℕ) :
    (∑ q ∈ Finset.Icc N₀ (N₀ + k), (T q - T (q - 1)) * ψ q) =
      T (N₀ + k) * ψ (N₀ + k) - T (N₀ - 1) * ψ N₀ +
        ∑ j ∈ Finset.range k, T (N₀ + j) * (ψ (N₀ + j) - ψ (N₀ + j + 1)) := by
  induction k with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty]
    ring
  | succ k ih =>
    have hmem : N₀ + (k + 1) ∉ Finset.Icc N₀ (N₀ + k) := by
      simp only [Finset.mem_Icc]; omega
    have hsplit : Finset.Icc N₀ (N₀ + (k + 1)) = insert (N₀ + (k + 1)) (Finset.Icc N₀ (N₀ + k)) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert hmem, ih, Finset.sum_range_succ]
    have hsub : N₀ + (k + 1) - 1 = N₀ + k := by omega
    have hadd : N₀ + (k + 1) = N₀ + k + 1 := by omega
    rw [hsub, hadd]
    ring

private lemma abel_sum_totient {ψ : ℕ → ℝ} (hψ_nonneg : ∀ n, 0 ≤ ψ n) (hψ_anti : Antitone ψ)
    {N₀ N : ℕ} (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N) :
    (∑ q ∈ Finset.Icc N₀ N, ψ q) - 2 * (N₀ : ℝ) * ψ N₀ ≤
      2 * ∑ q ∈ Finset.Icc N₀ N, ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hLHS :
      (∑ q ∈ Finset.Icc N₀ (N₀ + k), ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q) =
        ∑ q ∈ Finset.Icc N₀ (N₀ + k), (totientSum q - totientSum (q - 1)) * ψ q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := le_trans hN₀ (Finset.mem_Icc.mp hq).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq1
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, totientSum_succ]
  let U : ℕ → ℝ := fun n => (n : ℝ) / 2
  have hRHS :
      (∑ q ∈ Finset.Icc N₀ (N₀ + k), (1 / 2 : ℝ) * ψ q) =
        ∑ q ∈ Finset.Icc N₀ (N₀ + k), (U q - U (q - 1)) * ψ q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := le_trans hN₀ (Finset.mem_Icc.mp hq).1
    dsimp [U]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
    rw [hcast]; ring
  rw [hLHS, abel_identity totientSum ψ N₀ k]
  have hU_id := abel_identity U ψ N₀ k
  rw [← hRHS, ← Finset.mul_sum] at hU_id
  have hterm1 : U (N₀ + k) * ψ (N₀ + k) ≤ totientSum (N₀ + k) * ψ (N₀ + k) :=
    mul_le_mul_of_nonneg_right (sum_totient_div_ge (N₀ + k)) (hψ_nonneg _)
  have hterm2 :
      (∑ j ∈ Finset.range k, U (N₀ + j) * (ψ (N₀ + j) - ψ (N₀ + j + 1))) ≤
        ∑ j ∈ Finset.range k, totientSum (N₀ + j) * (ψ (N₀ + j) - ψ (N₀ + j + 1)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hdiff : 0 ≤ ψ (N₀ + j) - ψ (N₀ + j + 1) :=
      sub_nonneg.mpr (hψ_anti (Nat.le_succ _))
    exact mul_le_mul_of_nonneg_right (sum_totient_div_ge (N₀ + j)) hdiff
  have hT0 : totientSum (N₀ - 1) * ψ N₀ ≤ (N₀ : ℝ) * ψ N₀ := by
    have h1 : totientSum (N₀ - 1) ≤ (N₀ : ℝ) :=
      (totientSum_le (N₀ - 1)).trans (by exact_mod_cast Nat.sub_le N₀ 1)
    exact mul_le_mul_of_nonneg_right h1 (hψ_nonneg N₀)
  have hU0 : 0 ≤ U (N₀ - 1) * ψ N₀ := by
    dsimp [U]; exact mul_nonneg (by positivity) (hψ_nonneg N₀)
  linarith

/-! ### Section 2: Reduced-fraction approximation arcs and overlap bound -/

private def arc (ψ : ℕ → ℝ) (q a : ℕ) : Set ℝ :=
  Set.Ioo (((a : ℝ) - ψ q) / (q : ℝ)) (((a : ℝ) + ψ q) / (q : ℝ))

private lemma mem_arc_iff {ψ : ℕ → ℝ} {q a : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    x ∈ arc ψ q a ↔ |(q : ℝ) * x - (a : ℝ)| < ψ q := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  simp only [arc, Set.mem_Ioo, div_lt_iff₀ hqR, lt_div_iff₀ hqR, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

private lemma volume_arc (ψ : ℕ → ℝ) (q a : ℕ) :
    volume (arc ψ q a) = ENNReal.ofReal (2 * ψ q / (q : ℝ)) := by
  dsimp [arc]
  rw [Real.volume_Ioo]
  congr 1
  ring

private def coprimeSet (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)

private lemma card_coprimeSet {q : ℕ} (hq : 2 ≤ q) :
    (coprimeSet q).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1
  ext a
  simp only [coprimeSet, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, haq⟩, hc⟩; exact ⟨haq, hc.symm⟩
  · rintro ⟨haq, hc⟩
    have ha0 : a ≠ 0 := by
      intro h; subst h
      rw [Nat.coprime_zero_right] at hc; omega
    exact ⟨⟨by omega, haq⟩, hc.symm⟩

private def Aset (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ coprimeSet q, arc ψ q a

private lemma measurableSet_Aset (ψ : ℕ → ℝ) (q : ℕ) : MeasurableSet (Aset ψ q) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

private lemma Aset_subset_Ico {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hψ_le : ψ q ≤ 1 / 4) :
    Aset ψ q ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  simp only [Aset, Set.mem_iUnion] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  have ha_mem := (Finset.mem_filter.mp ha).1
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ha_mem).1
  have haq : (a : ℝ) ≤ (q : ℝ) - 1 := by
    have : a + 1 ≤ q := (Finset.mem_Ico.mp ha_mem).2
    have h' : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
    linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have habs := (mem_arc_iff (by omega : 1 ≤ q) x).mp hxa
  have hbounds := abs_lt.mp habs
  constructor
  · have : 0 < (q : ℝ) * x := by linarith
    exact (mul_pos_iff_of_pos_left hqR).mp this |>.le
  · have : (q : ℝ) * x < (q : ℝ) * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hqR.le

private lemma pairwiseDisjoint_arc {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) (hψ_le : ψ q ≤ 1 / 4) :
    (↑(coprimeSet q) : Set ℕ).PairwiseDisjoint (arc ψ q) := by
  intro a₁ _ a₂ _ hne
  change Disjoint (arc ψ q a₁) (arc ψ q a₂)
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := (mem_arc_iff (by omega : 1 ≤ q) x).mp hx1
  have h2 := (mem_arc_iff (by omega : 1 ≤ q) x).mp hx2
  have hdiff : |(a₁ : ℝ) - (a₂ : ℝ)| < 1 / 2 := by
    have htri : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ |(q : ℝ) * x - (a₁ : ℝ)| + |(q : ℝ) * x - (a₂ : ℝ)| := by
      have heq : (a₁ : ℝ) - (a₂ : ℝ) = ((q : ℝ) * x - (a₂ : ℝ)) - ((q : ℝ) * x - (a₁ : ℝ)) := by ring
      rw [heq]
      calc |((q : ℝ) * x - (a₂ : ℝ)) - ((q : ℝ) * x - (a₁ : ℝ))|
          ≤ |(q : ℝ) * x - (a₂ : ℝ)| + |(q : ℝ) * x - (a₁ : ℝ)| := abs_sub _ _
        _ = |(q : ℝ) * x - (a₁ : ℝ)| + |(q : ℝ) * x - (a₂ : ℝ)| := add_comm _ _
    linarith
  have hge1 : (1 : ℝ) ≤ |(a₁ : ℝ) - (a₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  linarith

private lemma volume_Aset_eq {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) (hψ_le : ψ q ≤ 1 / 4) :
    volume (Aset ψ q) = ENNReal.ofReal (2 * ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q) := by
  dsimp [Aset]
  rw [measure_biUnion_finset (pairwiseDisjoint_arc hq hψ_le) (fun _ _ => measurableSet_Ioo)]
  have hterm : ∀ a ∈ coprimeSet q, volume (arc ψ q a) = ENNReal.ofReal (2 * ψ q / (q : ℝ)) :=
    fun a _ => volume_arc ψ q a
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_coprimeSet hq, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private lemma volume_Aset_inter_le {ψ : ℕ → ℝ} {r s : ℕ} (hr : 2 ≤ r) (hrs : r < s)
    (hψs_pos : 0 < ψ s) (hψ_sr : ψ s ≤ ψ r) :
    volume (Aset ψ r ∩ Aset ψ s) ≤ ENNReal.ofReal (8 * ψ r * ψ s) := by
  let g : ℕ := Nat.gcd r s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s (by omega)
  let r' : ℕ := r / g
  let s' : ℕ := s / g
  have hgr' : g * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hgs' : g * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hr'_pos : 0 < r' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hgr'; omega
  have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hgs'; omega
  have hcop : Nat.Coprime r' s' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hψr_pos : 0 < ψ r := hψs_pos.trans_le hψ_sr
  let X : ℝ := (s' : ℝ) * ψ r + (r' : ℝ) * ψ s
  have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
  let M : ℕ := Nat.floor X
  let badPairs : Finset (ℕ × ℕ) :=
    (Finset.range r ×ˢ Finset.range s).filter fun p =>
      let k : ℤ := (s' : ℤ) * (p.1 : ℤ) - (r' : ℤ) * (p.2 : ℤ)
      k ≠ 0 ∧ k.natAbs ≤ M
  have hsub : Aset ψ r ∩ Aset ψ s ⊆ ⋃ p ∈ badPairs, arc ψ s p.2 := by
    intro x hx
    obtain ⟨hxr, hxs⟩ := hx
    simp only [Aset, Set.mem_iUnion] at hxr hxs
    obtain ⟨a, ha, hxa⟩ := hxr
    obtain ⟨b, hb, hxb⟩ := hxs
    have ha_cop : Nat.Coprime a r := (Finset.mem_filter.mp ha).2
    have hb_cop : Nat.Coprime b s := (Finset.mem_filter.mp hb).2
    have ha_lt : a < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
    have hb_lt : b < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
    have habs_a := (mem_arc_iff (by omega : 1 ≤ r) x).mp hxa
    have habs_b := (mem_arc_iff (by omega : 1 ≤ s) x).mp hxb
    let k : ℤ := (s' : ℤ) * (a : ℤ) - (r' : ℤ) * (b : ℤ)
    have hk_ne : k ≠ 0 := by
      intro hk0
      have h1 : (s' : ℤ) * (a : ℤ) = (r' : ℤ) * (b : ℤ) := sub_eq_zero.mp hk0
      have h2 : s' * a = r' * b := by exact_mod_cast h1
      have h3 : s * a = r * b := by
        calc s * a = g * s' * a := by rw [hgs']
          _ = g * (s' * a) := by ring
          _ = g * (r' * b) := by rw [h2]
          _ = g * r' * b := by ring
          _ = r * b := by rw [hgr']
      have hrs_dvd : r ∣ s := by
        have hdv : r ∣ a * s := ⟨b, by linarith⟩
        exact ha_cop.symm.dvd_of_dvd_mul_left hdv
      have hsr_dvd : s ∣ r := by
        have hdv : s ∣ b * r := ⟨a, by linarith⟩
        exact hb_cop.symm.dvd_of_dvd_mul_left hdv
      have heq : r = s := Nat.dvd_antisymm hrs_dvd hsr_dvd
      omega
    have hk_bound : |(k : ℝ)| < X := by
      have hcast : (k : ℝ) =
          (r' : ℝ) * ((s : ℝ) * x - (b : ℝ)) - (s' : ℝ) * ((r : ℝ) * x - (a : ℝ)) := by
        have hgR : (g : ℝ) * (r' : ℝ) = (r : ℝ) := by exact_mod_cast hgr'
        have hsR : (g : ℝ) * (s' : ℝ) = (s : ℝ) := by exact_mod_cast hgs'
        have hsr : (r' : ℝ) * (s : ℝ) = (s' : ℝ) * (r : ℝ) := by
          rw [← hgR, ← hsR]; ring
        dsimp [k]
        push_cast
        linear_combination -x * hsr
      rw [hcast]
      calc |(r' : ℝ) * ((s : ℝ) * x - (b : ℝ)) - (s' : ℝ) * ((r : ℝ) * x - (a : ℝ))|
          ≤ |(r' : ℝ) * ((s : ℝ) * x - (b : ℝ))| + |(s' : ℝ) * ((r : ℝ) * x - (a : ℝ))| :=
            abs_sub _ _
        _ = (r' : ℝ) * |(s : ℝ) * x - (b : ℝ)| + (s' : ℝ) * |(r : ℝ) * x - (a : ℝ)| := by
            have hr'_abs : |(r' : ℝ)| = (r' : ℝ) := abs_of_nonneg (Nat.cast_nonneg r')
            have hs'_abs : |(s' : ℝ)| = (s' : ℝ) := abs_of_nonneg (Nat.cast_nonneg s')
            rw [abs_mul, abs_mul, hr'_abs, hs'_abs]
        _ < (r' : ℝ) * ψ s + (s' : ℝ) * ψ r := by
            have h1 : (r' : ℝ) * |(s : ℝ) * x - (b : ℝ)| < (r' : ℝ) * ψ s :=
              mul_lt_mul_of_pos_left habs_b (by exact_mod_cast hr'_pos)
            have h2 : (s' : ℝ) * |(r : ℝ) * x - (a : ℝ)| < (s' : ℝ) * ψ r :=
              mul_lt_mul_of_pos_left habs_a (by exact_mod_cast hs'_pos)
            linarith
        _ = X := by dsimp [X]; ring
    have hk_le : k.natAbs ≤ M := by
      apply Nat.le_floor
      have : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    have hp_mem : (a, b) ∈ badPairs := by
      simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ha_lt, hb_lt⟩, hk_ne, hk_le⟩
    exact Set.mem_biUnion hp_mem hxb
  -- Cardinality bound on badPairs: badPairs.card ≤ 2 * M * g
  let Kset : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hK_card : Kset.card = 2 * M := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.card_erase_of_mem h0, Int.card_Icc]
    omega
  let fmap : ℕ × ℕ → ℤ := fun p => (s' : ℤ) * (p.1 : ℤ) - (r' : ℤ) * (p.2 : ℤ)
  have hmaps : ∀ p ∈ badPairs, fmap p ∈ Kset := by
    intro p hp
    simp only [badPairs, Finset.mem_filter] at hp
    simp only [Kset, Finset.mem_erase, Finset.mem_Icc, fmap]
    refine ⟨hp.2.1, ?_, ?_⟩ <;> omega
  have hfiber : ∀ k ∈ Kset, (badPairs.filter (fun p => fmap p = k)).card ≤ g := by
    intro k _
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 / r')
        (↑(badPairs.filter (fun p => fmap p = k)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, badPairs, Finset.mem_product,
        Finset.mem_range] at hp₁ hp₂
      have heq_f : fmap p₁ = fmap p₂ := hp₁.2.trans hp₂.2.symm
      dsimp [fmap] at heq_f
      have hdvd_mul : (r' : ℤ) ∣ (s' : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) :=
        ⟨(p₁.2 : ℤ) - (p₂.2 : ℤ), by linarith⟩
      have hcopZ : IsCoprime (r' : ℤ) (s' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hdvd : (r' : ℤ) ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd_mul
      have hmod : p₁.1 % r' = p₂.1 % r' := by
        have h1 : ((p₁.1 : ℤ) % (r' : ℤ)) = ((p₂.1 : ℤ) % (r' : ℤ)) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        exact_mod_cast h1
      have hfst : p₁.1 = p₂.1 := by
        dsimp only at hdiv
        have h1 := Nat.div_add_mod p₁.1 r'
        have h2 := Nat.div_add_mod p₂.1 r'
        rw [hdiv, hmod] at h1; omega
      have hsnd : p₁.2 = p₂.2 := by
        rw [hfst] at heq_f
        have h2 : (r' : ℤ) * (p₁.2 : ℤ) = (r' : ℤ) * (p₂.2 : ℤ) := by linarith
        have hr'Z : (r' : ℤ) ≠ 0 := by exact_mod_cast hr'_pos.ne'
        have h3 : (p₁.2 : ℤ) = (p₂.2 : ℤ) := mul_left_cancel₀ hr'Z h2
        exact_mod_cast h3
      exact Prod.ext hfst hsnd
    have hmap_g : ∀ p ∈ badPairs.filter (fun p => fmap p = k), p.1 / r' ∈ Finset.range g := by
      intro p hp
      simp only [Finset.mem_filter, badPairs, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hgr']; exact hp.1.1.1)
    calc (badPairs.filter (fun p => fmap p = k)).card
        ≤ (Finset.range g).card := Finset.card_le_card_of_injOn (fun p => p.1 / r') hmap_g hinj
      _ = g := Finset.card_range g
  have hbad_card : badPairs.card ≤ 2 * M * g := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc (∑ k ∈ Kset, (badPairs.filter (fun p => fmap p = k)).card)
        ≤ ∑ _k ∈ Kset, g := Finset.sum_le_sum hfiber
      _ = Kset.card * g := by simp
      _ = 2 * M * g := by rw [hK_card]
  have hvol_le :
      volume (Aset ψ r ∩ Aset ψ s) ≤ (badPairs.card : ℝ≥0∞) * ENNReal.ofReal (2 * ψ s / (s : ℝ)) := by
    calc volume (Aset ψ r ∩ Aset ψ s)
        ≤ volume (⋃ p ∈ badPairs, arc ψ s p.2) := measure_mono hsub
      _ ≤ ∑ p ∈ badPairs, volume (arc ψ s p.2) := measure_biUnion_finset_le _ _
      _ = ∑ _p ∈ badPairs, ENNReal.ofReal (2 * ψ s / (s : ℝ)) :=
          Finset.sum_congr rfl fun p _ => volume_arc ψ s p.2
      _ = (badPairs.card : ℝ≥0∞) * ENNReal.ofReal (2 * ψ s / (s : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hreal_bound : (badPairs.card : ℝ) * (2 * ψ s / (s : ℝ)) ≤ 8 * ψ r * ψ s := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hM_le : (M : ℝ) ≤ X := Nat.floor_le hX_nonneg
    have hcard_R : (badPairs.card : ℝ) ≤ 2 * X * (g : ℝ) := by
      have h1 : (badPairs.card : ℝ) ≤ 2 * (M : ℝ) * (g : ℝ) := by exact_mod_cast hbad_card
      nlinarith [Nat.cast_nonneg (α := ℝ) g]
    have hgr'_R : (g : ℝ) * (r' : ℝ) = (r : ℝ) := by exact_mod_cast hgr'
    have hgs'_R : (g : ℝ) * (s' : ℝ) = (s : ℝ) := by exact_mod_cast hgs'
    have hXg : X * (g : ℝ) = (s : ℝ) * ψ r + (r : ℝ) * ψ s := by
      dsimp [X]
      linear_combination ψ r * hgs'_R + ψ s * hgr'_R
    have hmul : (badPairs.card : ℝ) * (2 * ψ s / (s : ℝ)) ≤
        (2 * X * (g : ℝ)) * (2 * ψ s / (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_R (by positivity)
    have hrs_R : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs.le
    have hstep : (2 * X * (g : ℝ)) * (2 * ψ s / (s : ℝ)) =
        4 * ψ r * ψ s + 4 * ((r : ℝ) / (s : ℝ)) * ψ s ^ 2 := by
      have h1 : 2 * X * (g : ℝ) = 2 * ((s : ℝ) * ψ r + (r : ℝ) * ψ s) := by linarith
      rw [h1]
      field_simp [hs_pos.ne']
      ring
    have htail : 4 * ((r : ℝ) / (s : ℝ)) * ψ s ^ 2 ≤ 4 * ψ r * ψ s := by
      have hdiv1 : (r : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr hrs_R
      have hsq : ψ s ^ 2 ≤ ψ r * ψ s := by nlinarith
      nlinarith [sq_nonneg (ψ s)]
    linarith
  calc volume (Aset ψ r ∩ Aset ψ s)
      ≤ (badPairs.card : ℝ≥0∞) * ENNReal.ofReal (2 * ψ s / (s : ℝ)) := hvol_le
    _ = ENNReal.ofReal ((badPairs.card : ℝ) * (2 * ψ s / (s : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (8 * ψ r * ψ s) := ENNReal.ofReal_le_ofReal hreal_bound

/-! ### Section 3: Paley–Zygmund second moment and positive-measure limsup -/

private def limsupA (ψ : ℕ → ℝ) : Set ℝ :=
  ⋂ N₀ : ℕ, ⋃ q ≥ max N₀ 2, Aset ψ q

private lemma integrable_indicator_Aset {ψ : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) (hψ_le : ψ q ≤ 1 / 4) :
    Integrable ((Aset ψ q).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
  rw [integrable_indicator_iff (measurableSet_Aset ψ q)]
  refine integrableOn_const ?_
  have hle : volume (Aset ψ q) ≤ volume (Set.Ico (0 : ℝ) 1) :=
    measure_mono (Aset_subset_Ico hq hψ_le)
  rw [Real.volume_Ico] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma volume_finite_union_ge {ψ : ℕ → ℝ}
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_anti : Antitone ψ) (hψ_le : ∀ n, ψ n ≤ 1 / 4)
    {N₀ N : ℕ} (hN₀ : 2 ≤ N₀) (hN : N₀ ≤ N)
    (hS1 : 4 * (N₀ : ℝ) * ψ N₀ ≤ ∑ q ∈ Finset.Icc N₀ N, ψ q)
    (hS2 : 4 ≤ ∑ q ∈ Finset.Icc N₀ N, ψ q) :
    ENNReal.ofReal (1 / 36) ≤ volume (⋃ q ∈ Finset.Icc N₀ N, Aset ψ q) := by
  let I : Finset ℕ := Finset.Icc N₀ N
  let S : ℝ := ∑ q ∈ I, ψ q
  let U : Set ℝ := ⋃ q ∈ I, Aset ψ q
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun q _ => measurableSet_Aset ψ q
  have hU_sub : U ⊆ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨q, hq, hxq⟩ := hx
    have hq2 : 2 ≤ q := le_trans hN₀ (Finset.mem_Icc.mp hq).1
    exact Aset_subset_Ico hq2 (hψ_le q) hxq
  have hU_fin : volume U ≠ ⊤ := by
    have hle : volume U ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hU_sub
    rw [Real.volume_Ico] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let ind : ℕ → ℝ → ℝ := fun q => (Aset ψ q).indicator (fun _ => (1 : ℝ))
  let Z : ℝ → ℝ := fun x => ∑ q ∈ I, ind q x
  let indU : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ))
  have hind_int : ∀ q ∈ I, Integrable (ind q) volume := fun q hq =>
    integrable_indicator_Aset (le_trans hN₀ (Finset.mem_Icc.mp hq).1) (hψ_le q)
  have hZ_int : Integrable Z volume := integrable_finsetSum I hind_int
  have hindU_int : Integrable indU volume := by
    rw [integrable_indicator_iff hU_meas]
    exact integrableOn_const hU_fin
  have hZ_eq : ∫ x, Z x = ∑ q ∈ I, (volume (Aset ψ q)).toReal := by
    dsimp [Z]
    rw [integral_finsetSum I hind_int]
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp [ind]
    exact integral_indicator_one (measurableSet_Aset ψ q)
  have hZ_lower : S / 2 ≤ ∫ x, Z x := by
    rw [hZ_eq]
    have hterm : ∀ q ∈ I, (volume (Aset ψ q)).toReal = 2 * ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q := by
      intro q hq
      have hq2 : 2 ≤ q := le_trans hN₀ (Finset.mem_Icc.mp hq).1
      have hnn : 0 ≤ 2 * ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q :=
        mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (hψ_pos q).le
      rw [volume_Aset_eq hq2 (hψ_le q), ENNReal.toReal_ofReal hnn]
    rw [Finset.sum_congr rfl hterm]
    have hsum_eq : (∑ q ∈ I, 2 * ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q) =
        2 * ∑ q ∈ I, ((Nat.totient q : ℝ) / (q : ℝ)) * ψ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_eq]
    have habel := abel_sum_totient (fun n => (hψ_pos n).le) hψ_anti (by omega : 1 ≤ N₀) hN
    dsimp [S, I] at hS1 ⊢
    linarith
  have hZsq_pw : ∀ x : ℝ, (Z x) ^ 2 =
      ∑ r ∈ I, ∑ s ∈ I, (Aset ψ r ∩ Aset ψ s).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    dsimp [Z, ind]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hr : x ∈ Aset ψ r <;> by_cases hs : x ∈ Aset ψ s <;> simp [hr, hs]
  have hinter_int : ∀ r ∈ I, ∀ s ∈ I,
      Integrable ((Aset ψ r ∩ Aset ψ s).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
    intro r hr s _
    rw [integrable_indicator_iff ((measurableSet_Aset ψ r).inter (measurableSet_Aset ψ s))]
    refine integrableOn_const ?_
    have hle : volume (Aset ψ r ∩ Aset ψ s) ≤ volume (Set.Ico (0 : ℝ) 1) :=
      measure_mono (Set.inter_subset_left.trans
        (Aset_subset_Ico (le_trans hN₀ (Finset.mem_Icc.mp hr).1) (hψ_le r)))
    rw [Real.volume_Ico] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hZsq_int : Integrable (fun x => (Z x) ^ 2) volume := by
    have heq : (fun x => (Z x) ^ 2) = fun x =>
        ∑ r ∈ I, ∑ s ∈ I, (Aset ψ r ∩ Aset ψ s).indicator (fun _ => (1 : ℝ)) x := funext hZsq_pw
    rw [heq]
    exact integrable_finsetSum I fun r hr => integrable_finsetSum I fun s hs => hinter_int r hr s hs
  have hZsq_upper : ∫ x, (Z x) ^ 2 ≤ 9 * S ^ 2 := by
    have heq : (fun x => (Z x) ^ 2) = fun x =>
        ∑ r ∈ I, ∑ s ∈ I, (Aset ψ r ∩ Aset ψ s).indicator (fun _ => (1 : ℝ)) x := funext hZsq_pw
    rw [heq, integral_finsetSum I (fun r hr => integrable_finsetSum I fun s hs => hinter_int r hr s hs)]
    have h1 : ∀ r ∈ I,
        (∫ x, ∑ s ∈ I, (Aset ψ r ∩ Aset ψ s).indicator (fun _ => (1 : ℝ)) x) =
          ∑ s ∈ I, (volume (Aset ψ r ∩ Aset ψ s)).toReal := by
      intro r hr
      rw [integral_finsetSum I (fun s hs => hinter_int r hr s hs)]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact integral_indicator_one ((measurableSet_Aset ψ r).inter (measurableSet_Aset ψ s))
    rw [Finset.sum_congr rfl h1]
    have hpair : ∀ r ∈ I, ∀ s ∈ I,
        (volume (Aset ψ r ∩ Aset ψ s)).toReal ≤
          (if r = s then 2 * ψ r else 8 * ψ r * ψ s) := by
      intro r hr s hs
      have hr2 : 2 ≤ r := le_trans hN₀ (Finset.mem_Icc.mp hr).1
      have hs2 : 2 ≤ s := le_trans hN₀ (Finset.mem_Icc.mp hs).1
      by_cases hrs : r = s
      · subst hrs
        have hnn : 0 ≤ 2 * ((Nat.totient r : ℝ) / (r : ℝ)) * ψ r :=
          mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (hψ_pos r).le
        rw [if_pos rfl, Set.inter_self, volume_Aset_eq hr2 (hψ_le r),
          ENNReal.toReal_ofReal hnn]
        have htot : (Nat.totient r : ℝ) / (r : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast (by omega : 0 < r))).mpr (by exact_mod_cast Nat.totient_le r)
        nlinarith [hψ_pos r]
      · rw [if_neg hrs]
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · have hle := volume_Aset_inter_le hr2 hlt (hψ_pos s) (hψ_anti hlt.le)
          have hnn : 0 ≤ 8 * ψ r * ψ s :=
            mul_nonneg (mul_nonneg (by norm_num) (hψ_pos r).le) (hψ_pos s).le
          calc (volume (Aset ψ r ∩ Aset ψ s)).toReal
              ≤ (ENNReal.ofReal (8 * ψ r * ψ s)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = 8 * ψ r * ψ s := ENNReal.toReal_ofReal hnn
        · rw [Set.inter_comm]
          have hle := volume_Aset_inter_le hs2 hgt (hψ_pos r) (hψ_anti hgt.le)
          have hnn : 0 ≤ 8 * ψ s * ψ r :=
            mul_nonneg (mul_nonneg (by norm_num) (hψ_pos s).le) (hψ_pos r).le
          calc (volume (Aset ψ s ∩ Aset ψ r)).toReal
              ≤ (ENNReal.ofReal (8 * ψ s * ψ r)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = 8 * ψ r * ψ s := by rw [ENNReal.toReal_ofReal hnn]; ring
    have hsum_le : (∑ r ∈ I, ∑ s ∈ I, (volume (Aset ψ r ∩ Aset ψ s)).toReal) ≤
        ∑ r ∈ I, ∑ s ∈ I, (if r = s then 2 * ψ r else 8 * ψ r * ψ s) :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hpair r hr s hs
    have hsplit_bound : (∑ r ∈ I, ∑ s ∈ I, (if r = s then 2 * ψ r else 8 * ψ r * ψ s)) ≤
        2 * S + 8 * S ^ 2 := by
      have hterm : ∀ r ∈ I, ∀ s ∈ I,
          (if r = s then 2 * ψ r else 8 * ψ r * ψ s) ≤
            (if r = s then 2 * ψ r else 0) + 8 * ψ r * ψ s := by
        intro r _ s _
        split_ifs
        · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hψ_pos r).le) (hψ_pos s).le]
        · linarith
      calc (∑ r ∈ I, ∑ s ∈ I, (if r = s then 2 * ψ r else 8 * ψ r * ψ s))
          ≤ ∑ r ∈ I, ∑ s ∈ I, ((if r = s then 2 * ψ r else 0) + 8 * ψ r * ψ s) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hterm r hr s hs
        _ = (∑ r ∈ I, ∑ s ∈ I, if r = s then 2 * ψ r else 0) +
            (∑ r ∈ I, ∑ s ∈ I, 8 * ψ r * ψ s) := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * S + 8 * S ^ 2 := by
            congr 1
            · have hdiag : ∀ r ∈ I, (∑ s ∈ I, if r = s then 2 * ψ r else 0) = 2 * ψ r := by
                intro r hr; simp [hr]
              rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
            · dsimp [S]
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
    nlinarith [hS2]
  -- Elementary Cauchy–Schwarz without division: ∫ (A₀ * indU - B * Z)^2 ≥ 0
  let A₀ : ℝ := 9 * S ^ 2
  let B : ℝ := ∫ x, Z x
  let C : ℝ := (volume U).toReal
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; nlinarith [hS2]
  have hpw_cs : ∀ x : ℝ, (A₀ * indU x - B * Z x) ^ 2 =
      A₀ ^ 2 * indU x - 2 * A₀ * B * Z x + B ^ 2 * (Z x) ^ 2 := by
    intro x
    by_cases hx : x ∈ U
    · have hindU_x : indU x = 1 := Set.indicator_of_mem hx _
      rw [hindU_x]; ring
    · have hindU_x : indU x = 0 := Set.indicator_of_notMem hx _
      have hZx : Z x = 0 := by
        dsimp [Z, ind]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hxq : x ∉ Aset ψ q := fun h => hx (Set.mem_biUnion hq h)
        exact Set.indicator_of_notMem hxq _
      rw [hindU_x, hZx]; ring
  have hcs_nonneg : 0 ≤ A₀ ^ 2 * C - 2 * A₀ * B ^ 2 + B ^ 2 * (∫ x, (Z x) ^ 2) := by
    have h0 : 0 ≤ ∫ x, (A₀ * indU x - B * Z x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have heq : (fun x => (A₀ * indU x - B * Z x) ^ 2) =
        fun x => A₀ ^ 2 * indU x - 2 * A₀ * B * Z x + B ^ 2 * (Z x) ^ 2 := funext hpw_cs
    rw [heq] at h0
    have hi1 : Integrable (fun x => A₀ ^ 2 * indU x) volume := hindU_int.const_mul _
    have hi2 : Integrable (fun x => 2 * A₀ * B * Z x) volume := hZ_int.const_mul _
    have hi12 : Integrable (fun x => A₀ ^ 2 * indU x - 2 * A₀ * B * Z x) volume := hi1.sub hi2
    have hi3 : Integrable (fun x => B ^ 2 * (Z x) ^ 2) volume := hZsq_int.const_mul _
    rw [integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at h0
    have hindU_eq : ∫ x, indU x = C := by
      dsimp [indU, C]
      exact integral_indicator_one hU_meas
    rw [hindU_eq] at h0
    dsimp [B] at h0 ⊢
    linarith
  have hC_ge : 1 / 36 ≤ C := by
    have h1 : 0 ≤ A₀ ^ 2 * C - A₀ * B ^ 2 := by
      have : B ^ 2 * (∫ x, (Z x) ^ 2) ≤ B ^ 2 * A₀ :=
        mul_le_mul_of_nonneg_left hZsq_upper (sq_nonneg B)
      linarith
    have h2 : B ^ 2 ≤ A₀ * C := by nlinarith
    have hB_sq : (S / 2) ^ 2 ≤ B ^ 2 := by nlinarith [hZ_lower, hS2]
    dsimp [A₀] at h2
    have hS_pos : 0 < S ^ 2 := by nlinarith [hS2]
    nlinarith
  have hvol_eq : ENNReal.ofReal C = volume U := ENNReal.ofReal_toReal hU_fin
  rw [← hvol_eq]
  exact ENNReal.ofReal_le_ofReal hC_ge

private lemma volume_limsupA_ge {ψ : ℕ → ℝ}
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_anti : Antitone ψ) (hψ_le : ∀ n, ψ n ≤ 1 / 4)
    (hψ_div : ¬ Summable ψ) :
    ENNReal.ofReal (1 / 36) ≤ volume (limsupA ψ) := by
  let B : ℕ → Set ℝ := fun N₀ => ⋃ q ≥ max N₀ 2, Aset ψ q
  have hB_anti : Antitone B := by
    intro a b hab x hx
    simp only [B, Set.mem_iUnion] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨q, le_trans (max_le_max_right 2 hab) hq, hxq⟩
  have hB_meas : ∀ N₀, NullMeasurableSet (B N₀) volume := fun N₀ =>
    (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_Aset ψ q).nullMeasurableSet
  have hB_fin : ∃ N₀, volume (B N₀) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    have hsub : B 0 ⊆ Set.Ico (0 : ℝ) 1 := by
      intro x hx
      simp only [B, Set.mem_iUnion] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      exact Aset_subset_Ico (le_trans (le_max_right 0 2) hq) (hψ_le q) hxq
    have hle : volume (B 0) ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hsub
    rw [Real.volume_Ico] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hinter : volume (limsupA ψ) = ⨅ N₀, volume (B N₀) :=
    hB_anti.measure_iInter hB_meas hB_fin
  rw [hinter]
  refine le_iInf fun N₀ => ?_
  let M₀ : ℕ := max N₀ 2
  have hM₀ : 2 ≤ M₀ := le_max_right N₀ 2
  have htend : Tendsto (fun n => ∑ q ∈ Finset.range n, ψ q) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (hψ_pos n).le)).mp hψ_div
  let target : ℝ := (∑ q ∈ Finset.range M₀, ψ q) + max (4 * (M₀ : ℝ) * ψ M₀) 4
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htend target).exists_forall_of_atTop
  let N : ℕ := max K (M₀ + 1)
  have hN_ge : M₀ ≤ N := by dsimp [N]; omega
  have hK_le : K ≤ N := le_max_left K (M₀ + 1)
  have hsum_N : target ≤ ∑ q ∈ Finset.range (N + 1), ψ q :=
    hK (N + 1) (by omega)
  have hsplit_sum : (∑ q ∈ Finset.range (N + 1), ψ q) =
      (∑ q ∈ Finset.range M₀, ψ q) + (∑ q ∈ Finset.Icc M₀ N, ψ q) := by
    have hdisj : Disjoint (Finset.range M₀) (Finset.Icc M₀ N) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_range, Finset.mem_Icc] at hq1 hq2; omega
    have hunion : Finset.range M₀ ∪ Finset.Icc M₀ N = Finset.range (N + 1) := by
      ext q; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hS_ge : max (4 * (M₀ : ℝ) * ψ M₀) 4 ≤ ∑ q ∈ Finset.Icc M₀ N, ψ q := by
    dsimp [target] at hsum_N; linarith
  have hfin_ge := volume_finite_union_ge hψ_pos hψ_anti hψ_le hM₀ hN_ge
    (le_trans (le_max_left _ _) hS_ge) (le_trans (le_max_right _ _) hS_ge)
  have hsub_B : (⋃ q ∈ Finset.Icc M₀ N, Aset ψ q) ⊆ B N₀ := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨q, hq, hxq⟩ := hx
    simp only [B, Set.mem_iUnion]
    exact ⟨q, (Finset.mem_Icc.mp hq).1, hxq⟩
  exact hfin_ge.trans (measure_mono hsub_B)

/-! ### Section 4: Dyadic scaling, maximal dyadic open decomposition, and full measure -/

private def dyad (k : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)

private lemma volume_dyad (k : ℕ) (j : ℤ) :
    volume (dyad k j) = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
  dsimp [dyad]
  rw [Real.volume_Ico]
  congr 1
  have hpos : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma dyad_nested_of_nonempty {k₁ k₂ : ℕ} {j₁ j₂ : ℤ} (hk : k₁ ≤ k₂)
    (hne : (dyad k₁ j₁ ∩ dyad k₂ j₂).Nonempty) :
    dyad k₂ j₂ ⊆ dyad k₁ j₁ := by
  obtain ⟨x, hx1, hx2⟩ := hne
  dsimp [dyad] at hx1 hx2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2k₁ : (0 : ℝ) < (2 : ℝ) ^ k₁ := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2sum : (2 : ℝ) ^ (k₁ + d) = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ d := pow_add 2 k₁ d
  have h1l : (j₁ : ℝ) * (2 : ℝ) ^ d ≤ x * (2 : ℝ) ^ (k₁ + d) := by
    have := (div_le_iff₀ h2k₁).mp hx1.1
    rw [h2sum]; nlinarith
  have h1u : x * (2 : ℝ) ^ (k₁ + d) < ((j₁ : ℝ) + 1) * (2 : ℝ) ^ d := by
    have := (lt_div_iff₀ h2k₁).mp hx1.2
    rw [h2sum]; nlinarith
  have h2l : (j₂ : ℝ) ≤ x * (2 : ℝ) ^ (k₁ + d) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k₁ + d))).mp hx2.1
  have h2u : x * (2 : ℝ) ^ (k₁ + d) < (j₂ : ℝ) + 1 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k₁ + d))).mp hx2.2
  have hj_low_R : (j₁ : ℝ) * (2 : ℝ) ^ d < (j₂ : ℝ) + 1 := lt_of_le_of_lt h1l h2u
  have hj_hi_R : (j₂ : ℝ) < ((j₁ : ℝ) + 1) * (2 : ℝ) ^ d := lt_of_le_of_lt h2l h1u
  have hj_low : j₁ * (2 : ℤ) ^ d ≤ j₂ := by
    have hlt : j₁ * (2 : ℤ) ^ d < j₂ + 1 := by exact_mod_cast hj_low_R
    omega
  have hj_hi : j₂ + 1 ≤ (j₁ + 1) * (2 : ℤ) ^ d := by
    have hlt : j₂ < (j₁ + 1) * (2 : ℤ) ^ d := by exact_mod_cast hj_hi_R
    omega
  intro y hy
  dsimp [dyad] at hy ⊢
  have hyl : (j₂ : ℝ) ≤ y * (2 : ℝ) ^ (k₁ + d) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k₁ + d))).mp hy.1
  have hyu : y * (2 : ℝ) ^ (k₁ + d) < (j₂ : ℝ) + 1 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k₁ + d))).mp hy.2
  have hlow_R : (j₁ : ℝ) * (2 : ℝ) ^ d ≤ (j₂ : ℝ) := by exact_mod_cast hj_low
  have hhi_R : (j₂ : ℝ) + 1 ≤ ((j₁ : ℝ) + 1) * (2 : ℝ) ^ d := by exact_mod_cast hj_hi
  constructor
  · rw [div_le_iff₀ h2k₁]; rw [h2sum] at hyl; nlinarith
  · rw [lt_div_iff₀ h2k₁]; rw [h2sum] at hyu; nlinarith

private lemma dyad_disjoint_same_level {k : ℕ} {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (dyad k j₁) (dyad k j₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  dsimp [dyad] at hx1 hx2
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1l := (div_le_iff₀ h2k).mp hx1.1
  have h1u := (lt_div_iff₀ h2k).mp hx1.2
  have h2l := (div_le_iff₀ h2k).mp hx2.1
  have h2u := (lt_div_iff₀ h2k).mp hx2.2
  have hlt1 : j₁ < j₂ + 1 := by exact_mod_cast (lt_of_le_of_lt h1l h2u)
  have hlt2 : j₂ < j₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h2l h1u)
  omega

private lemma volume_compl_inter_dyad_le {ψ : ℕ → ℝ}
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_anti : Antitone ψ) (hψ_div : ¬ Summable ψ)
    (k : ℕ) (j : ℤ) :
    let E : Set ℝ := {α | ∀ start : ℕ, ∃ q ≥ start, ∃ p : ℤ, |(q : ℝ) * α - (p : ℝ)| < ψ q}
    volume (Eᶜ ∩ dyad k j) ≤ ENNReal.ofReal (35 / 36) * volume (dyad k j) := by
  intro E
  let m : ℕ := 2 ^ k
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmR_eq : (m : ℝ) = (2 : ℝ) ^ k := by dsimp [m]; push_cast; rfl
  let φ : ℕ → ℝ := fun r => min (ψ (m * r)) (1 / 4)
  have hφ_pos : ∀ r, 0 < φ r := fun r => lt_min (hψ_pos _) (by norm_num)
  have hφ_anti : Antitone φ := fun a b hab =>
    min_le_min (hψ_anti (Nat.mul_le_mul_left m hab)) le_rfl
  have hφ_le : ∀ r, φ r ≤ 1 / 4 := fun r => min_le_right _ _
  have hφ_div : ¬ Summable φ := by
    intro hsum
    have hstride : ¬ Summable (fun r => ψ (m * r)) :=
      OMA.R_mo_508456_R1.stride_diverges ψ (fun n => (hψ_pos n).le) hψ_anti hψ_div m hm_pos
    have htend0 : Tendsto φ atTop (nhds 0) := hsum.tendsto_atTop_zero
    have hev : ∀ᶠ r in atTop, φ r < 1 / 4 := htend0.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    have heq : ∀ r ≥ R, ψ (m * r) = φ r := by
      intro r hr
      have hlt : min (ψ (m * r)) (1 / 4) < 1 / 4 := hR r hr
      have hlt' : ψ (m * r) < 1 / 4 :=
        lt_of_not_ge fun hge => lt_irrefl _ (by rwa [min_eq_right hge] at hlt)
      exact (min_eq_left hlt'.le).symm
    apply hstride
    rw [← summable_nat_add_iff R] at hsum ⊢
    exact hsum.congr fun r => (heq (r + R) (Nat.le_add_left R r)).symm
  have hlim_ge : ENNReal.ofReal (1 / 36) ≤ volume (limsupA φ) :=
    volume_limsupA_ge hφ_pos hφ_anti hφ_le hφ_div
  have hlim_sub : limsupA φ ⊆ Set.Ico (0 : ℝ) 1 := by
    intro y hy
    simp only [limsupA, Set.mem_iInter, Set.mem_iUnion] at hy
    obtain ⟨q, hq, hyq⟩ := hy 0
    exact Aset_subset_Ico (le_trans (le_max_right 0 2) hq) (hφ_le q) hyq
  let T : ℝ → ℝ := fun α => (m : ℝ) * α - (j : ℝ)
  have hpull_sub : T ⁻¹' (limsupA φ) ⊆ E ∩ dyad k j := by
    intro α hα
    have hT_mem : T α ∈ limsupA φ := hα
    have hT_Ico : T α ∈ Set.Ico (0 : ℝ) 1 := hlim_sub hT_mem
    constructor
    · intro start
      simp only [limsupA, Set.mem_iInter, Set.mem_iUnion] at hT_mem
      obtain ⟨r, hr, hTr⟩ := hT_mem start
      have hr2 : 2 ≤ r := le_trans (le_max_right start 2) hr
      have hr_start : start ≤ r := le_trans (le_max_left start 2) hr
      simp only [Aset, Set.mem_iUnion] at hTr
      obtain ⟨a, _, hTra⟩ := hTr
      have habs := (mem_arc_iff (by omega : 1 ≤ r) (T α)).mp hTra
      refine ⟨m * r, le_trans hr_start (Nat.le_mul_of_pos_left r hm_pos), (a : ℤ) + (r : ℤ) * j, ?_⟩
      have hid : ((m * r : ℕ) : ℝ) * α - (((a : ℤ) + (r : ℤ) * j : ℤ) : ℝ) =
          (r : ℝ) * T α - (a : ℝ) := by
        dsimp [T]; push_cast; ring
      rw [hid]
      exact habs.trans_le (min_le_left _ _)
    · dsimp [dyad, T] at hT_Ico ⊢
      rw [← hmR_eq]
      constructor
      · rw [div_le_iff₀ hmR_pos]; linarith [hT_Ico.1]
      · rw [lt_div_iff₀ hmR_pos]; linarith [hT_Ico.2]
  have hpull_vol : volume (T ⁻¹' (limsupA φ)) =
      ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) * volume (limsupA φ) := by
    have hcomp : T ⁻¹' (limsupA φ) = ((m : ℝ) * ·) ⁻¹' ((· + (-(j : ℝ))) ⁻¹' (limsupA φ)) := by
      ext α; simp [T, sub_eq_add_neg]
    rw [hcomp, Real.volume_preimage_mul_left hmR_pos.ne', measure_preimage_add_right,
      abs_of_pos (inv_pos.mpr hmR_pos), hmR_eq]
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ start : ℕ, ⋃ q ≥ start, ⋃ p : ℤ,
        {α : ℝ | |(q : ℝ) * α - (p : ℝ)| < ψ q} := by
      ext α; simp [E]
    rw [hEq]
    refine MeasurableSet.iInter fun start => MeasurableSet.iUnion fun q =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun p => ?_
    exact (isOpen_lt (continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_const).measurableSet
  have hE_inter_ge : ENNReal.ofReal (1 / 36) * volume (dyad k j) ≤ volume (E ∩ dyad k j) := by
    calc ENNReal.ofReal (1 / 36) * volume (dyad k j)
        = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) * ENNReal.ofReal (1 / 36) := by
          rw [volume_dyad, mul_comm]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) * volume (limsupA φ) := by gcongr
      _ = volume (T ⁻¹' (limsupA φ)) := hpull_vol.symm
      _ ≤ volume (E ∩ dyad k j) := measure_mono hpull_sub
  have hsum_dyad : volume (E ∩ dyad k j) + volume (Eᶜ ∩ dyad k j) = volume (dyad k j) := by
    rw [Set.inter_comm E (dyad k j), Set.inter_comm Eᶜ (dyad k j)]
    exact measure_inter_add_sdiff (dyad k j) hE_meas
  have hdyad_fin : volume (dyad k j) ≠ ⊤ := by
    rw [volume_dyad]; exact ENNReal.ofReal_ne_top
  have hadd_one : ENNReal.ofReal (1 / 36) * volume (dyad k j) +
      ENNReal.ofReal (35 / 36) * volume (dyad k j) = volume (dyad k j) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h1 : ENNReal.ofReal (1 / 36) * volume (dyad k j) + volume (Eᶜ ∩ dyad k j) ≤
      ENNReal.ofReal (1 / 36) * volume (dyad k j) + ENNReal.ofReal (35 / 36) * volume (dyad k j) :=
    calc ENNReal.ofReal (1 / 36) * volume (dyad k j) + volume (Eᶜ ∩ dyad k j)
        ≤ volume (E ∩ dyad k j) + volume (Eᶜ ∩ dyad k j) := add_le_add hE_inter_ge le_rfl
      _ = volume (dyad k j) := hsum_dyad
      _ = ENNReal.ofReal (1 / 36) * volume (dyad k j) + ENNReal.ofReal (35 / 36) * volume (dyad k j) :=
          hadd_one.symm
  have hfin1 : ENNReal.ofReal (1 / 36) * volume (dyad k j) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdyad_fin
  exact (ENNReal.add_le_add_iff_left hfin1).mp h1

private lemma volume_compl_inter_isOpen_le {ψ : ℕ → ℝ}
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_anti : Antitone ψ) (hψ_div : ¬ Summable ψ)
    {U : Set ℝ} (hU : IsOpen U) :
    let E : Set ℝ := {α | ∀ start : ℕ, ∃ q ≥ start, ∃ p : ℤ, |(q : ℝ) * α - (p : ℝ)| < ψ q}
    volume (Eᶜ ∩ U) ≤ ENNReal.ofReal (35 / 36) * volume U := by
  intro E
  classical
  let G : Set (ℕ × ℤ) :=
    {p | dyad p.1 p.2 ⊆ U ∧ ∀ k' < p.1, ∀ j' : ℤ, dyad p.1 p.2 ⊆ dyad k' j' → ¬ dyad k' j' ⊆ U}
  have hU_eq : U = ⋃ p ∈ G, dyad p.1 p.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      have hex : ∃ k : ℕ, ∃ j : ℤ, x ∈ dyad k j ∧ dyad k j ⊆ U := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2))
          (by norm_num : (1 / 2 : ℝ) < 1)
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hstep : 1 / (2 : ℝ) ^ k < ε / 2 := by simpa [one_div, inv_pow] using hk
        let j : ℤ := ⌊x * (2 : ℝ) ^ k⌋
        refine ⟨k, j, ?_, ?_⟩
        · dsimp [dyad, j]
          exact ⟨(div_le_iff₀ h2k).mpr (Int.floor_le _), (lt_div_iff₀ h2k).mpr (Int.lt_floor_add_one _)⟩
        · intro y hy
          apply hball
          rw [Metric.mem_ball, Real.dist_eq]
          dsimp [dyad, j] at hy
          have hxl : (j : ℝ) / (2 : ℝ) ^ k ≤ x := (div_le_iff₀ h2k).mpr (Int.floor_le _)
          have hxu : x < ((j : ℝ) + 1) / (2 : ℝ) ^ k := (lt_div_iff₀ h2k).mpr (Int.lt_floor_add_one _)
          have hlen : ((j : ℝ) + 1) / (2 : ℝ) ^ k - (j : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by
            field_simp [h2k.ne']; ring
          rw [abs_lt]
          constructor <;> linarith [hy.1, hy.2]
      let k₀ : ℕ := Nat.find hex
      have hk₀ : ∃ j : ℤ, x ∈ dyad k₀ j ∧ dyad k₀ j ⊆ U := Nat.find_spec hex
      obtain ⟨j₀, hx₀, hsub₀⟩ := hk₀
      refine Set.mem_biUnion (x := (k₀, j₀)) ?_ hx₀
      refine ⟨hsub₀, fun k' hk' j' hnest hsub' => ?_⟩
      exact Nat.find_min hex hk' ⟨j', hnest hx₀, hsub'⟩
    · intro hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      exact hp.1 hxp
  have hdisj : G.PairwiseDisjoint (fun p : ℕ × ℤ => dyad p.1 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (dyad p₁.1 p₁.2) (dyad p₂.1 p₂.2)
    rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hne' : (dyad p₁.1 p₁.2 ∩ dyad p₂.1 p₂.2).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hne_int
      have hnest := dyad_nested_of_nonempty hlt.le hne'
      exact hp₂.2 p₁.1 hlt p₁.2 hnest hp₁.1
    · have hj_ne : p₁.2 ≠ p₂.2 := fun hj => hne (Prod.ext heq hj)
      rw [heq]
      exact dyad_disjoint_same_level hj_ne
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hne' : (dyad p₂.1 p₂.2 ∩ dyad p₁.1 p₁.2).Nonempty := by
        rw [Set.inter_comm]; exact Set.nonempty_iff_ne_empty.mpr hne_int
      have hnest := dyad_nested_of_nonempty hgt.le hne'
      exact hp₁.2 p₂.1 hgt p₂.2 hnest hp₂.1
  have hvol_U : volume U = ∑' p : G, volume (dyad p.1.1 p.1.2) := by
    have heq : U = ⋃ p : G, dyad p.1.1 p.1.2 := by
      rw [hU_eq]; ext x; simp
    rw [heq, measure_iUnion]
    · intro p₁ p₂ hne
      exact hdisj p₁.2 p₂.2 (fun h => hne (Subtype.ext h))
    · intro p; exact measurableSet_Ico
  have hvol_EcU : volume (Eᶜ ∩ U) = ∑' p : G, volume (Eᶜ ∩ dyad p.1.1 p.1.2) := by
    have heq : Eᶜ ∩ U = ⋃ p : G, (Eᶜ ∩ dyad p.1.1 p.1.2) := by
      rw [hU_eq]; ext x; simp
    have hE_meas : MeasurableSet E := by
      have hEq : E = ⋂ start : ℕ, ⋃ q ≥ start, ⋃ p : ℤ,
          {α : ℝ | |(q : ℝ) * α - (p : ℝ)| < ψ q} := by
        ext α; simp [E]
      rw [hEq]
      refine MeasurableSet.iInter fun start => MeasurableSet.iUnion fun q =>
        MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun p => ?_
      exact (isOpen_lt (continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const))
        continuous_const).measurableSet
    rw [heq, measure_iUnion]
    · intro p₁ p₂ hne
      exact (hdisj p₁.2 p₂.2 (fun h => hne (Subtype.ext h))).mono
        Set.inter_subset_right Set.inter_subset_right
    · intro p; exact hE_meas.compl.inter measurableSet_Ico
  rw [hvol_EcU, hvol_U, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun p =>
    volume_compl_inter_dyad_le hψ_pos hψ_anti hψ_div p.1.1 p.1.2

/-! ### Section 5: Main theorem -/

private theorem main_proof : OMA.R_mo_508456_R1.H1 := by
  intro ψ hψ_pos hψ_anti hψ_div
  let E : Set ℝ := {α | ∀ start : ℕ, ∃ q ≥ start, ∃ p : ℤ, |(q : ℝ) * α - (p : ℝ)| < ψ q}
  change ∀ᵐ α : ℝ ∂volume, α ∈ E
  rw [ae_iff]
  change volume Eᶜ = 0
  have hblock : ∀ R : ℕ, volume (Eᶜ ∩ Set.Icc (-(R : ℝ)) (R : ℝ)) = 0 := by
    intro R
    let F : Set ℝ := Eᶜ ∩ Set.Icc (-(R : ℝ)) (R : ℝ)
    have hF_fin : volume F ≠ ⊤ := by
      have hle : volume F ≤ volume (Set.Icc (-(R : ℝ)) (R : ℝ)) :=
        measure_mono Set.inter_subset_right
      rw [Real.volume_Icc] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    by_contra hpos
    have hF_pos : 0 < volume F := pos_iff_ne_zero.mpr hpos
    have hlt : volume F < ENNReal.ofReal (36 / 35) * volume F := by
      have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (36 / 35) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
      calc volume F = volume F * 1 := (mul_one _).symm
        _ < volume F * ENNReal.ofReal (36 / 35) :=
          ENNReal.mul_lt_mul_right hF_pos.ne' hF_fin h1
        _ = ENNReal.ofReal (36 / 35) * volume F := mul_comm _ _
    obtain ⟨U, hFU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt F _ hlt
    have h1 : volume F ≤ ENNReal.ofReal (35 / 36) * volume U := by
      calc volume F ≤ volume (Eᶜ ∩ U) :=
            measure_mono (Set.subset_inter Set.inter_subset_left hFU)
        _ ≤ ENNReal.ofReal (35 / 36) * volume U :=
            volume_compl_inter_isOpen_le hψ_pos hψ_anti hψ_div hU_open
    have h2 : ENNReal.ofReal (35 / 36) * volume U < volume F := by
      have h35_ne0 : ENNReal.ofReal (35 / 36) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
      calc ENNReal.ofReal (35 / 36) * volume U
          = volume U * ENNReal.ofReal (35 / 36) := mul_comm _ _
        _ < (ENNReal.ofReal (36 / 35) * volume F) * ENNReal.ofReal (35 / 36) :=
            ENNReal.mul_lt_mul_left h35_ne0 ENNReal.ofReal_ne_top hU_lt
        _ = (ENNReal.ofReal (35 / 36) * ENNReal.ofReal (36 / 35)) * volume F := by ring
        _ = volume F := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    exact lt_irrefl _ (lt_of_le_of_lt h1 h2)
  have hcov : Eᶜ = ⋃ R : ℕ, (Eᶜ ∩ Set.Icc (-(R : ℝ)) (R : ℝ)) := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hα
      obtain ⟨R, hR⟩ := exists_nat_ge |α|
      refine ⟨R, hα, ?_, ?_⟩
      · linarith [(abs_le.mp hR).1]
      · exact (abs_le.mp hR).2
    · rintro ⟨_, hα, _⟩; exact hα
  rw [hcov]
  exact measure_iUnion_null hblock

end OMA.P_mo_508456_R1_H1

theorem OMA.solution : OMA.R_mo_508456_R1.H1 :=
  OMA.P_mo_508456_R1_H1.main_proof
