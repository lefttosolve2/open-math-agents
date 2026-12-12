import OMAStatements.S_oeis_a332847

-- Reduction oeis-a332847.R1 of oeis-a332847.
-- Credit: @para1lel
-- Fermat divisors from Wilfrid Keller's table at http://www.prothsearch.com/fermat.html.

namespace OMA.R_oeis_a332847_R1

open OMA.S_oeis_a332847

private theorem predecessor_dvd {n i : ℕ} (hi : i < n) :
    Nat.fermatNumber i ∣ Nat.fermatNumber n - 2 := by
  rw [← Nat.prod_fermatNumber]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)

private theorem predecessor_not_prime {n : ℕ} (hn : 2 ≤ n) :
    ¬ (2 ^ (2 ^ n) - 1).Prime := by
  have hd : 3 ∣ 2 ^ (2 ^ n) - 1 := by
    simpa [Nat.fermatNumber] using predecessor_dvd (i := 0) (show 0 < n by omega)
  have hlo := Nat.fermatNumber_mono hn
  change 17 ≤ (2 ^ (2 ^ n) : ℕ) + 1 at hlo
  exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)

/-- Every index has a qualifying multiplier. For n ≥ 2, Dirichlet gives one congruent to 2 modulo 5. -/
theorem qualifying_exists (n : ℕ) : ∃ k : ℕ, qualifies n k := by
  rcases n with _ | n
  · exact ⟨1, by unfold qualifies; decide⟩
  rcases n with _ | n
  · exact ⟨4, by unfold qualifies; decide⟩
  let i := n + 2
  let T : ℕ := 2 ^ (2 ^ i)
  let D := T - 2
  let a₀ := 2 * D + 1
  have hT : 16 ≤ T := by
    have h := Nat.fermatNumber_mono (show 2 ≤ i by omega)
    change 17 ≤ T + 1 at h
    omega
  have hD : D + 2 = T := Nat.sub_add_cancel (by omega)
  have hDpos : 0 < D := by omega
  have h5 : 5 ∣ D + 1 := by
    have hd := predecessor_dvd (i := 1) (show 1 < i by omega)
    change 5 ∣ T + 1 - 2 at hd
    convert hd using 1; omega
  have hmod := Nat.mod_eq_zero_of_dvd h5
  have hDmod : D % 5 = 4 := by omega
  have hca : a₀.Coprime D := by
    dsimp [a₀]
    exact (Nat.coprime_mul_right_add_left 1 D 2).mpr (Nat.coprime_one_left D)
  have hc5 : a₀.Coprime 5 := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    intro hd
    have hz : a₀ % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
    dsimp [a₀] at hz
    omega
  have hc : a₀.Coprime (5 * D) := hc5.mul_right hca
  obtain ⟨p, hp₀, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq a₀ (by positivity) hc
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hp₀.le).mp hpmod.symm
  let k := 5 * j + 2
  have hk : 0 < k := by dsimp [k]; omega
  have hpk : p = k * D + 1 := by
    have h := Nat.sub_add_cancel hp₀.le
    rw [hj] at h
    dsimp [k, a₀] at *
    rw [Nat.add_mul]
    linarith only [h, show 5 * j * D = 5 * D * j by ac_rfl]
  have he : k * T = k * D + 2 * k := by
    simpa only [Nat.mul_add, Nat.mul_comm k 2] using (congrArg (k * ·) hD).symm
  have he' : k * T + 2 * k = k * (D + 4) := by
    rw [he, Nat.mul_add k D 4]
    omega
  have hkm : k ≡ 2 [MOD 5] := by dsimp [Nat.ModEq, k]; omega
  have hDm : D + 4 ≡ 3 [MOD 5] := by dsimp [Nat.ModEq]; omega
  have hBmod : 1 ≡ k * (D + 4) [MOD 5] := by
    exact (show 1 ≡ 2 * 3 [MOD 5] by decide).trans (hkm.mul hDm).symm
  have hBlt : 5 < k * (D + 4) - 1 := by
    have h := Nat.mul_le_mul_right (D + 4) (show 1 ≤ k by omega)
    rw [one_mul] at h
    omega
  have hB : ¬ (k * (D + 4) - 1).Prime := Nat.not_prime_of_dvd_of_lt
    ((Nat.modEq_iff_dvd' (by omega)).mp hBmod) (by decide) hBlt
  refine ⟨k, ?_⟩
  change qualifies i k
  refine ⟨hk, Or.inl ⟨?_, ?_⟩⟩
  · change (k * T - 2 * k + 1).Prime
    rwa [he, Nat.add_sub_cancel, ← hpk]
  · change ¬ (k * T + 2 * k - 1).Prime
    rwa [he']

/-- For n ≥ 2, the least qualifying multiplier exceeds one exactly when the Fermat number is composite. -/
theorem greater_one_iff {n : ℕ} (hn : 2 ≤ n) : 1 < a n ↔ ¬ (Nat.fermatNumber n).Prime := by
  have hnot := predecessor_not_prime hn
  have hone : qualifies n 1 ↔ (Nat.fermatNumber n).Prime := by
    unfold qualifies Nat.fermatNumber
    have hpos : 0 < (2 : ℕ) ^ n := by positivity
    have hlo : 2 ≤ (2 ^ (2 ^ n) : ℕ) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hpos
    have hleft : (2 : ℕ) ^ (2 ^ n) - 2 + 1 = 2 ^ (2 ^ n) - 1 := by omega
    have hright : (2 : ℕ) ^ (2 ^ n) + 2 - 1 = 2 ^ (2 ^ n) + 1 := by omega
    simp only [one_mul, hleft, hright, hnot, false_and, not_false_eq_true, true_and, false_or,
      Nat.zero_lt_one]
  have hne : {k : ℕ | qualifies n k}.Nonempty := qualifying_exists n
  have ha : qualifies n (a n) := csInf_mem hne
  constructor
  · intro h hf
    have hle : a n ≤ 1 := csInf_le' (s := {k : ℕ | qualifies n k}) (hone.mpr hf)
    omega
  · intro hf
    have hpos := ha.1
    by_contra! hle
    have heq : a n = 1 := by omega
    exact hf (hone.mp (heq ▸ ha))

private def powerResidue (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | n + 1 => powerResidue d n ^ 2 % d

private theorem powerResidue_eq (d n : ℕ) : powerResidue d n = 2 ^ (2 ^ n) % d := by
  induction n with
  | zero => simp [powerResidue]
  | succ n ih =>
    rw [powerResidue, ih, pow_succ (2 : ℕ) n, pow_mul, pow_two, pow_two]
    exact (Nat.mul_mod _ _ _).symm

private def divisors : List (ℕ × ℕ) :=
  [(5, 641), (6, 274177), (7, 59649589127497217), (8, 1238926361552897), (9, 2424833),
    (10, 45592577), (11, 319489), (12, 114689), (13, 2710954639361),
    (14, 116928085873074369829035993834596371340386703423373313), (15, 1214251009),
    (16, 825753601), (17, 31065037602817), (18, 13631489), (19, 70525124609),
    (21, 4485296422913), (22, 64658705994591851009055774868504577), (23, 167772161),
    (25, 25991531462657), (26, 76861124116481), (27, 151413703311361),
    (28, 1766730974551267606529), (29, 2405286912458753), (30, 640126220763137),
    (31, 46931635677864055013377), (32, 25409026523137),
    (36, 2748779069441), (37, 701179711390136401921), (38, 6597069766657), (39, 46179488366593),
    (40, 326895348124320718380574179329), (42, 1529992420282859521), (43, 7482850493766970889994241),
    (48, 2408911986953445595315961857), (52, 74201307460556292097), (55, 4179340454199820289),
    (58, 219055085875300925441), (61, 4057181540151185357230047233), (62, 12857380619375557476353),
    (63, 1328165573307087716353), (64, 2634732075339197803231444993),
    (65, 357393347081793620781479724788482049), (66, 4457323664018586376077313),
    (71, 6450752615599935361908737), (72, 1443765874709062348345951911937),
    (73, 188894659314785808547841), (75, 520961043404985083798310879233),
    (77, 256896736668108699625062401), (81, 5241902353849032101525979137),
    (83, 246947940268608417020015902258307792897), (86, 6195449970597928748332522715641578258433),
    (88, 148481934042154969241780501829489000449),
    (90, 985016348367230226078056532654006730753), (91, 14072902366596202965053244178433),
    (93, 7316007754729683197725441917976577), (94, 76459067246115642538831634131564386844673),
    (96, 8453027931784477309850388309101819121893377),
    (99, 329244355096077565991935730125897729)]

set_option maxRecDepth 10000 in
private theorem divisor_certificate : divisors.all (fun (n, d) =>
    decide (1 < d ∧ d ≤ 2 ^ min (2 ^ n) 512 ∧ (powerResidue d n + 1) % d = 0)) = true := by
  decide +kernel

private theorem certified_composite {n d : ℕ} (hrow : (n, d) ∈ divisors) :
    ¬ (Nat.fermatNumber n).Prime := by
  obtain ⟨hd, hcap, hmod⟩ := of_decide_eq_true (List.all_eq_true.mp divisor_certificate _ hrow)
  rw [powerResidue_eq] at hmod
  have hdiv : d ∣ Nat.fermatNumber n := by
    apply Nat.dvd_of_mod_eq_zero
    unfold Nat.fermatNumber
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d from hd)]
    exact hmod
  have hlt : d < Nat.fermatNumber n := by
    have h := hcap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left (2 ^ n) 512))
    exact h.trans_lt (Nat.lt_succ_self _)
  exact Nat.not_prime_of_dvd_of_lt hdiv hd hlt

private theorem prefix_covered : ∀ n : Fin 33, 4 < n.val → n.val ≠ 20 → n.val ≠ 24 →
    n.val ∈ divisors.map Prod.fst := by
  decide +kernel

private theorem tail_covered : ∀ n ∈ ([36, 37, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66,
    71, 72, 73, 75, 77, 81, 83, 86, 88, 90, 91, 93, 94, 96, 99] : List ℕ),
    n ∈ divisors.map Prod.fst := by
  decide +kernel

/-- The two low Fermat numbers whose published compositeness tests give no known divisor. -/
def H1 : Prop := ¬ (Nat.fermatNumber 20).Prime ∧ ¬ (Nat.fermatNumber 24).Prime

/-- Compositeness for the remaining indices above 32 after the certified factors. -/
def H2 : Prop := ∀ n : ℕ, 33 ≤ n →
  n ∉ ([36, 37, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66,
    71, 72, 73, 75, 77, 81, 83, 86, 88, 90, 91, 93, 94, 96, 99] : List ℕ) →
  ¬ (Nat.fermatNumber n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332847.main := by
  intro h1 h2 n hn
  apply (greater_one_iff (by omega)).mpr
  by_cases h20 : n = 20
  · exact h20 ▸ h1.1
  by_cases h24 : n = 24
  · exact h24 ▸ h1.2
  intro hp
  suffices hcovered : n ∈ divisors.map Prod.fst by
    obtain ⟨⟨_, d⟩, hd, rfl⟩ := List.mem_map.mp hcovered
    exact certified_composite hd hp
  by_cases hsmall : n < 33
  · exact prefix_covered ⟨n, hsmall⟩ hn h20 h24
  · by_contra hnot
    exact h2 n (by omega) (fun h => hnot (tail_covered n h)) hp

end OMA.R_oeis_a332847_R1
