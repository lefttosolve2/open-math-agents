import OMAStatements.S_oeis_a124197
import Mathlib

/-!
# Proof of OEIS A124197 second differences = A001227

Proves that for all `n : ℕ`, `a (n + 2) - 2 * a (n + 1) + a n = a001227 (n + 1)`
by inclusion-exclusion on endpoints and a bijection between good subsets of `{1, ..., n + 2}`
containing both `1` and `n + 2` and odd divisors of `n + 1` (Putnam 2009 B3).
-/

namespace OMA.A124197Proof

open OMA.S_oeis_a124197

private def goodSets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter Good

private def bothEnds (n : ℕ) : Finset (Finset ℕ) :=
  (goodSets (n + 2)).filter fun S => 1 ∈ S ∧ n + 2 ∈ S

private def noFirst (n : ℕ) : Finset (Finset ℕ) :=
  (goodSets (n + 2)).filter fun S => 1 ∉ S

private def noLast (n : ℕ) : Finset (Finset ℕ) :=
  (goodSets (n + 2)).filter fun S => n + 2 ∉ S

private lemma good_shift_sub {S : Finset ℕ} (hS : Good S) (h1 : ∀ x ∈ S, 1 ≤ x) :
    Good (S.image (· - 1)) := by
  intro a ha b hb hab hev
  rw [Finset.mem_image] at ha hb ⊢
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  have hx1 := h1 x hx
  have hy1 := h1 y hy
  have hxy : x < y := by omega
  have hev' : Even (x + y) := by
    rcases hev with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  refine ⟨(x + y) / 2, hS x hx y hy hxy hev', by omega⟩

private lemma good_shift_add {T : Finset ℕ} (hT : Good T) :
    Good (T.image (· + 1)) := by
  intro a ha b hb hab hev
  rw [Finset.mem_image] at ha hb ⊢
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  have hxy : x < y := by omega
  have hev' : Even (x + y) := by
    rcases hev with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  refine ⟨(x + y) / 2, hT x hx y hy hxy hev', by omega⟩

private lemma noLast_eq (n : ℕ) : noLast n = goodSets (n + 1) := by
  ext S
  simp only [noLast, goodSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hsub, hgood⟩, hnot⟩
    refine ⟨fun x hx => ?_, hgood⟩
    have := hsub hx
    have hne : x ≠ n + 2 := fun h => hnot (h ▸ hx)
    omega
  · rintro ⟨hsub, hgood⟩
    refine ⟨⟨fun x hx => ?_, hgood⟩, fun h => ?_⟩
    · have := hsub hx; omega
    · have := hsub h; omega

private lemma card_noFirst (n : ℕ) : (noFirst n).card = a (n + 1) := by
  change (noFirst n).card = (goodSets (n + 1)).card
  refine Finset.card_nbij' (fun S => S.image (· - 1)) (fun T => T.image (· + 1)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [noFirst, goodSets, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc] at hS ⊢
    rcases hS with ⟨⟨hsub, hgood⟩, h1⟩
    refine ⟨?_, good_shift_sub hgood (fun x hx => (hsub hx).1)⟩
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have := hsub hx
    have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
    omega
  · intro T hT
    simp only [noFirst, goodSets, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc] at hT ⊢
    rcases hT with ⟨hsub, hgood⟩
    refine ⟨⟨?_, good_shift_add hgood⟩, ?_⟩
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have := hsub hx
      omega
    · rw [Finset.mem_image]
      rintro ⟨x, hx, hxeq⟩
      have := hsub hx
      omega
  · intro S hS
    simp only [noFirst, goodSets, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc] at hS
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have := hS.1.1 hz
      have hne : z ≠ 1 := fun h => hS.2 (h ▸ hz)
      have : z - 1 + 1 = z := by omega
      rwa [this]
    · intro hx
      have := hS.1.1 hx
      have hne : x ≠ 1 := fun h => hS.2 (h ▸ hx)
      exact ⟨x - 1, ⟨x, hx, rfl⟩, by omega⟩
  · intro T _
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x + 1, ⟨x, hx, rfl⟩, by omega⟩

private lemma card_noFirst_inter_noLast (n : ℕ) : (noFirst n ∩ noLast n).card = a n := by
  change (noFirst n ∩ noLast n).card = (goodSets n).card
  refine Finset.card_nbij' (fun S => S.image (· - 1)) (fun T => T.image (· + 1)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [noFirst, noLast, goodSets, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc] at hS ⊢
    rcases hS with ⟨⟨⟨hsub, hgood⟩, h1⟩, ⟨_, hn2⟩⟩
    refine ⟨?_, good_shift_sub hgood (fun x hx => (hsub hx).1)⟩
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have := hsub hx
    have hne1 : x ≠ 1 := fun h => h1 (h ▸ hx)
    have hne2 : x ≠ n + 2 := fun h => hn2 (h ▸ hx)
    omega
  · intro T hT
    simp only [noFirst, noLast, goodSets, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc] at hT ⊢
    rcases hT with ⟨hsub, hgood⟩
    have hsub' : ∀ y ∈ T.image (· + 1), 1 ≤ y ∧ y ≤ n + 2 := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have := hsub hx
      omega
    have hgood' := good_shift_add hgood
    refine ⟨⟨⟨hsub', hgood'⟩, ?_⟩, ⟨⟨hsub', hgood'⟩, ?_⟩⟩
    · rw [Finset.mem_image]
      rintro ⟨x, hx, hxeq⟩
      have := hsub hx
      omega
    · rw [Finset.mem_image]
      rintro ⟨x, hx, hxeq⟩
      have := hsub hx
      omega
  · intro S hS
    simp only [noFirst, noLast, goodSets, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc] at hS
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have := hS.1.1.1 hz
      have hne : z ≠ 1 := fun h => hS.1.2 (h ▸ hz)
      have : z - 1 + 1 = z := by omega
      rwa [this]
    · intro hx
      have := hS.1.1.1 hx
      have hne : x ≠ 1 := fun h => hS.1.2 (h ▸ hx)
      exact ⟨x - 1, ⟨x, hx, rfl⟩, by omega⟩
  · intro T _
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x + 1, ⟨x, hx, rfl⟩, by omega⟩

private lemma second_diff_eq_bothEnds (n : ℕ) :
    (a (n + 2) : ℤ) - 2 * a (n + 1) + a n = (bothEnds n).card := by
  have hunion : (noFirst n ∪ noLast n) ∪ bothEnds n = goodSets (n + 2) := by
    ext S
    simp only [noFirst, noLast, bothEnds, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (noFirst n ∪ noLast n) (bothEnds n) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [noFirst, noLast, bothEnds, Finset.mem_union, Finset.mem_filter] at h1 h2
    tauto
  have h1 : (noFirst n ∪ noLast n).card + (bothEnds n).card = a (n + 2) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have h2 := Finset.card_union_add_card_inter (noFirst n) (noLast n)
  have hnf := card_noFirst n
  have hnl : (noLast n).card = a (n + 1) := by rw [noLast_eq]; rfl
  have hint := card_noFirst_inter_noLast n
  omega

private def apSet (n d : ℕ) : Finset ℕ :=
  (Finset.range ((n + 1) / d + 1)).image fun k => 1 + k * d

private lemma apSet_mem_bothEnds {n d : ℕ} (hd : d ∈ (n + 1).divisors.filter Odd) :
    apSet n d ∈ bothEnds n := by
  simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, and_true] at hd
  rcases hd with ⟨hdvd, hodd⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  have hmul : (n + 1) / d * d = n + 1 := Nat.div_mul_cancel hdvd
  simp only [bothEnds, goodSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [apSet, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc]
    have hkd : k * d ≤ (n + 1) / d * d := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hk)
    omega
  · intro x hx y hy hxy hev
    simp only [apSet, Finset.mem_image, Finset.mem_range] at hx hy ⊢
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    have hev_mul : Even ((i + j) * d) := by
      rcases hev with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      have : (i + j) * d = i * d + j * d := Nat.add_mul i j d
      omega
    have hev_ij : Even (i + j) := by
      rw [Nat.even_mul] at hev_mul
      exact hev_mul.resolve_right (Nat.not_even_iff_odd.mpr hodd)
    rcases hev_ij with ⟨m, hm⟩
    refine ⟨m, by omega, ?_⟩
    have : (i + j) * d = 2 * (m * d) := by rw [hm, Nat.add_mul]; ring
    have : i * d + j * d = 2 * (m * d) := by rw [← Nat.add_mul, this]
    omega
  · simp only [apSet, Finset.mem_image, Finset.mem_range]
    exact ⟨0, Nat.succ_pos _, by simp⟩
  · simp only [apSet, Finset.mem_image, Finset.mem_range]
    exact ⟨(n + 1) / d, Nat.lt_succ_self _, by omega⟩

private lemma apSet_inj {n d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ (n + 1).divisors.filter Odd) (hd₂ : d₂ ∈ (n + 1).divisors.filter Odd)
    (heq : apSet n d₁ = apSet n d₂) : d₁ = d₂ := by
  have hle : ∀ a b, a ∈ (n + 1).divisors.filter Odd → b ∈ (n + 1).divisors.filter Odd →
      apSet n a = apSet n b → b ≤ a := by
    intro a b ha hb hab
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha hb
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (Nat.succ_pos n)
    have ha_le : a ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) ha.1.1
    have h1a : 1 + a ∈ apSet n a := by
      simp only [apSet, Finset.mem_image, Finset.mem_range]
      refine ⟨1, ?_, by simp⟩
      have : 1 ≤ (n + 1) / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
      omega
    rw [hab] at h1a
    simp only [apSet, Finset.mem_image, Finset.mem_range] at h1a
    rcases h1a with ⟨k, _, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    have : b ≤ k * b := Nat.le_mul_of_pos_left b hk_pos
    omega
  exact le_antisymm (hle d₂ d₁ hd₂ hd₁ heq.symm) (hle d₁ d₂ hd₁ hd₂ heq)

private lemma apSet_surj {n : ℕ} {S : Finset ℕ} (hS : S ∈ bothEnds n) :
    ∃ d ∈ (n + 1).divisors.filter Odd, apSet n d = S := by
  simp only [bothEnds, goodSets, Finset.mem_filter, Finset.mem_powerset] at hS
  rcases hS with ⟨⟨hsub, hgood⟩, h1, hn2⟩
  let pairs := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let gaps := pairs.image (fun p => p.2 - p.1)
  have hgaps_ne : gaps.Nonempty := by
    refine ⟨n + 1, Finset.mem_image.mpr ⟨(1, n + 2), ?_, by omega⟩⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, hn2⟩, by omega⟩
  let d := gaps.min' hgaps_ne
  have hd_mem : d ∈ gaps := Finset.min'_mem gaps hgaps_ne
  have hd_min : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ y - x := by
    intro x hx y hy hxy
    apply Finset.min'_le
    refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hy⟩, hxy⟩
  rcases Finset.mem_image.mp hd_mem with ⟨⟨u, v⟩, huv, huv_eq⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product] at huv
  rcases huv with ⟨⟨hu, hv⟩, huv_lt⟩
  have hd_pos : 0 < d := by omega
  have hv_eq : v = u + d := by omega
  have hd_odd : Odd d := by
    by_contra hnot
    have hev_d : Even d := Nat.not_odd_iff_even.mp hnot
    rcases hev_d with ⟨k, hk⟩
    have hev_uv : Even (u + v) := ⟨u + k, by omega⟩
    have hm : (u + v) / 2 ∈ S := hgood u hu v hv huv_lt hev_uv
    have hlt : u < (u + v) / 2 := by omega
    have := hd_min u hu ((u + v) / 2) hm hlt
    omega
  have hstep_right : ∀ a ∈ S, a + d ∈ S → a + d < n + 2 → a + 2 * d ∈ S := by
    intro a ha had hlt
    let above := S.filter (fun x => a + d < x)
    have habove_ne : above.Nonempty := ⟨n + 2, Finset.mem_filter.mpr ⟨hn2, hlt⟩⟩
    let b := above.min' habove_ne
    have hb_mem : b ∈ above := Finset.min'_mem above habove_ne
    rw [Finset.mem_filter] at hb_mem
    rcases hb_mem with ⟨hbS, hb_gt⟩
    have hb_min : ∀ x ∈ S, a + d < x → b ≤ x := fun x hx hax =>
      Finset.min'_le above x (Finset.mem_filter.mpr ⟨hx, hax⟩)
    have hbd : d ≤ b - (a + d) := hd_min (a + d) had b hbS hb_gt
    have hb_eq : b = a + 2 * d := by
      by_contra hne
      have hgt : a + 2 * d < b := by omega
      by_cases hev : Even (a + b)
      · have hmS : (a + b) / 2 ∈ S := hgood a ha b hbS (by omega) hev
        rcases hev with ⟨m, hm⟩
        have hle := hb_min ((a + b) / 2) hmS (by omega)
        omega
      · rcases hd_odd with ⟨k, hk⟩
        have hodd : Odd (a + b) := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, hm⟩
        have hev' : Even ((a + d) + b) := ⟨k + m + 1, by omega⟩
        have hmS : ((a + d) + b) / 2 ∈ S := hgood (a + d) had b hbS hb_gt hev'
        have hle := hb_min (((a + d) + b) / 2) hmS (by omega)
        omega
    exact hb_eq ▸ hbS
  have hstep_left : ∀ a ∈ S, a + d ∈ S → 1 < a → a - d ∈ S := by
    intro a ha had hgt1
    let below := S.filter (fun x => x < a)
    have hbelow_ne : below.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hgt1⟩⟩
    let c := below.max' hbelow_ne
    have hc_mem : c ∈ below := Finset.max'_mem below hbelow_ne
    rw [Finset.mem_filter] at hc_mem
    rcases hc_mem with ⟨hcS, hc_lt⟩
    have hc_max : ∀ x ∈ S, x < a → x ≤ c := fun x hx hxa =>
      Finset.le_max' below x (Finset.mem_filter.mpr ⟨hx, hxa⟩)
    have hcd : d ≤ a - c := hd_min c hcS a ha hc_lt
    have hc_eq : c = a - d := by
      by_contra hne
      have hlt : c + d < a := by omega
      by_cases hev : Even (c + (a + d))
      · have hmS : (c + (a + d)) / 2 ∈ S := hgood c hcS (a + d) had (by omega) hev
        rcases hev with ⟨m, hm⟩
        have hle := hc_max ((c + (a + d)) / 2) hmS (by omega)
        omega
      · rcases hd_odd with ⟨k, hk⟩
        have hodd : Odd (c + (a + d)) := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, hm⟩
        have hev' : Even (c + a) := ⟨m - k, by omega⟩
        have hmS : (c + a) / 2 ∈ S := hgood c hcS a ha hc_lt hev'
        have hle := hc_max ((c + a) / 2) hmS (by omega)
        omega
    exact hc_eq ▸ hcS
  have hleft : ∀ a, a ∈ S → a + d ∈ S →
      d ∣ (a - 1) ∧ ∀ k, 1 + k * d ≤ a → 1 + k * d ∈ S := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha had
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
      by_cases ha_eq : a = 1
      · subst ha_eq
        refine ⟨dvd_zero d, fun k hk => ?_⟩
        have hk0 : k = 0 := by
          by_contra h
          have : 1 ≤ k * d := Nat.mul_pos (Nat.pos_of_ne_zero h) hd_pos
          omega
        subst hk0
        simpa using h1
      · have hgt1 : 1 < a := by omega
        have hda : d ≤ a - 1 := hd_min 1 h1 a ha hgt1
        have had_prev : a - d ∈ S := hstep_left a ha had hgt1
        have had_prev_add : (a - d) + d ∈ S := by
          have : (a - d) + d = a := by omega
          rwa [this]
        have ⟨hdvd_prev, hmem_prev⟩ := ih (a - d) (by omega) had_prev had_prev_add
        refine ⟨?_, ?_⟩
        · have : a - 1 = (a - d - 1) + d := by omega
          rw [this]
          exact dvd_add hdvd_prev (dvd_refl d)
        · intro k hk
          by_cases hkeq : 1 + k * d = a
          · exact hkeq ▸ ha
          · rcases hdvd_prev with ⟨m, hm⟩
            rw [mul_comm] at hm
            have hlt_a : 1 + k * d < a := by omega
            have hkm : k * d < (m + 1) * d := by
              rw [Nat.add_mul, one_mul]
              omega
            have hkle : k ≤ m := by
              have := (Nat.mul_lt_mul_right hd_pos).mp hkm
              omega
            have hle_prev : 1 + k * d ≤ a - d := by
              have : k * d ≤ m * d := Nat.mul_le_mul_right d hkle
              omega
            exact hmem_prev k hle_prev
  have hright : ∀ m b, n + 2 - (b + d) = m → b ∈ S → b + d ∈ S →
      d ∣ (n + 2 - b) ∧ ∀ k, b + k * d ≤ n + 2 → b + k * d ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hm hb hbd
      have hbd_le : b + d ≤ n + 2 := (Finset.mem_Icc.mp (hsub hbd)).2
      by_cases hbd_eq : b + d = n + 2
      · refine ⟨?_, fun k hk => ?_⟩
        · have : n + 2 - b = d := by omega
          rw [this]
        · rcases k with _ | k'
          · simpa using hb
          · rcases k' with _ | k''
            · simpa using hbd
            · have : 2 * d ≤ (k'' + 1 + 1) * d := Nat.mul_le_mul_right d (by omega)
              omega
      · have hbd_lt : b + d < n + 2 := by omega
        have hb2d : b + 2 * d ∈ S := hstep_right b hb hbd hbd_lt
        have hb2d' : (b + d) + d ∈ S := by
          have : (b + d) + d = b + 2 * d := by omega
          rwa [this]
        have ⟨hdvd_next, hmem_next⟩ :=
          ih (n + 2 - ((b + d) + d)) (by omega) (b + d) rfl hbd hb2d'
        refine ⟨?_, fun k hk => ?_⟩
        · have : n + 2 - b = (n + 2 - (b + d)) + d := by omega
          rw [this]
          exact dvd_add hdvd_next (dvd_refl d)
        · rcases k with _ | k'
          · simpa using hb
          · have heq : b + (k' + 1) * d = (b + d) + k' * d := by rw [Nat.add_mul, one_mul]; omega
            rw [heq]
            exact hmem_next k' (by omega)
  have hu_le : 1 ≤ u ∧ u ≤ n + 2 := Finset.mem_Icc.mp (hsub hu)
  have ⟨hdvd_l, hmem_l⟩ := hleft u hu (hv_eq ▸ hv)
  have ⟨hdvd_r, hmem_r⟩ := hright (n + 2 - (u + d)) u rfl hu (hv_eq ▸ hv)
  have hdvd : d ∣ n + 1 := by
    have : n + 1 = (u - 1) + (n + 2 - u) := by omega
    rw [this]
    exact dvd_add hdvd_l hdvd_r
  refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero n⟩, hd_odd⟩, ?_⟩
  rcases hdvd_l with ⟨q, hq⟩
  rw [mul_comm] at hq
  have hu_form : u = 1 + q * d := by omega
  ext x
  constructor
  · intro hx
    simp only [apSet, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hkd : k * d ≤ n + 1 := by
      have h1' : k * d ≤ (n + 1) / d * d := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hk)
      have h2' : (n + 1) / d * d = n + 1 := Nat.div_mul_cancel hdvd
      omega
    by_cases hkq : k ≤ q
    · exact hmem_l k (by have := Nat.mul_le_mul_right d hkq; omega)
    · have : 1 + k * d = u + (k - q) * d := by
        have h1' : (k - q) * d + q * d = k * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [this]
      exact hmem_r (k - q) (by omega)
  · intro hx
    have hx_bounds := Finset.mem_Icc.mp (hsub hx)
    let k := (x - 1) / d
    have hk_le : k ≤ (n + 1) / d := Nat.div_le_div_right (by omega)
    have hkx_le : 1 + k * d ≤ x := by
      have : k * d ≤ x - 1 := Nat.div_mul_le_self (x - 1) d
      omega
    have hkx_lt : x - (1 + k * d) < d := by
      have hmod : k * d + (x - 1) % d = x - 1 := by
        simpa [k, mul_comm] using Nat.div_add_mod (x - 1) d
      have hrem := Nat.mod_lt (x - 1) hd_pos
      omega
    have hkx_mem : 1 + k * d ∈ S := by
      by_cases hkq : k ≤ q
      · exact hmem_l k (by have := Nat.mul_le_mul_right d hkq; omega)
      · have : 1 + k * d = u + (k - q) * d := by
          have h1' : (k - q) * d + q * d = k * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [this]
        exact hmem_r (k - q) (by omega)
    have hx_eq : 1 + k * d = x := by
      by_contra hne
      have := hd_min (1 + k * d) hkx_mem x hx (by omega)
      omega
    simp only [apSet, Finset.mem_image, Finset.mem_range]
    exact ⟨k, Nat.lt_succ_of_le hk_le, hx_eq⟩

private lemma card_bothEnds (n : ℕ) : (bothEnds n).card = a001227 (n + 1) := by
  symm
  change ((n + 1).divisors.filter Odd).card = (bothEnds n).card
  refine Finset.card_bij (fun d _ => apSet n d) ?_ ?_ ?_
  · intro d hd
    exact apSet_mem_bothEnds hd
  · intro d₁ hd₁ d₂ hd₂ heq
    exact apSet_inj hd₁ hd₂ heq
  · intro S hS
    rcases apSet_surj hS with ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩

theorem main_proof :
    ∀ n : ℕ, (a (n + 2) : ℤ) - 2 * a (n + 1) + a n = a001227 (n + 1) := by
  intro n
  rw [second_diff_eq_bothEnds, card_bothEnds]

end OMA.A124197Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a124197.main :=
  OMA.A124197Proof.main_proof
