import OMAStatements.S_mo_480408
import Mathlib.Tactic

namespace OMA.S_mo_480408_Proof
open OMA.S_mo_480408

def R (ys : List ℤ) (z : ℤ) : Prop := ∃ cs : List ℤ, cs.length = ys.length ∧
  (∀ c ∈ cs, c = -1 ∨ c = 0 ∨ c = 1) ∧ z = (List.zipWith (· * ·) cs ys).sum

lemma R_append {ys : List ℤ} {z : ℤ} (h : R ys z) (c y : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    R (ys ++ [y]) (z + c * y) := by
  obtain ⟨cs, hl, hcs, rfl⟩ := h
  refine ⟨cs ++ [c], by simp [hl], ?_, ?_⟩
  · intro c' hc'
    simp at hc'
    rcases hc' with h | h
    · exact hcs _ h
    · subst h; exact hc
  · rw [List.zipWith_append hl]; simp

lemma R_neg (ys : List ℤ) : R ys (-ys.sum) := by
  induction ys with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨cs, hl, hcs, he⟩ := ih
    refine ⟨-1 :: cs, by simp [hl], ?_, ?_⟩
    · intro c hc; simp at hc; rcases hc with h | h
      · left; exact h
      · exact hcs _ h
    · simp [← he]; ring

lemma cover (L : ℤ) (hL : 1 ≤ L) : ∀ ys : List ℤ,
    (∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2 * (ys.take i).sum + L) →
    ∀ x, -ys.sum ≤ x → x ≤ ys.sum → ∃ s, R ys s ∧ x ≤ s ∧ s ≤ x + L - 1 := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil =>
    intro _ x h1 h2
    simp at h1 h2
    exact ⟨0, ⟨[], rfl, by simp, by simp⟩, by omega, by omega⟩
  | append_singleton ys y ih =>
    intro h x h1 h2
    have hpre : ∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2 * (ys.take i).sum + L := by
      intro i hi
      have := h i (by simp; omega)
      rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at this
    have hy : y ≤ 2 * ys.sum + L := by
      have := h ys.length (by simp)
      simpa using this
    simp only [List.sum_append, List.sum_singleton] at h1 h2
    set P := ys.sum with hP
    have hR : ∀ s c, R ys s → (c = -1 ∨ c = 0 ∨ c = 1) → R (ys ++ [y]) (s + c * y) :=
      fun s c hs hc => R_append hs c y hc
    by_cases c1 : y - P ≤ x
    · obtain ⟨s, hs, hs1, hs2⟩ := ih hpre (x - y) (by omega) (by omega)
      exact ⟨s + 1 * y, hR s 1 hs (by simp), by linarith, by linarith⟩
    by_cases c2 : -P ≤ x ∧ x ≤ P
    · obtain ⟨s, hs, hs1, hs2⟩ := ih hpre x c2.1 c2.2
      exact ⟨s + 0 * y, hR s 0 hs (by simp), by linarith, by linarith⟩
    by_cases c3 : P < x
    · exact ⟨-P + 1 * y, hR _ 1 (R_neg ys) (by simp), by linarith, by linarith⟩
    have c3' : x < -P := by omega
    by_cases c4 : x + y ≤ P
    · obtain ⟨s, hs, hs1, hs2⟩ := ih hpre (x + y) (by omega) c4
      exact ⟨s + (-1) * y, hR s (-1) hs (by simp), by linarith, by linarith⟩
    · exact ⟨-P + 0 * y, hR _ 0 (R_neg ys) (by simp), by linarith, by linarith⟩

lemma subsum (L : ℤ) (hL : 1 ≤ L) : ∀ Z : Finset ℤ, (∀ z ∈ Z, 0 < z ∧ z ≤ L) → ∀ x, 0 ≤ x →
    x ≤ ∑ z ∈ Z, z → ∃ W ⊆ Z, x ≤ ∑ z ∈ W, z ∧ ∑ z ∈ W, z ≤ x + L - 1 := by
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro _ x h1 h2
    simp at h2
    exact ⟨∅, by simp, by simp; omega, by simp; omega⟩
  | insert z Z hz ih =>
    intro h x h1 h2
    rw [Finset.sum_insert hz] at h2
    have hZ : ∀ w ∈ Z, 0 < w ∧ w ≤ L := fun w hw => h w (Finset.mem_insert_of_mem hw)
    have hzL := h z (Finset.mem_insert_self z Z)
    by_cases c : x ≤ ∑ w ∈ Z, w
    · obtain ⟨W, hW, h3, h4⟩ := ih hZ x h1 c
      exact ⟨W, hW.trans (Finset.subset_insert _ _), h3, h4⟩
    · refine ⟨insert z Z, le_rfl, ?_, ?_⟩ <;> rw [Finset.sum_insert hz] <;> linarith

lemma part_3b (Y : Finset ℤ) (g L : ℤ) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hgap : ∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ signedSums Y) :
    ∑ y ∈ Y.filter (fun y => 0 < y ∧ y ≤ L), y < g + L - 1 := by
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨W, hW, h3, h4⟩ := subsum L hL (Y.filter (fun y => 0 < y ∧ y ≤ L))
    (fun z hz => (Finset.mem_filter.mp hz).2) g (by omega) (by linarith)
  apply hgap _ h3 h4
  refine ⟨fun y => if y ∈ W then 1 else 0, fun y _ => by dsimp only; split_ifs <;> simp, ?_⟩
  have hWY : W ⊆ Y := hW.trans (Finset.filter_subset _ _)
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hWY]

lemma part_1a (S : Finset ℤ) :
    (S.Nonempty → ∀ a ∈ S, ∀ b ∈ S, a - b ∈ threeDiff S) ∧
    (∀ z : ℤ, z ∈ threeDiff S ↔ -z ∈ threeDiff S) := by
  have symm : ∀ w : ℤ, w ∈ threeDiff S → -w ∈ threeDiff S := by
    rintro w ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, a₅, ha₅, a₆, ha₆, rfl⟩
    exact ⟨a₄, ha₄, a₅, ha₅, a₆, ha₆, a₁, ha₁, a₂, ha₂, a₃, ha₃, by ring⟩
  refine ⟨?_, fun z => ⟨symm z, fun hz => ?_⟩⟩
  · rintro ⟨c, hc⟩ a ha b hb
    exact ⟨a, ha, c, hc, c, hc, b, hb, c, hc, c, hc, by ring⟩
  · simpa using symm (-z) hz

lemma part_1b (S : Finset ℤ) (g L : ℤ) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hgap : ∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ threeDiff S)
    (a d : ℤ) (r : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ L)
    (hAP : ∀ j : ℕ, j < r → a + (j : ℤ) * d ∈ S)
    (hbound : g + L - 1 ≤ 3 * ((r : ℤ) - 1) * d) : False := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at hbound
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (g + d - 1) / d := ⟨_, rfl⟩
  have h := Int.mul_ediv_add_emod (g + d - 1) d
  rw [← hk] at h
  have hmod_nonneg : 0 ≤ (g + d - 1) % d := Int.emod_nonneg _ (by omega)
  have hmod_lt : (g + d - 1) % d < d := Int.emod_lt_of_pos _ (by omega)
  have hkd : k * d = d * k := mul_comm _ _
  have hkg : g ≤ k * d := by linarith
  have hkL : k * d ≤ g + L - 1 := by linarith
  have hk_nonneg : 0 ≤ k := by nlinarith
  have hk_upper : k ≤ 3 * ((r : ℤ) - 1) := by nlinarith
  obtain ⟨kN, hkN_eq⟩ : ∃ kN : ℕ, (kN : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk_nonneg⟩
  have hkN_le : kN ≤ 3 * (r - 1) := by omega
  have hdecomp : ∃ j₁ j₂ j₃ : ℕ, j₁ < r ∧ j₂ < r ∧ j₃ < r ∧ j₁ + j₂ + j₃ = kN := by
    by_cases h1 : kN ≤ r - 1
    · exact ⟨kN, 0, 0, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : kN ≤ 2 * (r - 1)
      · exact ⟨r - 1, kN - (r - 1), 0, by omega, by omega, by omega, by omega⟩
      · exact ⟨r - 1, r - 1, kN - 2 * (r - 1), by omega, by omega, by omega, by omega⟩
  rcases hdecomp with ⟨j₁, j₂, j₃, hj₁, hj₂, hj₃, hsum⟩
  have h0 : a ∈ S := by simpa using hAP 0 (by omega)
  have hmem : k * d ∈ threeDiff S := by
    refine ⟨a + (j₁ : ℤ) * d, hAP j₁ hj₁, a + (j₂ : ℤ) * d, hAP j₂ hj₂,
      a + (j₃ : ℤ) * d, hAP j₃ hj₃, a, h0, a, h0, a, h0, ?_⟩
    have h1 : (j₁ : ℤ) + (j₂ : ℤ) + (j₃ : ℤ) = k := by
      rw [← hkN_eq, ← hsum]; push_cast; ring
    rw [← h1]; ring
  exact hgap (k * d) hkg hkL hmem

lemma part_1c (S : Finset ℤ) (N : ℕ) (g L : ℤ) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ (N : ℤ))
    (hgap : ∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ threeDiff S) :
    (2 * (S.card : ℤ) ≤ (N : ℤ) + g) ∧
    (∀ s ∈ S, s + g + L - 1 ≤ (N : ℤ) → (S.card : ℤ) + L ≤ (N : ℤ)) := by
  constructor
  · by_cases hne : S.Nonempty
    · have hdisj : Disjoint S (S.image (· + g)) := by
        rw [Finset.disjoint_left]
        intro x hxS hxS'
        rcases Finset.mem_image.mp hxS' with ⟨y, hyS, rfl⟩
        have hg_mem : g ∈ threeDiff S := by
          have := (part_1a S).1 hne (y + g) hxS y hyS
          simpa using this
        exact hgap g le_rfl (by omega) hg_mem
      have hsub : S ∪ S.image (· + g) ⊆ Finset.Icc 1 ((N : ℤ) + g) := by
        intro x hx
        rw [Finset.mem_Icc]
        rcases Finset.mem_union.mp hx with hxS | hxS'
        · have := hS x hxS; omega
        · rcases Finset.mem_image.mp hxS' with ⟨y, hyS, rfl⟩
          have := hS y hyS; omega
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S (add_left_injective g), Int.card_Icc] at hcard_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp; omega
  · intro s hs hle
    have hdisj : Disjoint S (Finset.Icc (s + g) (s + g + L - 1)) := by
      rw [Finset.disjoint_left]
      intro t htS htI
      rw [Finset.mem_Icc] at htI
      have hts : t - s ∈ threeDiff S := (part_1a S).1 ⟨s, hs⟩ t htS s hs
      exact hgap (t - s) (by omega) (by omega) hts
    have hsub : S ∪ Finset.Icc (s + g) (s + g + L - 1) ⊆ Finset.Icc 1 (N : ℤ) := by
      intro t ht
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp ht with htS | htI
      · exact hS t htS
      · rw [Finset.mem_Icc] at htI
        have := hS s hs
        omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc] at hcard_le
    have := hS s hs
    omega

lemma part_2a (B : ℕ) (S' : Finset ℤ) (m₀ : ℤ) (hB : 1 ≤ B) (hm₀ : m₀ ∉ threeDiff S') :
    (blowupSet B S').card = B * S'.card ∧
    ∀ x : ℤ, 7 * (B : ℤ) * m₀ - 4 * (B : ℤ) - 2 ≤ x →
      x ≤ 7 * (B : ℤ) * m₀ + 4 * (B : ℤ) + 2 →
      x ∉ threeDiff (blowupSet B S') := by
  have hmem : ∀ x ∈ blowupSet B S', ∃ k ∈ S', ∃ r : ℤ, 1 ≤ r ∧ r ≤ B ∧ x = 7 * (B:ℤ) * k + r := by
    intro x hx
    simp only [blowupSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨k, hk, r, ⟨h1, h2⟩, rfl⟩ := hx
    exact ⟨k, hk, r, h1, h2, rfl⟩
  constructor
  · unfold blowupSet
    rw [Finset.card_biUnion]
    · have : ∀ k ∈ S', ((Finset.Icc (1 : ℤ) (B : ℤ)).image fun r => 7 * (B : ℤ) * k + r).card = B := by
        intro k _
        rw [Finset.card_image_of_injective _ (add_right_injective _), Int.card_Icc]
        omega
      rw [Finset.sum_congr rfl this]
      simp [mul_comm]
    · intro k₁ _ k₂ _ hk
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image, Finset.mem_Icc] at hx₁ hx₂
      obtain ⟨r₁, ⟨a1, a2⟩, rfl⟩ := hx₁
      obtain ⟨r₂, ⟨b1, b2⟩, heq⟩ := hx₂
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have : 7 * (B : ℤ) * k₁ + 7 * B ≤ 7 * (B : ℤ) * k₂ := by nlinarith
        omega
      · have : 7 * (B : ℤ) * k₂ + 7 * B ≤ 7 * (B : ℤ) * k₁ := by nlinarith
        omega
  · intro x hx1 hx2 hx
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, a₅, ha₅, a₆, ha₆, rfl⟩ := hx
    obtain ⟨k₁, hk₁, r₁, p₁, q₁, rfl⟩ := hmem _ ha₁
    obtain ⟨k₂, hk₂, r₂, p₂, q₂, rfl⟩ := hmem _ ha₂
    obtain ⟨k₃, hk₃, r₃, p₃, q₃, rfl⟩ := hmem _ ha₃
    obtain ⟨k₄, hk₄, r₄, p₄, q₄, rfl⟩ := hmem _ ha₄
    obtain ⟨k₅, hk₅, r₅, p₅, q₅, rfl⟩ := hmem _ ha₅
    obtain ⟨k₆, hk₆, r₆, p₆, q₆, rfl⟩ := hmem _ ha₆
    have hm : k₁ + k₂ + k₃ - (k₄ + k₅ + k₆) ∈ threeDiff S' :=
      ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, k₄, hk₄, k₅, hk₅, k₆, hk₆, rfl⟩
    set m := k₁ + k₂ + k₃ - (k₄ + k₅ + k₆) with hmdef
    have hne : m ≠ m₀ := fun h => hm₀ (h ▸ hm)
    have hB' : (1:ℤ) ≤ B := by exact_mod_cast hB
    have e : 7 * (B:ℤ) * k₁ + r₁ + (7 * B * k₂ + r₂) + (7 * B * k₃ + r₃) -
      (7 * B * k₄ + r₄ + (7 * B * k₅ + r₅) + (7 * B * k₆ + r₆)) =
      7 * B * m + (r₁ + r₂ + r₃ - r₄ - r₅ - r₆) := by rw [hmdef]; ring
    rw [e] at hx1 hx2
    rcases (show m ≤ m₀ - 1 ∨ m₀ + 1 ≤ m by omega) with h | h
    · have : 7 * (B:ℤ) * m ≤ 7 * B * m₀ - 7 * B := by nlinarith
      linarith
    · have : 7 * (B:ℤ) * m₀ + 7 * B ≤ 7 * B * m := by nlinarith
      linarith

lemma part_2b (B K : ℕ) (hB : 1 ≤ B) (_hK : 1 ≤ K) :
    ∃ S : Finset ℤ,
      (∀ s ∈ S, 1 ≤ s ∧ s ≤ 49 * (B : ℤ) * (K : ℤ)) ∧
      S.card = B * K ∧
      ∀ x : ℤ, 3 * (B : ℤ) - 2 ≤ x → x ≤ 11 * (B : ℤ) + 2 → x ∉ threeDiff S := by
  set S' : Finset ℤ := (Finset.range K).image (fun j : ℕ => 7 * (j : ℤ)) with hS'
  have h1 : (1 : ℤ) ∉ threeDiff S' := by
    rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, a₅, ha₅, a₆, ha₆, he⟩
    simp only [hS', Finset.mem_image] at ha₁ ha₂ ha₃ ha₄ ha₅ ha₆
    obtain ⟨_, _, rfl⟩ := ha₁
    obtain ⟨_, _, rfl⟩ := ha₂
    obtain ⟨_, _, rfl⟩ := ha₃
    obtain ⟨_, _, rfl⟩ := ha₄
    obtain ⟨_, _, rfl⟩ := ha₅
    obtain ⟨_, _, rfl⟩ := ha₆
    omega
  obtain ⟨hc, hgap⟩ := part_2a B S' 1 hB h1
  refine ⟨blowupSet B S', ?_, ?_, ?_⟩
  · intro s hs
    simp only [blowupSet, hS', Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range] at hs
    obtain ⟨k, ⟨j, hj, rfl⟩, r, ⟨r1, r2⟩, rfl⟩ := hs
    have hj' : (j : ℤ) + 1 ≤ K := by exact_mod_cast hj
    have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
    have hj0 : (0 : ℤ) ≤ j := by positivity
    constructor <;> nlinarith
  · rw [hc, hS', Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_range]
  · intro x hx1 hx2
    exact hgap x (by linarith) (by linarith)

lemma part_4 (Y₁ Y₂ : Finset ℤ) (L : ℤ) (hL : 1 ≤ L) (h1 : ∀ y ∈ Y₁, 0 ≤ y)
    (h2 : ∀ y ∈ Y₂, (2 * (∑ y ∈ Y₁, y) + L + 1) ∣ y) (x : ℤ)
    (hx1 : (∑ y ∈ Y₁, y) + 1 ≤ x) (hx2 : x ≤ (∑ y ∈ Y₁, y) + L) : x ∉ signedSums (Y₁ ∪ Y₂) := by
  rintro ⟨a, ha, rfl⟩
  set T := ∑ y ∈ Y₁, y with hT
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff] at hx1 hx2
  have hT0 : 0 ≤ T := Finset.sum_nonneg h1
  have hu1 : ∑ y ∈ Y₁, a y * y ≤ T := by
    apply Finset.sum_le_sum; intro y hy
    have := h1 y hy
    rcases ha y (Finset.mem_union_left _ hy) with h | h | h <;> rw [h] <;> linarith
  have hu2 : -T ≤ ∑ y ∈ Y₁, a y * y := by
    rw [hT, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro y hy
    have := h1 y hy
    rcases ha y (Finset.mem_union_left _ hy) with h | h | h <;> rw [h] <;> linarith
  have hd : (2 * T + L + 1) ∣ ∑ y ∈ Y₂ \ Y₁, a y * y := by
    apply Finset.dvd_sum; intro y hy
    exact Dvd.dvd.mul_left (h2 y (Finset.mem_sdiff.mp hy).1) _
  obtain ⟨k, hk⟩ := hd
  rw [hk] at hx1 hx2
  rcases (show k = 0 ∨ 1 ≤ k ∨ k ≤ -1 by omega) with h | h | h
  · subst h; linarith
  · nlinarith
  · nlinarith

end OMA.S_mo_480408_Proof

open OMA.S_mo_480408 OMA.S_mo_480408_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_480408.main := by
  refine ⟨part_1a, part_1b, part_1c, part_2a, part_2b, ?_, part_3b, ?_⟩
  · intro ys L hL _ h g hg1 hg2
    obtain ⟨s, ⟨cs, hl, hcs, he⟩, h1, h2⟩ := cover L hL ys h g hg1 (by linarith)
    exact ⟨s, h1, h2, cs, hl, hcs, he⟩
  · intro Y₁ Y₂ L hL h1 h2 T x hx1 hx2
    exact part_4 Y₁ Y₂ L hL h1 h2 x hx1 hx2
