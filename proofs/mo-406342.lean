import OMAStatements.S_mo_406342

namespace OMA

open OMA.S_mo_406342

/-!
## Section 1: Exact Riemann–Hurwitz Genus-0 Classification for Cyclic Kummer Covers
-/

private lemma foldl_gcd_dvd_iff : ∀ (l : List ℤ) (g d : ℕ),
    d ∣ l.foldl (fun a k => Nat.gcd a k.natAbs) g ↔ d ∣ g ∧ ∀ k ∈ l, d ∣ k.natAbs
  | [], g, d => by simp
  | k :: ks, g, d => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_gcd_dvd_iff ks (Nat.gcd g k.natAbs) d, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdg, hdk⟩, hks⟩
      refine ⟨hdg, ?_⟩
      rintro x (rfl | hx)
      · exact hdk
      · exact hks x hx
    · rintro ⟨hdg, hall⟩
      exact ⟨⟨hdg, hall k (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩

private lemma ramContrib_eq_zero_of_dvd {m : ℕ} {k : ℤ} (h : m ∣ k.natAbs) :
    ramContrib m k = 0 := by
  unfold ramContrib
  have hg : Nat.gcd m k.natAbs = m := Nat.gcd_eq_left h
  omega

private lemma two_mul_ramContrib_ge {m : ℕ} {k : ℤ} (hm : 1 ≤ m) (hnd : ¬ (m ∣ k.natAbs)) :
    m ≤ 2 * ramContrib m k := by
  unfold ramContrib
  set g := Nat.gcd m k.natAbs
  have hgm : g ∣ m := Nat.gcd_dvd_left m k.natAbs
  have hgk : g ∣ k.natAbs := Nat.gcd_dvd_right m k.natAbs
  have hne : g ≠ m := by
    intro heq
    rw [heq] at hgk
    exact hnd hgk
  rcases hgm with ⟨e, he⟩
  have he2 : 2 ≤ e := by
    rcases e with _ | _ | e
    · omega
    · simp at he
      exact absurd he.symm hne
    · omega
  have h2g : 2 * g ≤ m := by
    rw [he]
    calc 2 * g = g * 2 := by ring
      _ ≤ g * e := Nat.mul_le_mul_left g he2
  omega

private lemma sum_ramContrib_filter (m : ℕ) : ∀ l : List ℤ,
    (l.map (ramContrib m)).sum =
      ((l.filter (fun k => decide (¬ (m ∣ k.natAbs)))).map (ramContrib m)).sum
  | [] => by simp
  | k :: ks => by
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : m ∣ k.natAbs
    · have hf : decide (¬ (m ∣ k.natAbs)) = false := decide_eq_false (not_not.mpr h)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ramContrib_eq_zero_of_dvd h, Nat.zero_add]
      exact sum_ramContrib_filter m ks
    · have ht : decide (¬ (m ∣ k.natAbs)) = true := decide_eq_true h
      simp only [ht, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [sum_ramContrib_filter m ks]

private lemma two_mul_sum_ramContrib_ge (m : ℕ) (hm : 1 ≤ m) :
    ∀ br : List ℤ, (∀ k ∈ br, ¬ (m ∣ k.natAbs)) →
      br.length * m ≤ 2 * (br.map (ramContrib m)).sum
  | [], _ => by simp
  | k :: ks, hall => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hk : m ≤ 2 * ramContrib m k :=
      two_mul_ramContrib_ge hm (hall k (List.mem_cons_self ..))
    have hks : ks.length * m ≤ 2 * (ks.map (ramContrib m)).sum :=
      two_mul_sum_ramContrib_ge m hm ks (fun x hx => hall x (List.mem_cons_of_mem k hx))
    have hmul : (ks.length + 1) * m = ks.length * m + m := by ring
    omega

private lemma int_dvd_of_nat_dvd_natAbs {m : ℕ} {k : ℤ} (h : m ∣ k.natAbs) :
    (m : ℤ) ∣ k := by
  exact Int.natCast_dvd.mpr h

private lemma nat_dvd_natAbs_of_int_dvd {m : ℕ} {k : ℤ} (h : (m : ℤ) ∣ k) :
    m ∣ k.natAbs := by
  exact Int.natCast_dvd.mp h

private lemma dvd_sum_sub_filter (m : ℕ) : ∀ l : List ℤ,
    (m : ℤ) ∣ l.sum - (l.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum
  | [] => by simp
  | k :: ks => by
    have ih := dvd_sum_sub_filter m ks
    simp only [List.sum_cons, List.filter_cons]
    by_cases h : m ∣ k.natAbs
    · have hf : decide (¬ (m ∣ k.natAbs)) = false := decide_eq_false (not_not.mpr h)
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hk : (m : ℤ) ∣ k := int_dvd_of_nat_dvd_natAbs h
      have heq : k + ks.sum - (ks.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum =
          k + (ks.sum - (ks.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum) := by ring
      rw [heq]
      exact Int.dvd_add hk ih
    · have ht : decide (¬ (m ∣ k.natAbs)) = true := decide_eq_true h
      simp only [ht, ↓reduceIte, List.sum_cons]
      have heq : k + ks.sum - (k + (ks.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum) =
          ks.sum - (ks.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum := by ring
      rw [heq]
      exact ih

private lemma no_two_index_two {m : ℕ} {a b c : ℤ}
    (hsum : (m : ℤ) ∣ a + b + c)
    (hnda : ¬ (m ∣ a.natAbs)) (hndb : ¬ (m ∣ b.natAbs)) (hndc : ¬ (m ∣ c.natAbs))
    (ha : 2 * Nat.gcd m a.natAbs = m) (hb : 2 * Nat.gcd m b.natAbs = m) : False := by
  set g := Nat.gcd m a.natAbs
  have hgb : Nat.gcd m b.natAbs = g := by omega
  have hga : (g : ℤ) ∣ a := int_dvd_of_nat_dvd_natAbs (Nat.gcd_dvd_right m a.natAbs)
  have hgb' : (g : ℤ) ∣ b := int_dvd_of_nat_dvd_natAbs (hgb ▸ Nat.gcd_dvd_right m b.natAbs)
  rcases hga with ⟨qa, hqa⟩
  rcases hgb' with ⟨qb, hqb⟩
  have hqa_odd : ¬ (2 ∣ qa) := by
    rintro ⟨r, hr⟩
    apply hnda
    apply nat_dvd_natAbs_of_int_dvd
    refine ⟨r, ?_⟩
    rw [hqa, hr, ← ha]
    push_cast
    ring
  have hqb_odd : ¬ (2 ∣ qb) := by
    rintro ⟨r, hr⟩
    apply hndb
    apply nat_dvd_natAbs_of_int_dvd
    refine ⟨r, ?_⟩
    rw [hqb, hr, ← ha]
    push_cast
    ring
  have hsum_even : (2 : ℤ) ∣ qa + qb := by
    have h1 : qa % 2 = 1 := by omega
    have h2 : qb % 2 = 1 := by omega
    omega
  rcases hsum_even with ⟨r, hr⟩
  have hab : (m : ℤ) ∣ a + b := by
    refine ⟨r, ?_⟩
    rw [hqa, hqb, ← ha]
    have : (g : ℤ) * qa + (g : ℤ) * qb = (g : ℤ) * (qa + qb) := by ring
    rw [this, hr]
    push_cast
    ring
  have hc : (m : ℤ) ∣ c := by
    have : c = (a + b + c) - (a + b) := by ring
    rw [this]
    exact Int.dvd_sub hsum hab
  exact hndc (nat_dvd_natAbs_of_int_dvd hc)

private lemma triple_div_impossible {m g₁ g₂ g₃ e₁ e₂ e₃ : ℕ}
    (he1 : 2 ≤ e₁) (he12 : e₁ ≤ e₂) (he23 : e₂ ≤ e₃)
    (hnot22 : ¬ (e₁ = 2 ∧ e₂ = 2))
    (hm1 : g₁ * e₁ = m) (hm2 : g₂ * e₂ = m) (hm3 : g₃ * e₃ = m)
    (hcop : ∀ d : ℕ, d ∣ m → d ∣ g₁ → d ∣ g₂ → d ∣ g₃ → d = 1)
    (hge : m + 2 ≤ g₁ + g₂ + g₃) : False := by
  by_cases h3 : 3 ≤ e₁
  · have h1 : 3 * g₁ ≤ m := by rw [← hm1]; calc 3 * g₁ = g₁ * 3 := by ring
      _ ≤ g₁ * e₁ := Nat.mul_le_mul_left g₁ h3
    have h2 : 3 * g₂ ≤ m := by rw [← hm2]; calc 3 * g₂ = g₂ * 3 := by ring
      _ ≤ g₂ * e₂ := Nat.mul_le_mul_left g₂ (by omega)
    have h3' : 3 * g₃ ≤ m := by rw [← hm3]; calc 3 * g₃ = g₃ * 3 := by ring
      _ ≤ g₃ * e₃ := Nat.mul_le_mul_left g₃ (by omega)
    omega
  · have he1_eq : e₁ = 2 := by omega
    subst he1_eq
    have he2_ge3 : 3 ≤ e₂ := by omega
    by_cases h4 : 4 ≤ e₂
    · have h2 : 4 * g₂ ≤ m := by rw [← hm2]; calc 4 * g₂ = g₂ * 4 := by ring
        _ ≤ g₂ * e₂ := Nat.mul_le_mul_left g₂ h4
      have h3' : 4 * g₃ ≤ m := by rw [← hm3]; calc 4 * g₃ = g₃ * 4 := by ring
        _ ≤ g₃ * e₃ := Nat.mul_le_mul_left g₃ (by omega)
      omega
    · have he2_eq : e₂ = 3 := by omega
      subst he2_eq
      by_cases h6 : 6 ≤ e₃
      · have h3' : 6 * g₃ ≤ m := by rw [← hm3]; calc 6 * g₃ = g₃ * 6 := by ring
          _ ≤ g₃ * e₃ := Nat.mul_le_mul_left g₃ h6
        omega
      · have he3_cases : e₃ = 3 ∨ e₃ = 4 ∨ e₃ = 5 := by omega
        rcases he3_cases with rfl | rfl | rfl
        · set t := m / 6
          have h1 := hcop t ⟨6, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
          omega
        · set t := m / 12
          have h1 := hcop t ⟨12, by omega⟩ ⟨6, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
          omega
        · set t := m / 30
          have h1 := hcop t ⟨30, by omega⟩ ⟨15, by omega⟩ ⟨10, by omega⟩ ⟨6, by omega⟩
          omega

private lemma triple_div_impossible_unordered {m g₁ g₂ g₃ e₁ e₂ e₃ : ℕ}
    (he1 : 2 ≤ e₁) (he2 : 2 ≤ e₂) (he3 : 2 ≤ e₃)
    (h12 : ¬ (e₁ = 2 ∧ e₂ = 2)) (h13 : ¬ (e₁ = 2 ∧ e₃ = 2)) (h23 : ¬ (e₂ = 2 ∧ e₃ = 2))
    (hm1 : g₁ * e₁ = m) (hm2 : g₂ * e₂ = m) (hm3 : g₃ * e₃ = m)
    (hcop : ∀ d : ℕ, d ∣ m → d ∣ g₁ → d ∣ g₂ → d ∣ g₃ → d = 1)
    (hge : m + 2 ≤ g₁ + g₂ + g₃) : False := by
  by_cases c12 : e₁ ≤ e₂
  · by_cases c23 : e₂ ≤ e₃
    · exact triple_div_impossible he1 c12 c23 h12 hm1 hm2 hm3 hcop hge
    · by_cases c13 : e₁ ≤ e₃
      · exact triple_div_impossible he1 c13 (by omega) h13 hm1 hm3 hm2
          (fun d hm d1 d3 d2 => hcop d hm d1 d2 d3) (by omega)
      · exact triple_div_impossible he3 (by omega) c12 (fun ⟨h3, h1⟩ => h13 ⟨h1, h3⟩)
          hm3 hm1 hm2 (fun d hm d3 d1 d2 => hcop d hm d1 d2 d3) (by omega)
  · by_cases c13 : e₁ ≤ e₃
    · exact triple_div_impossible he2 (by omega) c13 (fun ⟨h2, h1⟩ => h12 ⟨h1, h2⟩)
        hm2 hm1 hm3 (fun d hm d2 d1 d3 => hcop d hm d1 d2 d3) (by omega)
    · by_cases c23 : e₂ ≤ e₃
      · exact triple_div_impossible he2 c23 (by omega) h23 hm2 hm3 hm1
          (fun d hm d2 d3 d1 => hcop d hm d1 d2 d3) (by omega)
      · exact triple_div_impossible he3 (by omega) (by omega) (fun ⟨h3, h2⟩ => h23 ⟨h2, h3⟩)
          hm3 hm2 hm1 (fun d hm d3 d2 d1 => hcop d hm d1 d2 d3) (by omega)

lemma kummer_genus_classification (m : ℕ) (ks : List ℤ)
    (hirr : isIrreducibleKummer m ks) :
    0 ≤ twoGenus m ks ∧
    branchCount m ks ≠ 1 ∧
    (twoGenus m ks = 0 ↔ branchCount m ks ≤ 2) := by
  rcases hirr with ⟨hm, hgcd⟩
  set all : List ℤ := (-ks.sum) :: ks
  set br : List ℤ := all.filter (fun k => decide (¬ (m ∣ k.natAbs)))
  have htotal : totalRam m ks = (br.map (ramContrib m)).sum := by
    unfold totalRam
    have h1 := sum_ramContrib_filter m all
    have h2 : (all.map (ramContrib m)).sum = (ks.map (ramContrib m)).sum + ramContrib m (-ks.sum) := by
      simp [all, Nat.add_comm]
    rw [← h2]
    exact h1
  have hbc : branchCount m ks = br.length := by
    unfold branchCount
    simp only [br, all, List.filter_cons, Int.natAbs_neg]
    by_cases h : m ∣ ks.sum.natAbs
    · simp [h]
    · simp [h]
  have hall_sum : all.sum = 0 := by simp [all]
  have hbr_sum : (m : ℤ) ∣ br.sum := by
    have h := dvd_sum_sub_filter m all
    rw [hall_sum, zero_sub] at h
    exact Int.dvd_neg.mp h
  have hbr_nd : ∀ k ∈ br, ¬ (m ∣ k.natAbs) := by
    intro k hk
    have hmem := (List.mem_filter.mp hk).2
    exact of_decide_eq_true hmem
  have hcop_br : ∀ d : ℕ, d ∣ m → (∀ k ∈ br, d ∣ k.natAbs) → d = 1 := by
    intro d hdm hdbr
    have hdk : ∀ k ∈ ks, d ∣ k.natAbs := by
      intro k hk
      by_cases hmk : m ∣ k.natAbs
      · exact Nat.dvd_trans hdm hmk
      · apply hdbr k
        exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hk, decide_eq_true hmk⟩
    have hd1 : d ∣ ks.foldl (fun a k => Nat.gcd a k.natAbs) m :=
      (foldl_gcd_dvd_iff ks m d).mpr ⟨hdm, hdk⟩
    rw [hgcd] at hd1
    exact Nat.dvd_one.mp hd1
  rw [hbc]
  unfold twoGenus
  rw [htotal]
  match hbr_eq : br with
  | [] =>
    have hm1 : m = 1 := hcop_br m (Nat.dvd_refl m) (by simp)
    subst hm1
    simp
  | [a] =>
    exfalso
    simp only [List.sum_cons, List.sum_nil, add_zero] at hbr_sum
    exact hbr_nd a (List.mem_cons_self ..) (nat_dvd_natAbs_of_int_dvd hbr_sum)
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hbr_sum
    have hg1 : Nat.gcd m a.natAbs = 1 := by
      apply hcop_br (Nat.gcd m a.natAbs) (Nat.gcd_dvd_left m a.natAbs)
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hka | hkb
      · rw [hka]; exact Nat.gcd_dvd_right m a.natAbs
      · rw [hkb]; apply nat_dvd_natAbs_of_int_dvd
        have h1 : (Nat.gcd m a.natAbs : ℤ) ∣ m := int_dvd_of_nat_dvd_natAbs (Nat.gcd_dvd_left m a.natAbs)
        have h2 : (Nat.gcd m a.natAbs : ℤ) ∣ a := int_dvd_of_nat_dvd_natAbs (Nat.gcd_dvd_right m a.natAbs)
        have h3 : (Nat.gcd m a.natAbs : ℤ) ∣ a + b := Int.dvd_trans h1 hbr_sum
        have : b = (a + b) - a := by ring
        rw [this]
        exact Int.dvd_sub h3 h2
    have hg2 : Nat.gcd m b.natAbs = 1 := by
      apply hcop_br (Nat.gcd m b.natAbs) (Nat.gcd_dvd_left m b.natAbs)
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hka | hkb
      · rw [hka]; apply nat_dvd_natAbs_of_int_dvd
        have h1 : (Nat.gcd m b.natAbs : ℤ) ∣ m := int_dvd_of_nat_dvd_natAbs (Nat.gcd_dvd_left m b.natAbs)
        have h2 : (Nat.gcd m b.natAbs : ℤ) ∣ b := int_dvd_of_nat_dvd_natAbs (Nat.gcd_dvd_right m b.natAbs)
        have h3 : (Nat.gcd m b.natAbs : ℤ) ∣ a + b := Int.dvd_trans h1 hbr_sum
        have : a = (a + b) - b := by ring
        rw [this]
        exact Int.dvd_sub h3 h2
      · rw [hkb]; exact Nat.gcd_dvd_right m b.natAbs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ramContrib, hg1, hg2, List.length_cons, List.length_nil]
    omega
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hbr_sum
    have hsum3 : (m : ℤ) ∣ a + b + c := by
      have : a + b + c = a + (b + c) := by ring
      rw [this]; exact hbr_sum
    have hnda : ¬ (m ∣ a.natAbs) := hbr_nd a (by simp)
    have hndb : ¬ (m ∣ b.natAbs) := hbr_nd b (by simp)
    have hndc : ¬ (m ∣ c.natAbs) := hbr_nd c (by simp)
    set g₁ := Nat.gcd m a.natAbs
    set g₂ := Nat.gcd m b.natAbs
    set g₃ := Nat.gcd m c.natAbs
    rcases Nat.gcd_dvd_left m a.natAbs with ⟨e₁, hm1⟩
    rcases Nat.gcd_dvd_left m b.natAbs with ⟨e₂, hm2⟩
    rcases Nat.gcd_dvd_left m c.natAbs with ⟨e₃, hm3⟩
    have he1 : 2 ≤ e₁ := by
      rcases e₁ with _ | _ | e
      · omega
      · simp at hm1; exact absurd (hm1 ▸ Nat.gcd_dvd_right m a.natAbs) hnda
      · omega
    have he2 : 2 ≤ e₂ := by
      rcases e₂ with _ | _ | e
      · omega
      · simp at hm2; exact absurd (hm2 ▸ Nat.gcd_dvd_right m b.natAbs) hndb
      · omega
    have he3 : 2 ≤ e₃ := by
      rcases e₃ with _ | _ | e
      · omega
      · simp at hm3; exact absurd (hm3 ▸ Nat.gcd_dvd_right m c.natAbs) hndc
      · omega
    have h12 : ¬ (e₁ = 2 ∧ e₂ = 2) := by
      rintro ⟨rfl, rfl⟩
      exact no_two_index_two hsum3 hnda hndb hndc (by omega) (by omega)
    have h13 : ¬ (e₁ = 2 ∧ e₃ = 2) := by
      rintro ⟨rfl, rfl⟩
      have hsum' : (m : ℤ) ∣ a + c + b := by
        have : a + c + b = a + b + c := by ring
        rw [this]; exact hsum3
      exact no_two_index_two hsum' hnda hndc hndb (by omega) (by omega)
    have h23 : ¬ (e₂ = 2 ∧ e₃ = 2) := by
      rintro ⟨rfl, rfl⟩
      have hsum' : (m : ℤ) ∣ b + c + a := by
        have : b + c + a = a + b + c := by ring
        rw [this]; exact hsum3
      exact no_two_index_two hsum' hndb hndc hnda (by omega) (by omega)
    have hcop3 : ∀ d : ℕ, d ∣ m → d ∣ g₁ → d ∣ g₂ → d ∣ g₃ → d = 1 := by
      intro d hdm d1 d2 d3
      apply hcop_br d hdm
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hka | hkb | hkc
      · rw [hka]; exact Nat.dvd_trans d1 (Nat.gcd_dvd_right m a.natAbs)
      · rw [hkb]; exact Nat.dvd_trans d2 (Nat.gcd_dvd_right m b.natAbs)
      · rw [hkc]; exact Nat.dvd_trans d3 (Nat.gcd_dvd_right m c.natAbs)
    have hlt : g₁ + g₂ + g₃ ≤ m + 1 := by
      by_contra hge
      exact triple_div_impossible_unordered he1 he2 he3 h12 h13 h23
        hm1.symm hm2.symm hm3.symm hcop3 (by omega)
    have hg1le : g₁ ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m a.natAbs)
    have hg2le : g₂ ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m b.natAbs)
    have hg3le : g₃ ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m c.natAbs)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ramContrib, List.length_cons, List.length_nil]
    omega
  | a :: b :: c :: d :: rest =>
    have hge := two_mul_sum_ramContrib_ge m hm (a :: b :: c :: d :: rest) hbr_nd
    have hlen : (a :: b :: c :: d :: rest).length = rest.length + 4 := by simp
    rw [hlen] at hge ⊢
    have h4 : 4 * m ≤ (rest.length + 4) * m := by
      have : 4 ≤ rest.length + 4 := by omega
      exact Nat.mul_le_mul_right m this
    omega

/-!
## Section 2: Concrete Rational Algebra Helpers & Examples 1–3
-/

private lemma rat_div_cancel_eq {a b c d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have h1 : (a * b⁻¹) * (b * d) = (c * d⁻¹) * (b * d) := by
    calc (a * b⁻¹) * (b * d) = a * (b⁻¹ * b) * d := by ring
      _ = a * 1 * d := by rw [inv_mul_cancel₀ hb]
      _ = a * d := by ring
      _ = c * b := h
      _ = c * 1 * b := by ring
      _ = c * (d⁻¹ * d) * b := by rw [inv_mul_cancel₀ hd]
      _ = (c * d⁻¹) * (b * d) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hb hd) h1

private lemma rat_pow_eq_zero_iff {z : ℚ} {d : ℕ} (hd : 1 ≤ d) :
    z ^ d = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact pow_ne_zero d hz h
  · intro h
    rw [h]
    rcases d with _ | d
    · omega
    · simp [pow_succ]

lemma example1_proof :
    (∀ x : ℚ, x ≠ 1 / 4 → x ≠ 1 →
        (-2 : ℚ) / ((1 - 4 * x) * (1 - x)) =
          (2 / 3) / (x - 1 / 4) - (2 / 3) / (x - 1)) ∧
    isIrreducibleKummer 3 [2, -2] ∧
    branchCount 3 [2, -2] = 2 ∧
    twoGenus 3 [2, -2] = 0 ∧
    (∀ t : ℚ, t ^ 3 ≠ 4 →
      (ex1X t - 1) ^ 2 * (ex1Y t) ^ 3 = (4 * ex1X t - 1) ^ 2 ∧
      (1 - 4 * ex1X t) * (1 - ex1X t) * ex1YDeriv t + 2 * ex1Y t * ex1XDeriv t = 0) ∧
    (∀ z : ℚ, z ≠ 0 → 4 * z ^ 3 ≠ 1 →
      (ex1bX z - 1) ^ 2 * (ex1bY z) ^ 3 = (4 * ex1bX z - 1) ^ 2 ∧
      (1 - 4 * ex1bX z) * (1 - ex1bX z) * ex1bYDeriv z + 2 * ex1bY z * ex1bXDeriv z = 0) ∧
    (∀ z : ℚ, 4 * z ^ 3 ≠ 1 → (z ^ 2 = 0 ↔ ex1bXDeriv z = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    have h1 : x - 1 / 4 ≠ 0 := sub_ne_zero.mpr hx1
    have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx2
    have h3 : (1 - 4 * x) * (1 - x) ≠ 0 := by
      have : (1 - 4 * x) * (1 - x) = 4 * (x - 1 / 4) * (x - 1) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by decide) h1) h2
    have hrhs : (2 / 3 : ℚ) / (x - 1 / 4) - (2 / 3) / (x - 1) =
        ((2 / 3) * (x - 1) - (2 / 3) * (x - 1 / 4)) / ((x - 1 / 4) * (x - 1)) := by
      have hmul : ((2 / 3 : ℚ) / (x - 1 / 4) - (2 / 3) / (x - 1)) * ((x - 1 / 4) * (x - 1)) =
          ((2 / 3) * (x - 1) - (2 / 3) * (x - 1 / 4)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc ((2 / 3 : ℚ) * (x - 1 / 4)⁻¹ - 2 / 3 * (x - 1)⁻¹) * ((x - 1 / 4) * (x - 1))
            = (2 / 3) * ((x - 1 / 4)⁻¹ * (x - 1 / 4)) * (x - 1) -
              (2 / 3) * ((x - 1)⁻¹ * (x - 1)) * (x - 1 / 4) := by ring
          _ = (2 / 3) * 1 * (x - 1) - (2 / 3) * 1 * (x - 1 / 4) := by
              rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]
          _ = (2 / 3) * (x - 1) - (2 / 3) * (x - 1 / 4) := by ring
      exact mul_right_cancel₀ (mul_ne_zero h1 h2) (by
        rw [hmul, div_mul_cancel₀ _ (mul_ne_zero h1 h2)])
    rw [hrhs]
    exact rat_div_cancel_eq h3 (mul_ne_zero h1 h2) (by ring)
  · exact ⟨by omega, by decide⟩
  · decide
  · decide
  · intro t ht
    have hd : t ^ 3 - 4 ≠ 0 := sub_ne_zero.mpr ht
    have h1 : ex1X t - 1 = 3 / (t ^ 3 - 4) := by
      unfold ex1X
      apply mul_right_cancel₀ hd
      rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      ring
    have h4 : 4 * ex1X t - 1 = 3 * t ^ 3 / (t ^ 3 - 4) := by
      unfold ex1X
      apply mul_right_cancel₀ hd
      rw [sub_mul, mul_assoc, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      ring
    constructor
    · rw [h1, h4]
      unfold ex1Y
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    · have h1' : 1 - ex1X t = -3 / (t ^ 3 - 4) := by
        have : 1 - ex1X t = -(ex1X t - 1) := by ring
        rw [this, h1, div_eq_mul_inv, div_eq_mul_inv]; ring
      have h4' : 1 - 4 * ex1X t = -3 * t ^ 3 / (t ^ 3 - 4) := by
        have : 1 - 4 * ex1X t = -(4 * ex1X t - 1) := by ring
        rw [this, h4, div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [h1', h4']
      unfold ex1Y ex1XDeriv ex1YDeriv
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hsq : ((t ^ 3 - 4) ^ 2)⁻¹ = (t ^ 3 - 4)⁻¹ * (t ^ 3 - 4)⁻¹ := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hd)
        rw [inv_mul_cancel₀ (pow_ne_zero 2 hd)]
        symm
        calc (t ^ 3 - 4)⁻¹ * (t ^ 3 - 4)⁻¹ * (t ^ 3 - 4) ^ 2
            = ((t ^ 3 - 4)⁻¹ * (t ^ 3 - 4)) * ((t ^ 3 - 4)⁻¹ * (t ^ 3 - 4)) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hd]
          _ = 1 := by ring
      rw [hsq]
      ring
  · intro z hz hd'
    have hd : 1 - 4 * z ^ 3 ≠ 0 := by
      intro h; apply hd'
      have : 4 * z ^ 3 = 1 - (1 - 4 * z ^ 3) := by ring
      rw [this, h]; ring
    have h1 : ex1bX z - 1 = 3 * z ^ 3 / (1 - 4 * z ^ 3) := by
      unfold ex1bX
      apply mul_right_cancel₀ hd
      rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      ring
    have h4 : 4 * ex1bX z - 1 = 3 / (1 - 4 * z ^ 3) := by
      unfold ex1bX
      apply mul_right_cancel₀ hd
      rw [sub_mul, mul_assoc, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      ring
    have hsq : ((1 - 4 * z ^ 3) ^ 2)⁻¹ = (1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3)⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hd)
      rw [inv_mul_cancel₀ (pow_ne_zero 2 hd)]
      symm
      calc (1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3) ^ 2
          = ((1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3)) * ((1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3)) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hd]
        _ = 1 := by ring
    constructor
    · rw [h1, h4]
      unfold ex1bY
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hz6 : (z ^ 2)⁻¹ ^ 3 * z ^ 6 = 1 := by
        calc (z ^ 2)⁻¹ ^ 3 * z ^ 6 = ((z ^ 2)⁻¹ * z ^ 2) ^ 3 := by ring
          _ = 1 ^ 3 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hz)]
          _ = 1 := by ring
      calc (3 * z ^ 3 * (1 - 4 * z ^ 3)⁻¹) ^ 2 * (1 * (z ^ 2)⁻¹) ^ 3
          = 9 * ((z ^ 2)⁻¹ ^ 3 * z ^ 6) * (1 - 4 * z ^ 3)⁻¹ ^ 2 := by ring
        _ = 9 * 1 * (1 - 4 * z ^ 3)⁻¹ ^ 2 := by rw [hz6]
        _ = (3 * (1 - 4 * z ^ 3)⁻¹) ^ 2 := by ring
    · have h1' : 1 - ex1bX z = -3 * z ^ 3 / (1 - 4 * z ^ 3) := by
        have : 1 - ex1bX z = -(ex1bX z - 1) := by ring
        rw [this, h1, div_eq_mul_inv, div_eq_mul_inv]; ring
      have h4' : 1 - 4 * ex1bX z = -3 / (1 - 4 * z ^ 3) := by
        have : 1 - 4 * ex1bX z = -(4 * ex1bX z - 1) := by ring
        rw [this, h4, div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [h1', h4']
      unfold ex1bY ex1bXDeriv ex1bYDeriv
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hsq]
      have hz2 : (z ^ 2)⁻¹ * z ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hz)
      have hz3 : (z ^ 3)⁻¹ * z ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hz)
      calc -3 * (1 - 4 * z ^ 3)⁻¹ * (-3 * z ^ 3 * (1 - 4 * z ^ 3)⁻¹) * (-2 * (z ^ 3)⁻¹) +
            2 * (1 * (z ^ 2)⁻¹) * (9 * z ^ 2 * ((1 - 4 * z ^ 3)⁻¹ * (1 - 4 * z ^ 3)⁻¹))
          = -18 * ((z ^ 3)⁻¹ * z ^ 3) * (1 - 4 * z ^ 3)⁻¹ ^ 2 +
            18 * ((z ^ 2)⁻¹ * z ^ 2) * (1 - 4 * z ^ 3)⁻¹ ^ 2 := by ring
        _ = -18 * 1 * (1 - 4 * z ^ 3)⁻¹ ^ 2 + 18 * 1 * (1 - 4 * z ^ 3)⁻¹ ^ 2 := by
            rw [hz3, hz2]
        _ = 0 := by ring
  · intro z hd'
    have hd : 1 - 4 * z ^ 3 ≠ 0 := by
      intro h; apply hd'
      have : 4 * z ^ 3 = 1 - (1 - 4 * z ^ 3) := by ring
      rw [this, h]; ring
    unfold ex1bXDeriv
    rw [div_eq_mul_inv]
    have hinv : ((1 - 4 * z ^ 3) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hd)
    constructor
    · intro h; rw [h]; ring
    · intro h
      have h9z : 9 * z ^ 2 = 0 := (mul_eq_zero.mp h).resolve_right hinv
      exact (mul_eq_zero.mp h9z).resolve_left (by decide)

lemma example2_proof :
    (∀ x : ℚ, x ≠ 1 / 4 → x ≠ 0 →
        (-2 : ℚ) / ((1 - 4 * x) * x) = 2 / (x - 1 / 4) - 2 / x) ∧
    isIrreducibleKummer 1 [2, -2] ∧
    branchCount 1 [2, -2] = 0 ∧
    twoGenus 1 [2, -2] = 0 ∧
    (∀ x : ℚ, x ≠ 0 →
      ex2Y x = 16 - 8 / x + 1 / x ^ 2 ∧
      (1 - 4 * x) * x * ex2YDeriv x + 2 * ex2Y x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx0
    have h1 : x - 1 / 4 ≠ 0 := sub_ne_zero.mpr hx1
    have h3 : (1 - 4 * x) * x ≠ 0 := by
      have : (1 - 4 * x) * x = -4 * (x - 1 / 4) * x := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by decide) h1) hx0
    have hrhs : (2 : ℚ) / (x - 1 / 4) - 2 / x =
        (2 * x - 2 * (x - 1 / 4)) / ((x - 1 / 4) * x) := by
      apply mul_right_cancel₀ (mul_ne_zero h1 hx0)
      rw [div_mul_cancel₀ _ (mul_ne_zero h1 hx0)]
      calc (2 / (x - 1 / 4) - 2 / x) * ((x - 1 / 4) * x)
          = (2 / (x - 1 / 4) * (x - 1 / 4)) * x - (2 / x * x) * (x - 1 / 4) := by ring
        _ = 2 * x - 2 * (x - 1 / 4) := by rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ hx0]
    rw [hrhs]
    exact rat_div_cancel_eq h3 (mul_ne_zero h1 hx0) (by ring)
  · exact ⟨by omega, by decide⟩
  · decide
  · decide
  · intro x hx
    unfold ex2Y ex2YDeriv
    constructor
    · apply mul_right_cancel₀ (pow_ne_zero 2 hx)
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hx), mul_one]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc (4 * x - 1) ^ 2 = 16 * x ^ 2 - 8 * 1 * x + 1 * 1 := by ring
        _ = 16 * x ^ 2 - 8 * (x⁻¹ * x) * x + 1 * ((x ^ 2)⁻¹ * x ^ 2) := by
            rw [inv_mul_cancel₀ hx, inv_mul_cancel₀ (pow_ne_zero 2 hx)]
        _ = (16 - 8 * x⁻¹ + 1 * (x ^ 2)⁻¹) * x ^ 2 := by ring
    · apply mul_right_cancel₀ (pow_ne_zero 3 hx)
      rw [zero_mul, add_mul, div_eq_mul_inv, div_eq_mul_inv]
      have hx3 : (x ^ 3)⁻¹ * x ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hx)
      have hx2 : (x ^ 2)⁻¹ * x ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx)
      calc (1 - 4 * x) * x * (2 * (4 * x - 1) * (x ^ 3)⁻¹) * x ^ 3 +
            2 * ((4 * x - 1) ^ 2 * (x ^ 2)⁻¹) * x ^ 3
          = (1 - 4 * x) * x * (2 * (4 * x - 1)) * ((x ^ 3)⁻¹ * x ^ 3) +
            2 * (4 * x - 1) ^ 2 * x * ((x ^ 2)⁻¹ * x ^ 2) := by ring
        _ = (1 - 4 * x) * x * (2 * (4 * x - 1)) * 1 + 2 * (4 * x - 1) ^ 2 * x * 1 := by
            rw [hx3, hx2]
        _ = 0 := by ring

lemma example3_proof :
    (∀ x : ℚ, x ≠ 1 → x ≠ -1 →
        -x / (2 * (1 - x) * (x + 1)) = (1 / 4) / (x - 1) + (1 / 4) / (x + 1)) ∧
    isIrreducibleKummer 4 [1, 1] ∧
    branchCount 4 [1, 1] = 3 ∧
    twoGenus 4 [1, 1] = 2 ∧
    (∀ x y y' : ℚ, y ≠ 0 → y ^ 4 = x ^ 2 - 1 → 4 * y ^ 3 * y' = 2 * x →
      2 * (1 - x) * (x + 1) * y' + x * y = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have h2 : x + 1 ≠ 0 := by
      intro h
      apply hx2
      have hx_eq : x = (x + 1) - 1 := by ring
      rw [hx_eq, h]
      ring
    have h3 : 2 * (1 - x) * (x + 1) ≠ 0 := by
      have : 2 * (1 - x) * (x + 1) = -2 * (x - 1) * (x + 1) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by decide) h1) h2
    have hrhs : (1 / 4 : ℚ) / (x - 1) + (1 / 4) / (x + 1) =
        ((1 / 4) * (x + 1) + (1 / 4) * (x - 1)) / ((x - 1) * (x + 1)) := by
      apply mul_right_cancel₀ (mul_ne_zero h1 h2)
      rw [div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
      calc ((1 / 4 : ℚ) / (x - 1) + (1 / 4) / (x + 1)) * ((x - 1) * (x + 1))
          = ((1 / 4 : ℚ) / (x - 1) * (x - 1)) * (x + 1) +
            ((1 / 4 : ℚ) / (x + 1) * (x + 1)) * (x - 1) := by ring
        _ = (1 / 4) * (x + 1) + (1 / 4) * (x - 1) := by
            rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
    rw [hrhs]
    exact rat_div_cancel_eq h3 (mul_ne_zero h1 h2) (by ring)
  · exact ⟨by omega, by decide⟩
  · decide
  · decide
  · intro x y y' hy hcurv hderiv
    have hy3 : 2 * y ^ 3 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 3 hy)
    apply mul_left_cancel₀ hy3
    rw [mul_zero]
    calc 2 * y ^ 3 * (2 * (1 - x) * (x + 1) * y' + x * y)
        = (1 - x) * (x + 1) * (4 * y ^ 3 * y') + 2 * x * y ^ 4 := by ring
      _ = (1 - x) * (x + 1) * (2 * x) + 2 * x * (x ^ 2 - 1) := by rw [hderiv, hcurv]
      _ = 0 := by ring

/-!
## Section 3: Universal Kummer Parametrization & Polynomial Pole-Singularity Theorem
-/

lemma kummer_param_proof (r₁ r₂ : ℚ) (m d : ℕ) (hr : r₁ ≠ r₂)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (z : ℚ) (hz : z ^ m ≠ 1) :
    (z ≠ 0 → (kummerX r₁ r₂ m z - r₁) / (kummerX r₁ r₂ m z - r₂) = z ^ m) ∧
    (z ^ d = 0 ↔ kummerXDeriv r₁ r₂ m z = 0) := by
  have hzm : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hr12 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  have hr21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  constructor
  · intro _
    have h1 : kummerX r₁ r₂ m z - r₁ = (r₂ - r₁) * z ^ m / (z ^ m - 1) := by
      unfold kummerX
      apply mul_right_cancel₀ hzm
      rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hzm, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hzm, mul_one]
      ring
    have h2 : kummerX r₁ r₂ m z - r₂ = (r₂ - r₁) / (z ^ m - 1) := by
      unfold kummerX
      apply mul_right_cancel₀ hzm
      rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hzm, mul_one,
          div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hzm, mul_one]
      ring
    have h2ne : (r₂ - r₁) / (z ^ m - 1) ≠ 0 := by
      rw [div_eq_mul_inv]
      exact mul_ne_zero hr21 (inv_ne_zero hzm)
    rw [h1, h2]
    apply mul_right_cancel₀ h2ne
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h2ne, mul_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · unfold kummerXDeriv
    rw [rat_pow_eq_zero_iff hd, div_eq_mul_inv]
    have hden : ((z ^ m - 1) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hzm)
    have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor
    · intro hz0
      have hm1 : 1 ≤ m - 1 := by omega
      have hzp : z ^ (m - 1) = 0 := (rat_pow_eq_zero_iff hm1).mpr hz0
      rw [hzp]; ring
    · intro h
      have hnum : (m : ℚ) * (r₁ - r₂) * z ^ (m - 1) = 0 :=
        (mul_eq_zero.mp h).resolve_right hden
      have hzp : z ^ (m - 1) = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero hmne hr12)
      exact (rat_pow_eq_zero_iff (by omega)).mp hzp

private lemma evalPoly_polyAdd : ∀ (p q : List ℚ) (z : ℚ),
    evalPoly (polyAdd p q) z = evalPoly p z + evalPoly q z
  | [], q, z => by simp [polyAdd, evalPoly]
  | a :: p, [], z => by simp [polyAdd, evalPoly]
  | a :: p, b :: q, z => by
    simp only [polyAdd, evalPoly, evalPoly_polyAdd p q z]
    ring

private lemma evalPoly_polyScale : ∀ (c : ℚ) (p : List ℚ) (z : ℚ),
    evalPoly (polyScale c p) z = c * evalPoly p z
  | c, [], z => by simp [polyScale, evalPoly]
  | c, a :: p, z => by
    simp only [polyScale, evalPoly, evalPoly_polyScale c p z]
    ring

private lemma evalPoly_polyMul : ∀ (p q : List ℚ) (z : ℚ),
    evalPoly (polyMul p q) z = evalPoly p z * evalPoly q z
  | [], q, z => by simp [polyMul, evalPoly]
  | a :: p, q, z => by
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, evalPoly_polyMul p q z]
    ring

private lemma evalPoly_polyPow (p : List ℚ) : ∀ (n : ℕ) (z : ℚ),
    evalPoly (polyPow p n) z = (evalPoly p z) ^ n
  | 0, z => by simp [polyPow, evalPoly]
  | n + 1, z => by
    simp only [polyPow, evalPoly_polyMul, evalPoly_polyPow p n z, pow_succ']

private lemma evalPoly_derivPolyAux_succ : ∀ (k : ℕ) (p : List ℚ) (z : ℚ),
    evalPoly (derivPolyAux (k + 1) p) z = evalPoly (derivPolyAux k p) z + evalPoly p z
  | _, [], _ => by simp [derivPolyAux, evalPoly]
  | k, c :: cs, z => by
    simp only [derivPolyAux, evalPoly, evalPoly_derivPolyAux_succ (k + 1) cs z]
    push_cast
    ring

private lemma evalPoly_derivPolyAux_zero : ∀ (p : List ℚ) (z : ℚ),
    evalPoly (derivPolyAux 0 p) z = z * evalPoly (derivPoly p) z
  | [], _ => by simp [derivPolyAux, derivPoly, evalPoly]
  | _ :: cs, z => by simp [derivPolyAux, derivPoly, evalPoly]

private lemma evalPoly_derivPoly_cons_zero (p : List ℚ) (z : ℚ) :
    evalPoly (derivPoly (0 :: p)) z = evalPoly p z + z * evalPoly (derivPoly p) z := by
  change evalPoly (derivPolyAux 1 p) z = evalPoly p z + z * evalPoly (derivPoly p) z
  rw [evalPoly_derivPolyAux_succ 0 p z, evalPoly_derivPolyAux_zero p z]
  ring

private lemma evalPoly_derivPolyAux_add : ∀ (k : ℕ) (p q : List ℚ) (z : ℚ),
    evalPoly (derivPolyAux k (polyAdd p q)) z =
      evalPoly (derivPolyAux k p) z + evalPoly (derivPolyAux k q) z
  | _, [], q, z => by simp [polyAdd, derivPolyAux, evalPoly]
  | _, a :: p, [], z => by simp [polyAdd, derivPolyAux, evalPoly]
  | k, a :: p, b :: q, z => by
    simp only [polyAdd, derivPolyAux, evalPoly, evalPoly_derivPolyAux_add (k + 1) p q z]
    ring

private lemma evalPoly_derivPoly_polyAdd : ∀ (p q : List ℚ) (z : ℚ),
    evalPoly (derivPoly (polyAdd p q)) z =
      evalPoly (derivPoly p) z + evalPoly (derivPoly q) z
  | [], q, z => by simp [polyAdd, derivPoly, evalPoly]
  | a :: p, [], z => by simp [polyAdd, derivPoly, evalPoly]
  | a :: p, b :: q, z => by
    simp only [polyAdd, derivPoly]
    exact evalPoly_derivPolyAux_add 1 p q z

private lemma evalPoly_derivPolyAux_scale : ∀ (k : ℕ) (c : ℚ) (p : List ℚ) (z : ℚ),
    evalPoly (derivPolyAux k (polyScale c p)) z = c * evalPoly (derivPolyAux k p) z
  | _, _, [], _ => by simp [polyScale, derivPolyAux, evalPoly]
  | k, c, a :: p, z => by
    simp only [polyScale, derivPolyAux, evalPoly, evalPoly_derivPolyAux_scale (k + 1) c p z]
    ring

private lemma evalPoly_derivPoly_polyScale (c : ℚ) : ∀ (p : List ℚ) (z : ℚ),
    evalPoly (derivPoly (polyScale c p)) z = c * evalPoly (derivPoly p) z
  | [], _ => by simp [polyScale, derivPoly, evalPoly]
  | _ :: p, z => by
    simp only [polyScale, derivPoly]
    exact evalPoly_derivPolyAux_scale 1 c p z

private lemma evalPoly_derivPoly_polyMul : ∀ (p q : List ℚ) (z : ℚ),
    evalPoly (derivPoly (polyMul p q)) z =
      evalPoly (derivPoly p) z * evalPoly q z + evalPoly p z * evalPoly (derivPoly q) z
  | [], q, z => by simp [polyMul, derivPoly, evalPoly]
  | a :: p, q, z => by
    simp only [polyMul, evalPoly_derivPoly_polyAdd, evalPoly_derivPoly_polyScale,
      evalPoly_derivPoly_cons_zero, evalPoly_polyMul, evalPoly_derivPoly_polyMul p q z]
    have hcons : evalPoly (derivPoly (a :: p)) z = evalPoly (derivPoly (0 :: p)) z := by
      simp [derivPoly]
    rw [hcons, evalPoly_derivPoly_cons_zero]
    simp only [evalPoly]
    ring

private lemma evalPoly_derivPoly_linearPow (z₀ : ℚ) : ∀ (d : ℕ) (z : ℚ),
    evalPoly (derivPoly (polyPow [-z₀, 1] d)) z = (d : ℚ) * (z - z₀) ^ (d - 1)
  | 0, z => by simp [polyPow, derivPoly, derivPolyAux, evalPoly]
  | 1, z => by simp [polyPow, polyMul, polyScale, polyAdd, derivPoly, derivPolyAux, evalPoly]
  | n + 2, z => by
    have ih := evalPoly_derivPoly_linearPow z₀ (n + 1) z
    rw [polyPow, evalPoly_derivPoly_polyMul, evalPoly_polyPow, ih]
    have hlin : evalPoly [-z₀, 1] z = z - z₀ := by simp [evalPoly]; ring
    have hdlin : evalPoly (derivPoly [-z₀, 1]) z = 1 := by
      simp [derivPoly, derivPolyAux, evalPoly]
    rw [hlin, hdlin]
    have hs1 : n + 2 - 1 = n + 1 := rfl
    have hs2 : n + 1 - 1 = n := rfl
    rw [hs1, hs2]
    push_cast
    rw [pow_succ']
    ring

/-- Synthetic division by `(z - r)`: quotient polynomial of strictly smaller length. -/
private def polyDivLin (r : ℚ) : List ℚ → List ℚ
  | [] => []
  | _ :: [] => []
  | _ :: b :: cs => (evalPoly (b :: cs) r) :: polyDivLin r (b :: cs)

private lemma polyDivLin_length (r : ℚ) : ∀ (p : List ℚ),
    (polyDivLin r p).length = p.length - 1
  | [] => rfl
  | _ :: [] => rfl
  | _ :: b :: cs => by
    simp only [polyDivLin, List.length_cons, polyDivLin_length r (b :: cs)]
    omega

private lemma evalPoly_polyDivLin (r : ℚ) : ∀ (p : List ℚ) (z : ℚ),
    evalPoly p z = (z - r) * evalPoly (polyDivLin r p) z + evalPoly p r
  | [], z => by simp [polyDivLin, evalPoly]
  | a :: [], z => by simp [polyDivLin, evalPoly]
  | a :: b :: cs, z => by
    have ih := evalPoly_polyDivLin r (b :: cs) z
    change a + z * evalPoly (b :: cs) z =
      (z - r) * (evalPoly (b :: cs) r + z * evalPoly (polyDivLin r (b :: cs)) z) +
      (a + r * evalPoly (b :: cs) r)
    rw [ih]
    ring

private lemma evalPoly_zero_at_of_cofinite :
    ∀ (n : ℕ) (p : List ℚ), p.length ≤ n →
      ∀ (S : List ℚ), (∀ z : ℚ, z ∉ S → evalPoly p z = 0) →
      ∀ z₀ : ℚ, evalPoly p z₀ = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp _ _ z₀
    cases p with
    | nil => simp [evalPoly]
    | cons _ _ => simp at hp
  | succ n ih =>
    intro p hp S hzero z₀
    cases p with
    | nil => simp [evalPoly]
    | cons a rest =>
      -- Pick a rational r ∉ S (strictly larger than all elements of S, or 0 if S empty)
      let r : ℚ := S.foldl (fun acc x => if acc ≤ x then x + 1 else acc) 0
      have hr : r ∉ S := by
        have hgt : ∀ (l : List ℚ) (init : ℚ),
            init ≤ l.foldl (fun acc x => if acc ≤ x then x + 1 else acc) init ∧
            ∀ x ∈ l, x < l.foldl (fun acc x => if acc ≤ x then x + 1 else acc) init := by
          intro l
          induction l with
          | nil => intro init; exact ⟨le_refl _, by simp⟩
          | cons y ys ihl =>
            intro init
            simp only [List.foldl_cons]
            set init' := if init ≤ y then y + 1 else init
            have h1 := ihl init'
            have hinit : init ≤ init' := by
              dsimp [init']
              split
              · exact le_trans (by assumption) (le_of_lt (lt_add_of_pos_right y (by decide)))
              · exact le_refl _
            have hy : y < init' := by
              dsimp [init']
              split
              · exact lt_add_of_pos_right y (by decide)
              · exact lt_of_not_ge (by assumption)
            refine ⟨le_trans hinit h1.1, ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact lt_of_lt_of_le hy h1.1
            · exact h1.2 x hx
        intro hrS
        exact lt_irrefl r ((hgt S 0).2 r hrS)
      have hpr : evalPoly (a :: rest) r = 0 := hzero r hr
      set q := polyDivLin r (a :: rest)
      have hqlen : q.length ≤ n := by
        rw [polyDivLin_length]
        simp only [List.length_cons] at hp ⊢
        omega
      have hqzero : ∀ z : ℚ, z ∉ (r :: S) → evalPoly q z = 0 := by
        intro z hz
        simp only [List.mem_cons, not_or] at hz
        have hpz : evalPoly (a :: rest) z = 0 := hzero z hz.2
        have hdiv := evalPoly_polyDivLin r (a :: rest) z
        rw [hpz, hpr, add_zero] at hdiv
        exact (mul_eq_zero.mp hdiv.symm).resolve_left (sub_ne_zero.mpr hz.1)
      have hqz0 := ih q hqlen (r :: S) hqzero z₀
      have hdiv0 := evalPoly_polyDivLin r (a :: rest) z₀
      rw [hqz0, hpr] at hdiv0
      simpa using hdiv0

lemma poly_pole_singularity (A B P Q₁ X' : List ℚ) (z₀ : ℚ) (d : ℕ)
    (hd : 1 ≤ d) (hP : evalPoly P z₀ ≠ 0) (hQ₁ : evalPoly Q₁ z₀ ≠ 0)
    (hode : ∀ z : ℚ,
      evalPoly A z * (evalPoly (derivPoly P) z * evalPoly (polyMul (polyPow [-z₀, 1] d) Q₁) z -
        evalPoly P z * evalPoly (derivPoly (polyMul (polyPow [-z₀, 1] d) Q₁)) z) +
      evalPoly B z * evalPoly P z * evalPoly (polyMul (polyPow [-z₀, 1] d) Q₁) z *
        evalPoly X' z = 0) :
    evalPoly A z₀ = 0 := by
  let lin : List ℚ := [-z₀, 1]
  let R : List ℚ :=
    polyAdd
      (polyMul A
        (polyAdd
          (polyMul (derivPoly P) (polyMul lin Q₁))
          (polyScale (-1)
            (polyMul P (polyAdd (polyScale (d : ℚ) Q₁) (polyMul lin (derivPoly Q₁)))))))
      (polyMul B (polyMul P (polyMul lin (polyMul Q₁ X'))))
  have hR_zero : ∀ z : ℚ, z ∉ [z₀] → evalPoly R z = 0 := by
    intro z hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    have hpow_ne : (z - z₀) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hne
    have hpow_eq : (z - z₀) ^ d = (z - z₀) ^ (d - 1) * (z - z₀) := by
      rcases d with _ | d
      · omega
      · simp [pow_succ]
    have hlin : evalPoly lin z = z - z₀ := by simp [lin, evalPoly]; ring
    have h1 := hode z
    simp only [evalPoly_polyMul, evalPoly_derivPoly_polyMul, evalPoly_polyPow,
      evalPoly_derivPoly_linearPow] at h1
    have hlin' : evalPoly [-z₀, 1] z = z - z₀ := by simp [evalPoly]; ring
    rw [hlin', hpow_eq] at h1
    have hR_eval : evalPoly R z =
        evalPoly A z * (evalPoly (derivPoly P) z * ((z - z₀) * evalPoly Q₁ z) -
          evalPoly P z * ((d : ℚ) * evalPoly Q₁ z + (z - z₀) * evalPoly (derivPoly Q₁) z)) +
        evalPoly B z * evalPoly P z * ((z - z₀) * evalPoly Q₁ z) * evalPoly X' z := by
      simp only [R, evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyScale, hlin]
      ring
    have hfac : (z - z₀) ^ (d - 1) * evalPoly R z = 0 := by
      rw [hR_eval]
      calc (z - z₀) ^ (d - 1) *
            (evalPoly A z * (evalPoly (derivPoly P) z * ((z - z₀) * evalPoly Q₁ z) -
              evalPoly P z * ((d : ℚ) * evalPoly Q₁ z + (z - z₀) * evalPoly (derivPoly Q₁) z)) +
            evalPoly B z * evalPoly P z * ((z - z₀) * evalPoly Q₁ z) * evalPoly X' z)
          = evalPoly A z *
              (evalPoly (derivPoly P) z * ((z - z₀) ^ (d - 1) * (z - z₀) * evalPoly Q₁ z) -
              evalPoly P z *
                ((d : ℚ) * (z - z₀) ^ (d - 1) * evalPoly Q₁ z +
                  (z - z₀) ^ (d - 1) * (z - z₀) * evalPoly (derivPoly Q₁) z)) +
            evalPoly B z * evalPoly P z * ((z - z₀) ^ (d - 1) * (z - z₀) * evalPoly Q₁ z) *
              evalPoly X' z := by ring
        _ = 0 := h1
    exact (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have hRz0 : evalPoly R z₀ = 0 :=
    evalPoly_zero_at_of_cofinite R.length R (le_refl _) [z₀] hR_zero z₀
  have hlin0 : evalPoly lin z₀ = 0 := by simp [lin, evalPoly]
  have hRz0_simp : evalPoly R z₀ = -(d : ℚ) * evalPoly A z₀ * evalPoly P z₀ * evalPoly Q₁ z₀ := by
    simp only [R, evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyScale, hlin0]
    ring
  rw [hRz0_simp] at hRz0
  have hdne : -(d : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h1 : -(d : ℚ) * evalPoly A z₀ * evalPoly P z₀ = 0 := (mul_eq_zero.mp hRz0).resolve_right hQ₁
  have h2 : -(d : ℚ) * evalPoly A z₀ = 0 := (mul_eq_zero.mp h1).resolve_right hP
  exact (mul_eq_zero.mp h2).resolve_left hdne

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_406342.main :=
  ⟨OMA.kummer_genus_classification, OMA.example1_proof, OMA.example2_proof, OMA.example3_proof,
    ⟨OMA.kummer_param_proof, OMA.poly_pole_singularity⟩⟩
