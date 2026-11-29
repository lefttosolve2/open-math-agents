import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib
namespace OMAProof85803H1
open EuclideanGeometry
open scoped Classical
lemma window_card (n k j : ℕ) (hk : 0 < k) :
    ((Finset.range n).filter (fun r => r * k / n = j)).card ≤ n / k + 1 := by
  set R := (Finset.range n).filter (fun r => r * k / n = j) with hR
  rcases R.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  have hn : 0 < n := by
    obtain ⟨r, hr⟩ := h
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    omega
  set m := R.min' h with hm
  have hmR : m ∈ R := R.min'_mem h
  have hsub : R ⊆ Finset.Icc m (m + n / k) := by
    intro r hr
    have hmr : m ≤ r := R.min'_le r hr
    have h1 : j * n ≤ m * k := by
      have := Nat.div_mul_le_self (m * k) n
      rw [(Finset.mem_filter.mp hmR).2] at this; exact this
    have h2 : r * k < (j + 1) * n := by
      have := Nat.lt_mul_div_succ (r * k) hn
      rw [(Finset.mem_filter.mp hr).2] at this
      linarith
    have h3 : (r - m) * k < n := by
      have : (r - m) * k = r * k - m * k := Nat.sub_mul r m k
      rw [this]
      have : (j + 1) * n = j * n + n := by ring
      omega
    have h4 : r - m ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr h3.le
    exact Finset.mem_Icc.mpr ⟨hmr, by omega⟩
  calc R.card ≤ (Finset.Icc m (m + n / k)).card := Finset.card_le_card hsub
    _ = n / k + 1 := by rw [Nat.card_Icc]; generalize n / k = q; omega

theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H1 := by
  intro ε hε
  refine ⟨⌈2 / ε⌉₊ + 1, ⌈2 / ε⌉₊ + 1, by omega, by omega, ?_⟩
  intro α β _ L P key B hM hkey hB hlin
  classical
  set k := ⌈2 / ε⌉₊ + 1 with hk
  have hkpos : 0 < k := by omega
  set n := L.card with hn
  have hnpos : 0 < n := by omega
  let r : α → ℕ := fun a => (L.filter (fun b => key b < key a)).card
  have hrlt : ∀ a ∈ L, r a < n := by
    intro a ha
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨a, ha, ?_⟩
    simp
  have hrmono : ∀ a ∈ L, ∀ b ∈ L, key a < key b → r a < r b := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, ?_⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_trans (Finset.mem_filter.mp hz).2 hab⟩
    · simp
  have hrinj : Set.InjOn r (L : Set α) := by
    intro a ha b hb h
    by_contra hne
    have hk' : key a ≠ key b := fun h' => hne (hkey ha hb h')
    rcases lt_or_gt_of_ne hk' with h1 | h1
    · exact (ne_of_lt (hrmono a ha b hb h1)) h
    · exact (ne_of_lt (hrmono b hb a ha h1)) h.symm
  let c : α → Fin k := fun a => ⟨min (r a * k / n) (k - 1), by omega⟩
  have hcval : ∀ a ∈ L, (c a : ℕ) = r a * k / n := by
    intro a ha
    have : r a * k / n < k := by
      rw [Nat.div_lt_iff_lt_mul hnpos]
      have := hrlt a ha
      nlinarith
    show min (r a * k / n) (k - 1) = r a * k / n
    omega
  refine ⟨c, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 : r a * k / n < r b * k / n := by
      rw [← hcval a ha, ← hcval b hb]; exact hab
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with h2 | h2
    · have := hrmono b hb a ha h2
      have : r b * k / n ≤ r a * k / n := Nat.div_le_div_right (Nat.mul_le_mul_right _ this.le)
      omega
    · rw [hkey hb ha h2] at h1; exact lt_irrefl _ h1
  · -- bad blocks inject into pairs in a common class
    set Pairs := (L ×ˢ L).filter (fun xy : α × α => xy.1 ≠ xy.2 ∧ c xy.1 = c xy.2) with hPairs
    set Bad := P.filter (fun p => ¬ Set.InjOn c (B p : Set α)) with hBad
    have hbadex : ∀ p ∈ Bad, ∃ xy ∈ Pairs, xy.1 ∈ B p ∧ xy.2 ∈ B p := by
      intro p hp
      obtain ⟨hpP, hni⟩ := Finset.mem_filter.mp hp
      simp only [Set.InjOn, not_forall] at hni
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := hni
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hB p hpP).1 hx, (hB p hpP).1 hy⟩, hne, hxy⟩, hx, hy⟩
    obtain ⟨a0, -⟩ := Finset.card_pos.mp hnpos
    let pick : β → α × α := fun p =>
      if h : ∃ xy ∈ Pairs, xy.1 ∈ B p ∧ xy.2 ∈ B p then h.choose else (a0, a0)
    have hpick : ∀ p ∈ Bad, pick p ∈ Pairs ∧ (pick p).1 ∈ B p ∧ (pick p).2 ∈ B p := by
      intro p hp
      have h := hbadex p hp
      simp only [pick, dif_pos h]
      exact h.choose_spec
    have hBadle : Bad.card ≤ Pairs.card := by
      refine Finset.card_le_card_of_injOn pick (fun p hp => (hpick p hp).1) ?_
      intro p hp q hq h
      obtain ⟨h1, h2, h3⟩ := hpick p hp
      obtain ⟨-, h2', h3'⟩ := hpick q hq
      have hne := (Finset.mem_filter.mp h1).2.1
      apply hlin p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      have hsub : ({(pick p).1, (pick p).2} : Finset α) ⊆ B p ∩ B q := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h2, by rw [h]; exact h2'⟩
        · exact Finset.mem_inter.mpr ⟨h3, by rw [h]; exact h3'⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    have hPairsle : Pairs.card ≤ n * (n / k + 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
        (fun xy hxy => (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1)]
      calc _ ≤ ∑ x ∈ L, (n / k + 1) := Finset.sum_le_sum (fun x hx => ?_)
        _ = n * (n / k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      refine le_trans ?_ (window_card n k (r x * k / n) hkpos)
      refine Finset.card_le_card_of_injOn (fun xy => r xy.2) ?_ ?_
      · intro xy hxy
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hxy
        obtain ⟨h1a, -, h1c⟩ := Finset.mem_filter.mp h1
        obtain ⟨hx1, hy1⟩ := Finset.mem_product.mp h1a
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrlt _ hy1), ?_⟩
        rw [← hcval _ hy1, ← h1c, hcval _ hx1, h2]
      · intro xy hxy xy' hxy' h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hxy
        obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hxy'
        have hy := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have hy' := (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2
        exact Prod.ext (h2.trans h2'.symm) (hrinj hy hy' h)
    have hsplit := Finset.card_filter_add_card_filter_not (s := P)
      (p := fun p => Set.InjOn c (B p : Set α))
    have hk2 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hkR : 2 / ε ≤ (k : ℝ) := by rw [hk]; push_cast; linarith
    have hnR : 2 / ε ≤ (n : ℝ) := by
      have : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
      push_cast at this; linarith
    have hkpos' : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hnpos' : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
    have hnk : (n : ℝ) / k ≤ ε * n / 2 := by
      rw [div_le_iff₀ hkpos']
      have : 2 ≤ ε * k := by have := (div_le_iff₀ hε).mp hkR; linarith
      nlinarith
    have hone : (1 : ℝ) ≤ ε * n / 2 := by
      have := (div_le_iff₀ hε).mp hnR; linarith
    have hB1 : (Bad.card : ℝ) ≤ (n : ℝ) * ((n / k : ℕ) + 1) := by
      have := hBadle.trans hPairsle
      exact_mod_cast this
    have hB2 : (Bad.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      have : (n : ℝ) * (((n / k : ℕ) : ℝ) + 1) ≤ (n : ℝ) * (ε * n / 2 + ε * n / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hnpos'.le
      nlinarith
    have hs : ((P.filter (fun p => Set.InjOn c (B p : Set α))).card : ℝ) + Bad.card = P.card := by
      exact_mod_cast hsplit
    linarith

end OMAProof85803H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H1 := OMAProof85803H1.main
