import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1
import Mathlib
namespace OMAProof88809H1
open EuclideanGeometry
open scoped Classical
lemma few_small (V : Finset ℝ) (k : ℕ) (y : ℝ) :
    (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card ≤ k := by
  have key : ∀ z z' : ℝ, z ∈ V → y < z → z < z' →
      (V.filter (fun v => y < v ∧ v < z)).card < (V.filter (fun v => y < v ∧ v < z')).card := by
    intro z z' hzV hyz hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨z, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1, lt_trans hw.2.2 hlt⟩
    · simp only [Finset.mem_filter]; exact ⟨hzV, hyz, hlt⟩
    · simp
  have h := Finset.card_le_card_of_injOn
    (s := V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k))
    (t := Finset.range k) (fun z => (V.filter (fun v => y < v ∧ v < z)).card) ?_ ?_
  · simpa using h
  · intro z hz
    have := (Finset.mem_filter.mp hz).2.2
    simpa using this
  · intro z hz z' hz' he
    have hz1 := Finset.mem_filter.mp hz
    have hz1' := Finset.mem_filter.mp hz'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd he (ne_of_lt (key z z' hz1.1 hz1.2.1 hlt))
    · exact absurd he (ne_of_gt (key z' z hz1'.1 hz1'.2.1 hlt))

lemma pair_small {ι : Type*} (Q : Finset ι) (V : Finset ℝ) (lo hi : ι → ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Q, lo q ∈ V ∧ hi q ∈ V ∧ lo q < hi q)
    (hinj : Set.InjOn (fun q => (lo q, hi q)) (Q : Set ι)) :
    (Q.filter (fun q => (V.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card ≤ V.card * k := by
  calc _ ≤ ((V ×ˢ V).filter (fun yz : ℝ × ℝ => yz.1 < yz.2 ∧
          (V.filter (fun v => yz.1 < v ∧ v < yz.2)).card < k)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (lo q, hi q))
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, b, c⟩ := hmem q hq1
          show (lo q, hi q) ∈ (V ×ˢ V).filter _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a, b⟩, c, hq2⟩
        · exact hinj.mono (fun q hq => (Finset.mem_filter.mp hq).1)
    _ = ∑ y ∈ V, (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_filter]
    _ ≤ ∑ y ∈ V, k := Finset.sum_le_sum (fun y _ => few_small V k y)
    _ = V.card * k := by rw [Finset.sum_const, smul_eq_mul]


theorem main : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H1 := by
  intro c hc
  refine ⟨c ^ 2 / 8, by positivity, ⌈8 / c⌉₊ + 1, ?_⟩
  intro n hM S hSn E hE hT
  classical
  have hnc : 8 ≤ c * (n : ℝ) := by
    have h1 : (8 / c : ℝ) ≤ ⌈8 / c⌉₊ := Nat.le_ceil _
    have h2 : ((⌈8 / c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h2
    have : 8 / c ≤ (n : ℝ) := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hnpos : (0 : ℝ) < n := by
    by_contra hh; push Not at hh; nlinarith
  have hSnR : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  let lo : ℝ × ℝ → ℝ := fun q => q.1
  let hi : ℝ × ℝ → ℝ := fun q => q.2
  have hmemW : ∀ q ∈ E, lo q ∈ S ∧ hi q ∈ S ∧ lo q < hi q := hE
  have hinjlh : Set.InjOn (fun q => (lo q, hi q)) (E : Set (ℝ × ℝ)) :=
    fun q _ q' _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  set k := ⌊c * (n : ℝ) / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ c * n / 2 := Nat.floor_le (by positivity)
  have hk2 : c * n / 2 - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (c * (n : ℝ) / 2); linarith
  have hsmall := pair_small E S lo hi k hmemW hinjlh
  set G := E.filter (fun q => ¬ (S.filter (fun v => lo q < v ∧ v < hi q)).card < k) with hG
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun q => (S.filter (fun v => lo q < v ∧ v < hi q)).card < k)
  have hGcard : c * (n : ℝ) ^ 2 / 2 ≤ G.card := by
    have h1 : ((E.filter (fun q => (S.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card : ℝ)
        ≤ S.card * k := by exact_mod_cast hsmall
    have h2 : ((E.filter (fun q => (S.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card : ℝ)
        + G.card = E.card := by exact_mod_cast hsplit
    have h3 : (S.card : ℝ) * k ≤ n * (c * n / 2) :=
      mul_le_mul hSnR hk1 (Nat.cast_nonneg _) hnpos.le
    nlinarith
  have hswap : ∑ q ∈ G, (S.filter (fun v => lo q < v ∧ v < hi q)).card =
      ∑ v ∈ S, (G.filter (fun q => lo q < v ∧ v < hi q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : G.card * k ≤ ∑ q ∈ G, (S.filter (fun v => lo q < v ∧ v < hi q)).card := by
    have := Finset.card_nsmul_le_sum G (fun q => (S.filter (fun v => lo q < v ∧ v < hi q)).card) k
      (fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2)
    simpa [smul_eq_mul] using this
  rw [hswap] at hlow
  have hGpos : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hGcard
  have hSne : S.Nonempty := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by exact_mod_cast hGpos : 0 < G.card)
    exact ⟨q.1, (hE q (Finset.mem_filter.mp hq).1).1⟩
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  have hsumle : ∑ v ∈ S, ((G.card : ℝ) * k / S.card) ≤
      ∑ v ∈ S, ((G.filter (fun q => lo q < v ∧ v < hi q)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((G.card * k : ℕ) : ℝ) ≤
        ((∑ v ∈ S, (G.filter (fun q => lo q < v ∧ v < hi q)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlow
    push_cast at this
    rw [mul_div_cancel₀ _ hSpos.ne']
    exact this
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le hSne hsumle
  refine ⟨v, ?_⟩
  have hsub : G.filter (fun q => lo q < v ∧ v < hi q) ⊆ E.filter (fun e => e.1 < v ∧ v < e.2) := by
    intro q hq
    obtain ⟨hqG, hq2⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqG).1, hq2⟩
  have hcard := Finset.card_le_card hsub
  have hcardR : ((G.filter (fun q => lo q < v ∧ v < hi q)).card : ℝ) ≤
      ((E.filter (fun e => e.1 < v ∧ v < e.2)).card : ℝ) := by exact_mod_cast hcard
  have hk3 : c * n / 4 ≤ (k : ℝ) := by linarith
  have e1 : (c * n ^ 2 / 2) * (c * n / 4) ≤ (G.card : ℝ) * k :=
    mul_le_mul hGcard hk3 (by positivity) (by positivity)
  have e2 : c ^ 2 / 8 * (n : ℝ) ^ 2 = (c * n ^ 2 / 2) * (c * n / 4) / n := by
    field_simp; ring
  rw [e2]
  calc (c * n ^ 2 / 2) * (c * n / 4) / n ≤ (G.card : ℝ) * k / n :=
        div_le_div_of_nonneg_right e1 hnpos.le
    _ ≤ (G.card : ℝ) * k / S.card :=
        div_le_div_of_nonneg_left (by positivity) hSpos hSnR
    _ ≤ _ := hv
    _ ≤ _ := hcardR

end OMAProof88809H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H1 := OMAProof88809H1.main
