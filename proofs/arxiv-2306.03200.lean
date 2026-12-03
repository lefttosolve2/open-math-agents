import OMAStatements.S_arxiv_2306_03200
import Mathlib

namespace A2306
open OMA.S_arxiv_2306_03200

def N (u : Fin 8 → ℤ) : ℤ := ∑ i, u i ^ 2

theorem inE8_add {a b : Fin 8 → ℤ} (ha : InE8 a) (hb : InE8 b) : InE8 (a + b) := by
  obtain ⟨hpa, hsa⟩ := ha
  obtain ⟨hpb, hsb⟩ := hb
  refine ⟨?_, ?_⟩
  · rcases hpa with hpa | hpa <;> rcases hpb with hpb | hpb
    · exact Or.inl fun i => (hpa i).add (hpb i)
    · exact Or.inr fun i => (hpa i).add_odd (hpb i)
    · exact Or.inr fun i => (hpa i).add_even (hpb i)
    · exact Or.inl fun i => (hpa i).add_odd (hpb i)
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hsa hsb

theorem in2E8_add {a b : Fin 8 → ℤ} (ha : In2E8 a) (hb : In2E8 b) : In2E8 (a + b) := by
  obtain ⟨w, hw, hwa⟩ := ha
  obtain ⟨w', hw', hwb⟩ := hb
  exact ⟨w + w', inE8_add hw hw', fun i => by simp [hwa i, hwb i]; ring⟩

theorem inE8_add_two {u w : Fin 8 → ℤ} (hu : InE8 u) (hw : InE8 w) :
    InE8 (fun i => u i + 2 * w i) := by
  obtain ⟨hpu, hsu⟩ := hu
  obtain ⟨_, hsw⟩ := hw
  refine ⟨?_, ?_⟩
  · rcases hpu with hpu | hpu
    · exact Or.inl fun i => (hpu i).add (even_two_mul _)
    · exact Or.inr fun i => (hpu i).add_even (even_two_mul _)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨k, hk⟩ := hsw
    rw [hk]
    exact dvd_add hsu ⟨2 * k, by ring⟩

theorem N_add_two (u w : Fin 8 → ℤ) :
    N (fun i => u i + 2 * w i) = N u + 4 * ((∑ i, u i * w i) + N w) := by
  simp only [N, Fin.sum_univ_eight]; ring

theorem eight_dvd_N {u : Fin 8 → ℤ} (hu : InE8 u) : 8 ∣ N u := by
  obtain ⟨hp, ⟨m, hm⟩⟩ := hu
  rcases hp with hp | hp
  · choose a ha using hp
    have hc : ∀ i, ∃ c, a i ^ 2 = a i + 2 * c := fun i => by
      obtain ⟨c, hc⟩ := Int.even_mul_pred_self (a i)
      exact ⟨c, by linear_combination hc⟩
    choose c hc using hc
    refine ⟨m + ∑ i, c i, ?_⟩
    simp only [N, Fin.sum_univ_eight, ha] at hm ⊢
    linear_combination (2 : ℤ) * hm + 4 * (hc 0 + hc 1 + hc 2 + hc 3 + hc 4 + hc 5 + hc 6 + hc 7)
  · choose a ha using hp
    have hc : ∀ i, ∃ c, a i * (a i + 1) = 2 * c := fun i => by
      obtain ⟨c, hc⟩ := Int.even_mul_succ_self (a i)
      exact ⟨c, by linear_combination hc⟩
    choose c hc using hc
    refine ⟨1 + ∑ i, c i, ?_⟩
    simp only [N, Fin.sum_univ_eight, ha] at hm ⊢
    linear_combination 4 * (hc 0 + hc 1 + hc 2 + hc 3 + hc 4 + hc 5 + hc 6 + hc 7)

theorem inner_dvd {v w : Fin 8 → ℤ} (hv : InE8 v) (hw : InE8 w) :
    4 ∣ (∑ i, v i * w i) + N w := by
  obtain ⟨hpv, ⟨m, hm⟩⟩ := hv
  obtain ⟨hpw, ⟨m', hm'⟩⟩ := hw
  rcases hpv with hpv | hpv <;> rcases hpw with hpw | hpw <;>
    choose a ha using hpv <;> choose b hb using hpw <;>
    simp only [N, Fin.sum_univ_eight, ha, hb] at hm hm' ⊢
  · exact ⟨∑ i, (a i * b i + b i ^ 2), by simp only [Fin.sum_univ_eight]; ring⟩
  · exact ⟨∑ i, (a i * b i + b i ^ 2 + b i) + m + 2, by
      simp only [Fin.sum_univ_eight]; linear_combination hm⟩
  · exact ⟨∑ i, (a i * b i + b i ^ 2) + m', by
      simp only [Fin.sum_univ_eight]; linear_combination hm'⟩
  · exact ⟨∑ i, (a i * b i + b i ^ 2 + b i) + m + m', by
      simp only [Fin.sum_univ_eight]; linear_combination hm + hm'⟩

theorem norm_mod {v u : Fin 8 → ℤ} (hv : InE8 v) (hu : InE8 u) (h : In2E8 (u - v)) :
    e8norm u % 4 = e8norm v % 4 := by
  obtain ⟨w, hw, hwu⟩ := h
  have hu' : u = fun i => v i + 2 * w i := funext fun i => by
    have := hwu i; simp only [Pi.sub_apply] at this; linarith
  obtain ⟨k, hk⟩ := inner_dvd hv hw
  obtain ⟨n, hn⟩ := eight_dvd_N hv
  have h1 : e8norm u = N (fun i => v i + 2 * w i) / 4 := by rw [hu']; rfl
  have h2 : e8norm v = N v / 4 := rfl
  rw [h1, h2, N_add_two, hk, hn]
  have e1 : 8 * n + 4 * (4 * k) = (2 * n + 4 * k) * 4 := by ring
  have e2 : 8 * n = (2 * n) * 4 := by ring
  rw [e1, e2, Int.mul_ediv_cancel _ (by norm_num), Int.mul_ediv_cancel _ (by norm_num)]
  omega

theorem exists_min {v : Fin 8 → ℤ} (hv : InE8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ ∀ w, InE8 w → 0 ≤ (∑ i, u i * w i) + N w := by
  classical
  have hex : ∃ n : ℕ, ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (N u).toNat = n :=
    ⟨_, v, hv, ⟨0, ⟨Or.inl fun _ => ⟨0, by simp⟩, by simp⟩, fun i => by simp⟩, rfl⟩
  obtain ⟨u, hu, huv, hn⟩ := Nat.find_spec hex
  refine ⟨u, hu, huv, fun w hw => ?_⟩
  by_contra hlt
  push Not at hlt
  have hu2 := inE8_add_two hu hw
  have huv2 : In2E8 ((fun i => u i + 2 * w i) - v) := by
    obtain ⟨w0, hw0, h0⟩ := huv
    refine ⟨w0 + w, inE8_add hw0 hw, fun i => ?_⟩
    have := h0 i
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    linarith
  have h1 := Nat.find_min' hex ⟨_, hu2, huv2, rfl⟩
  rw [← hn, N_add_two] at h1
  have h0 : 0 ≤ N (fun i => u i + 2 * w i) := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [N_add_two] at h0
  omega

theorem pair {u : Fin 8 → ℤ} (hm : ∀ w, InE8 w → 0 ≤ (∑ i, u i * w i) + N w)
    (i j : Fin 8) (hij : i ≠ j) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    -4 ≤ s * u i + t * u j := by
  classical
  let w : Fin 8 → ℤ := fun k => 2 * ((if k = i then s else 0) + (if k = j then t else 0))
  have hw : InE8 w := by
    refine ⟨Or.inl fun k => ⟨_, two_mul _⟩, ?_⟩
    simp only [w, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have h1 : ∑ k, u k * w k = u i * w i + u j * w j :=
    Fintype.sum_eq_add i j hij fun k hk => by simp [w, hk.1, hk.2]
  have h2 : N w = w i ^ 2 + w j ^ 2 :=
    Fintype.sum_eq_add i j hij fun k hk => by simp [w, hk.1, hk.2]
  have h3 : w i = 2 * s := by simp [w, hij]
  have h4 : w j = 2 * t := by simp [w, hij.symm]
  have := hm w hw
  rw [h1, h2, h3, h4] at this
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith

theorem sign_ok {u w : Fin 8 → ℤ} (hm : ∀ w, InE8 w → 0 ≤ (∑ i, u i * w i) + N w)
    (hw : ∀ k, w k = 1 ∨ w k = -1) (hs : 4 ∣ ∑ k, w k) : -8 ≤ ∑ i, u i * w i := by
  have hodd : ∀ k, Odd (w k) := fun k => by rcases hw k with h | h <;> rw [h] <;> decide
  have hN : N w = 8 := by
    have : ∀ k, w k ^ 2 = 1 := fun k => by rcases hw k with h | h <;> rw [h] <;> norm_num
    simp [N, this]
  have := hm w ⟨Or.inr hodd, hs⟩
  linarith

theorem odd_bound {u : Fin 8 → ℤ} (ho : ∀ i, Odd (u i))
    (hp : ∀ i j, i ≠ j → u i + u j ≤ 4 ∧ u i - u j ≤ 4 ∧ u j - u i ≤ 4 ∧ -4 ≤ u i + u j) :
    N u ≤ 16 := by
  classical
  have hb : ∀ i, -3 ≤ u i ∧ u i ≤ 3 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨a, ha⟩ := ho i
    obtain ⟨b, hb⟩ := ho j
    have := hp i j hj.symm
    omega
  by_cases h : ∃ i, 1 < u i ∨ u i < -1
  · obtain ⟨i, hi⟩ := h
    have hj : ∀ j ∈ Finset.univ.erase i, u j ^ 2 ≤ 1 := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      obtain ⟨a, ha⟩ := ho i
      obtain ⟨b, hb⟩ := ho j
      have := hp i j hji.symm
      have : -1 ≤ u j ∧ u j ≤ 1 := by omega
      nlinarith
    have hi2 : u i ^ 2 ≤ 9 := by have := hb i; nlinarith
    have hs := Finset.sum_le_sum hj
    have hc : ∑ j ∈ Finset.univ.erase i, (1:ℤ) = 7 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
    have he := Finset.add_sum_erase Finset.univ (fun j => u j ^ 2) (Finset.mem_univ i)
    unfold N
    linarith
  · push Not at h
    have hj : ∀ j ∈ Finset.univ, u j ^ 2 ≤ 1 := fun j _ => by
      have := h j; nlinarith
    have hs := Finset.sum_le_sum hj
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    unfold N
    norm_num at hs
    linarith

theorem even_bound {u : Fin 8 → ℤ} (he : ∀ i, Even (u i))
    (hp : ∀ i j, i ≠ j → u i + u j ≤ 4 ∧ u i - u j ≤ 4 ∧ u j - u i ≤ 4 ∧ -4 ≤ u i + u j)
    (hm : ∀ w, InE8 w → 0 ≤ (∑ i, u i * w i) + N w) : N u ≤ 16 := by
  classical
  by_cases h : ∃ i, 2 < u i ∨ u i < -2
  · obtain ⟨i, hi⟩ := h
    have hj : ∀ j ∈ Finset.univ.erase i, u j ^ 2 ≤ 0 := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      obtain ⟨a, ha⟩ := he i
      obtain ⟨b, hb⟩ := he j
      have := hp i j hji.symm
      have : u j = 0 := by omega
      rw [this]; norm_num
    have hi2 : u i ^ 2 ≤ 16 := by
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨b, hb⟩ := he j
      have := hp i j hj.symm
      have : -4 ≤ u i ∧ u i ≤ 4 := by omega
      nlinarith
    have hs := Finset.sum_le_sum hj
    unfold N
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Finset.sum_const_zero] at hs
    linarith
  · push Not at h
    let σ : Fin 8 → ℤ := fun k => if 0 < u k then -1 else 1
    have hσ : ∀ k, σ k = 1 ∨ σ k = -1 := fun k => by
      simp only [σ]; split_ifs <;> simp
    have hsq : ∀ k, u k ^ 2 ≤ -2 * (u k * σ k) := fun k => by
      have := h k
      simp only [σ]; split_ifs with hk <;> nlinarith
    have hN : N u ≤ -2 * ∑ k, u k * σ k := by
      unfold N; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hsq k
    suffices -8 ≤ ∑ k, u k * σ k by linarith
    by_cases hd : 4 ∣ ∑ k, σ k
    · exact sign_ok hm hσ hd
    have hd2 : ∀ j, 4 ∣ (∑ k, σ k) - 2 * σ j := by
      intro j
      have e : ∀ k, ∃ c, σ k = 2 * c + 1 := fun k => by
        rcases hσ k with h' | h'
        · exact ⟨0, by rw [h']; norm_num⟩
        · exact ⟨-1, by rw [h']; norm_num⟩
      choose c hc using e
      have hj := hσ j
      simp only [Fin.sum_univ_eight, hc] at hd ⊢
      rw [hc j] at hj
      omega
    let fl : Fin 8 → Fin 8 → ℤ := fun j k => σ k - 2 * (if k = j then σ k else 0)
    have hfl : ∀ j k, fl j k = 1 ∨ fl j k = -1 := fun j k => by
      simp only [fl]; split_ifs
      · rcases hσ k with h' | h' <;> rw [h'] <;> norm_num
      · simpa using hσ k
    have hfls : ∀ j, ∑ k, fl j k = (∑ k, σ k) - 2 * σ j := fun j => by
      simp only [fl, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hflu : ∀ j, ∑ k, u k * fl j k = (∑ k, u k * σ k) - 2 * (u j * σ j) := fun j => by
      simp only [fl, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    by_cases hz : ∃ j, u j = 0
    · obtain ⟨j, hj⟩ := hz
      have := sign_ok hm (hfl j) (by rw [hfls]; exact hd2 j)
      rw [hflu, hj] at this
      linarith
    · push Not at hz
      have := sign_ok hm (hfl 0) (by rw [hfls]; exact hd2 0)
      rw [hflu] at this
      have hab : ∀ k, u k * σ k = -2 := fun k => by
        have := h k
        have := hz k
        obtain ⟨b, hb⟩ := he k
        simp only [σ]
        split_ifs with hk
        · have : u k = 2 := by omega
          rw [this]; norm_num
        · have : u k = -2 := by omega
          rw [this]; norm_num
      simp only [hab, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
      norm_num at this

theorem exists_short {v : Fin 8 → ℤ} (hv : InE8 v) (hn : ¬ In2E8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (e8norm u = 2 ∨ e8norm u = 4) := by
  obtain ⟨u, hu, huv, hm⟩ := exists_min hv
  refine ⟨u, hu, huv, ?_⟩
  have hp : ∀ i j, i ≠ j → u i + u j ≤ 4 ∧ u i - u j ≤ 4 ∧ u j - u i ≤ 4 ∧ -4 ≤ u i + u j :=
    fun i j hij => by
      have h1 := pair hm i j hij (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      have h2 := pair hm i j hij (-1) 1 (Or.inr rfl) (Or.inl rfl)
      have h3 := pair hm i j hij 1 (-1) (Or.inl rfl) (Or.inr rfl)
      have h4 := pair hm i j hij 1 1 (Or.inl rfl) (Or.inl rfl)
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hb : N u ≤ 16 := by
    rcases hu.1 with he | ho
    · exact even_bound he hp hm
    · exact odd_bound ho hp
  have h8 := eight_dvd_N hu
  have hpos : N u ≠ 0 := by
    intro h0
    have hz : ∀ i, u i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 h0
      exact fun i => pow_eq_zero_iff (two_ne_zero) |>.1 (this i (Finset.mem_univ i))
    apply hn
    obtain ⟨w, hw, hwu⟩ := huv
    refine ⟨-w, ⟨?_, ?_⟩, fun i => ?_⟩
    · rcases hw.1 with h | h
      · exact Or.inl fun i => (h i).neg
      · exact Or.inr fun i => (h i).neg
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      exact (dvd_neg).2 hw.2
    · have := hwu i
      simp only [Pi.sub_apply, hz] at this
      simp only [Pi.neg_apply]
      linarith
  have hN0 : 0 ≤ N u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : e8norm u = N u / 4 := rfl
  omega

end A2306

open A2306 OMA.S_arxiv_2306_03200 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hn
  obtain ⟨u, hu, huv, h24⟩ := exists_short hv hn
  have key : ∀ u', InE8 u' → In2E8 (u' - v) → e8norm u' % 4 = e8norm u % 4 :=
    fun u' hu' h' => (norm_mod hv hu' h').trans (norm_mod hv hu huv).symm
  rcases h24 with h | h
  · left
    exact ⟨⟨u, hu, huv, h⟩, fun u' hu' h' => by rw [key u' hu' h', h]; norm_num⟩
  · right
    exact ⟨⟨u, hu, huv, h⟩, fun u' hu' h' => by rw [key u' hu' h', h]; norm_num⟩
