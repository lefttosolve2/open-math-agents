import FormalConjectures.ErdosProblems.«337»

open Filter Set Asymptotics
open scoped Pointwise

namespace E337

private def E (g r : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ (g * i + r)
private def B (g : ℕ) : Set ℕ := {x | ∃ r < g, ∃ S : Finset ℕ, x = E g r S}
private noncomputable def Bfin (g t : ℕ) : Finset ℕ := (Finset.range g).biUnion fun r => (Finset.range t).powerset.image (E g r)

private def gg (h : ℕ) : ℕ := h + 1
private def CC (h : ℕ) : ℕ := 4 * (h + 1) * h
private def tt (h k : ℕ) : ℕ := CC h ^ (k + 1)
private def NN (h k : ℕ) : ℕ := 2 ^ (gg h * tt h k)
private def LL (h k : ℕ) : ℕ := 2 ^ (gg h * tt h k - k)
private def II (h k : ℕ) : Finset ℕ := Finset.Ioc (NN h k - LL h k) (NN h k)
private def AA (h : ℕ) : Set ℕ := B (gg h) ∪ {x | ∃ k, x ∈ II h k}
private noncomputable def DD (h j : ℕ) : Finset ℕ := Bfin (gg h) (tt h (j + 1)) ∪ Finset.range (NN h j + 1)

private lemma Bfin_card (g t : ℕ) : (Bfin g t).card ≤ g * 2 ^ t :=
  Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 2 ^ t) fun _ _ => Finset.card_image_le.trans (by simp)).trans_eq (by simp)

private lemma B_sub (g t x : ℕ) (hx : x ∈ B g) (hlt : x < 2 ^ (g * t)) : x ∈ Bfin g t := by
  obtain ⟨r, hr, S, rfl⟩ := hx
  simp only [Bfin, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_powerset]
  refine ⟨r, hr, S, fun i hi => Finset.mem_range.mpr ?_, rfl⟩
  have h1 : 2 ^ (g * i + r) ≤ E g r S := Finset.single_le_sum (f := fun i => 2 ^ (g * i + r)) (fun _ _ => Nat.zero_le _) hi
  have h2 : g * i + r < g * t := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt hlt)
  by_contra! hc; have := Nat.mul_le_mul_left g hc; omega

private lemma decomp (g : ℕ) (hg : 0 < g) (n : ℕ) : ∃ f : Fin g → ℕ, (∀ r, f r ∈ B g) ∧ ∑ r, f r = n := by
  classical
  set T := n.bitIndices.toFinset
  refine ⟨fun r => E g r ((T.filter (· % g = (r : ℕ))).image (· / g)), fun r => ⟨r, r.2, _, rfl⟩, ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun r => E g r ((T.filter (· % g = r)).image (· / g))]
  have hpart (r : ℕ) : E g r ((T.filter (· % g = r)).image (· / g)) = ∑ i ∈ T.filter (· % g = r), 2 ^ i := by
    unfold E; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun i hi => by congr 1; have := (Finset.mem_filter.mp hi).2; have := Nat.div_add_mod i g; omega
    · intro i hi j hj hij
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2; have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      dsimp only at hij; rw [← Nat.div_add_mod i g, ← Nat.div_add_mod j g, hij, h1, h2]
  rw [Finset.sum_congr rfl fun r _ => hpart r,
    Finset.sum_fiberwise_of_maps_to (g := (· % g)) fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hg)]
  exact Finset.sum_toFinset_bitIndices_two_pow n

private lemma arith {h : ℕ} (hh : 2 ≤ h) :
    (∀ k, 1 ≤ tt h k) ∧ (∀ k, gg h * tt h k + 1 ≤ tt h (k + 1)) ∧ (∀ k, 2 * gg h * h + k ≤ tt h k) ∧
    (∀ k j, k ≤ j → tt h k ≤ tt h j) ∧ (∀ k, k + 1 ≤ gg h * tt h k) ∧ (∀ k, LL h k * 2 ^ k = NN h k) ∧
    (∀ k, 1 ≤ k → 2 * LL h k ≤ NN h k) ∧ (∀ k j, k ≤ j → NN h k ≤ NN h j) ∧
    (∀ k j x, k < j → x ∈ II h j → NN h k < x) := by
  have hC : 2 * gg h * h + 1 ≤ CC h ∧ gg h + 1 ≤ CC h ∧ 2 ≤ CC h := by unfold CC gg; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hg3 : 3 ≤ gg h := by unfold gg; omega
  have htp (k : ℕ) : 1 ≤ tt h k := Nat.one_le_pow _ _ (by omega)
  have htr (k : ℕ) : gg h * tt h k + 1 ≤ tt h (k + 1) := by have := htp k; rw [show tt h (k + 1) = CC h * tt h k by unfold tt; ring]; nlinarith
  have htb (k : ℕ) : 2 * gg h * h + k ≤ tt h k := by
    have : k + 1 ≤ CC h ^ k := by have := Nat.lt_pow_self (n := k) (show 1 < CC h by omega); omega
    rw [show tt h k = CC h * CC h ^ k by unfold tt; ring]; nlinarith
  have htm (k j : ℕ) (hkj : k ≤ j) : tt h k ≤ tt h j := Nat.pow_le_pow_right (by omega) (by omega)
  have hkl (k : ℕ) : k + 1 ≤ gg h * tt h k := by have := htb k; nlinarith
  have hLm (k : ℕ) : LL h k * 2 ^ k = NN h k := by unfold LL NN; rw [← pow_add]; congr 1; have := hkl k; omega
  have hLh (k : ℕ) (hk : 1 ≤ k) : 2 * LL h k ≤ NN h k := by
    rw [← hLm k]; have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    nlinarith [Nat.one_le_two_pow (n := gg h * tt h k - k)]
  have hNm (k j : ℕ) (hkj : k ≤ j) : NN h k ≤ NN h j := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (htm k j hkj))
  refine ⟨htp, htr, htb, htm, hkl, hLm, hLh, hNm, fun k j x hkj hx => ?_⟩
  rw [II, Finset.mem_Ioc] at hx; have := hLh j (by omega); have := htr k; have := htm (k + 1) j (by omega); have := htp k
  have h2 : 2 * NN h k + 1 ≤ NN h j := by
    unfold NN; have := Nat.one_le_two_pow (n := gg h * tt h k)
    calc 2 * 2 ^ (gg h * tt h k) + 1 ≤ 2 ^ (gg h * tt h k + 2) := by rw [pow_add]; omega
      _ ≤ 2 ^ (gg h * tt h j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  omega

private lemma upper {h : ℕ} (hh : 2 ≤ h) (j : ℕ) : ((h • AA h) ∩ Icc 1 (NN h (j + 1))).ncard ≤ 2 * LL h (j + 1) := by
  classical
  obtain ⟨_, htr, htb, _, _, _, _, hNm, hlat⟩ := arith hh
  have hg3 : 3 ≤ gg h := by unfold gg; omega
  have hDD : (DD h j).card ^ h ≤ LL h (j + 1) := by
    have c1 : (DD h j).card ≤ gg h * 2 ^ tt h (j + 1) + (NN h j + 1) :=
      (Finset.card_union_le _ _).trans (by have := Bfin_card (gg h) (tt h (j + 1)); simp only [Finset.card_range]; omega)
    have c2 : NN h j + 1 ≤ 2 ^ tt h (j + 1) := by
      unfold NN; have := Nat.one_le_two_pow (n := gg h * tt h j)
      exact (show 2 ^ (gg h * tt h j) + 1 ≤ 2 ^ (gg h * tt h j + 1) by rw [pow_succ]; omega).trans
        (Nat.pow_le_pow_right (by norm_num) (htr j))
    have c3 : (DD h j).card ≤ 2 * gg h * 2 ^ tt h (j + 1) := by nlinarith
    set t := tt h (j + 1); have c5 : 2 * gg h * h + (j + 1) ≤ t := htb (j + 1)
    calc (DD h j).card ^ h ≤ (2 * gg h * 2 ^ t) ^ h := Nat.pow_le_pow_left c3 h
      _ = (2 * gg h) ^ h * 2 ^ (t * h) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ (2 * gg h)) ^ h * 2 ^ (t * h) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le h)
      _ = 2 ^ (2 * gg h * h + t * h) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (gg h * t - (j + 1)) := Nat.pow_le_pow_right (by norm_num) (by have : gg h * t = t * h + t := (by unfold gg; ring); omega)
  set k := j + 1 with hk_def
  have hLN : LL h k ≤ NN h k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hsub : (h • AA h) ∩ Icc 1 (NN h k) ⊆ ↑(II h k ∪ h • DD h j) := by
    rintro x ⟨hx, hx1⟩; obtain ⟨f, rfl⟩ := Set.mem_nsmul.mp hx
    have hle (i) : (f i : ℕ) ≤ (List.ofFn fun i => (f i : ℕ)).sum := List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simp only [Finset.coe_union, mem_union, Finset.mem_coe]
    by_cases hbig : ∃ i, NN h k - LL h k < (f i : ℕ)
    · obtain ⟨i, hi⟩ := hbig; exact Or.inl (Finset.mem_Ioc.mpr ⟨hi.trans_le (hle i), hx1.2⟩)
    · push Not at hbig; right; rw [Finset.mem_nsmul]
      refine ⟨fun i => ⟨f i, ?_⟩, rfl⟩
      have hi := hbig i; have hLp : 1 ≤ LL h k := Nat.one_le_two_pow
      rcases (f i).2 with hB | ⟨m, hm⟩
      · exact Finset.mem_union_left _ (B_sub _ _ _ hB (show (f i : ℕ) < 2 ^ (gg h * tt h (j + 1)) by change (f i : ℕ) < NN h (j + 1); rw [← hk_def]; omega))
      · refine Finset.mem_union_right _ (Finset.mem_range.mpr ?_)
        rcases lt_trichotomy m k with hmk | rfl | hmk
        · have := (Finset.mem_Ioc.mp hm).2; have := hNm m j (by omega); omega
        · have := Finset.mem_Ioc.mp hm; omega
        · have := hlat k m _ hmk hm; omega
  calc ((h • AA h) ∩ Icc 1 (NN h k)).ncard ≤ (II h k ∪ h • DD h j).card := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ (II h k).card + (h • DD h j).card := Finset.card_union_le _ _
    _ ≤ LL h k + (DD h j).card ^ h := add_le_add (by unfold II; rw [Nat.card_Ioc]; omega) Finset.card_nsmul_le
    _ ≤ 2 * LL h k := by omega

private lemma littleO {h : ℕ} (hh : 2 ≤ h) : (fun N : ℕ => ((AA h ∩ Icc 1 N).ncard : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  classical
  obtain ⟨_, _, _, _, hkl, hLm, hLh, hNm, _⟩ := arith hh
  have hg3 : 3 ≤ gg h := by unfold gg; omega
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 12 by positivity) (show (1 : ℝ) / 2 < 1 by norm_num)
  set K := n0 + 1
  have hK : ((1 : ℝ) / 2) ^ K ≤ ε / 12 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hn0.le
  set M := ⌈6 * (gg h : ℝ) / ε⌉₊
  filter_upwards [eventually_ge_atTop (2 ^ (gg h * M)), eventually_ge_atTop ⌈3 * ((NN h K : ℝ) + 1) / ε⌉₊, eventually_ge_atTop 1] with N hN1 hN2 hN3
  set a := Nat.log 2 N / gg h; set s := a + 1
  let F : Finset ℕ := Bfin (gg h) s ∪ Finset.range (NN h K + 1) ∪ (Finset.Ico K (2 * N + 1)).biUnion fun k => (II h k).filter (· ≤ N)
  have hsub : AA h ∩ Icc 1 N ⊆ ↑F := fun x ⟨hA, hx⟩ => by
    simp only [F, Finset.coe_union, Finset.coe_biUnion, mem_union, Finset.mem_coe, mem_iUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    rcases hA with hB | ⟨k, hk⟩
    · refine Or.inl (Or.inl (B_sub _ _ _ hB <| hx.2.trans_lt <| (Nat.lt_pow_succ_log_self (by norm_num) N).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)))
      have := Nat.div_add_mod (Nat.log 2 N) (gg h); have := Nat.mod_lt (Nat.log 2 N) (show 0 < gg h by omega)
      simp only [s, a]; rw [mul_add]; omega
    · by_cases hkK : k < K
      · exact Or.inl (Or.inr (by have := (Finset.mem_Ioc.mp hk).2; have := hNm k K hkK.le; omega))
      · refine Or.inr ⟨k, ⟨by omega, ?_⟩, hk, hx.2⟩
        have := hLh k (by omega); have := (Finset.mem_Ioc.mp hk).1; have : x ≤ N := hx.2
        have : k < NN h k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := hkl k; omega))
        omega
  have hF : ((AA h ∩ Icc 1 N).ncard : ℝ) ≤ (Bfin (gg h) s).card + (NN h K + 1) + ∑ k ∈ Finset.Ico K (2 * N + 1), (((II h k).filter (· ≤ N)).card : ℝ) := by
    have h1 : (AA h ∩ Icc 1 N).ncard ≤ F.card := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have a1 := Finset.card_union_le (Bfin (gg h) s ∪ Finset.range (NN h K + 1)) ((Finset.Ico K (2 * N + 1)).biUnion fun k => (II h k).filter (· ≤ N))
    have a2 := Finset.card_union_le (Bfin (gg h) s) (Finset.range (NN h K + 1)); rw [Finset.card_range] at a2
    have a3 := Finset.card_biUnion_le (s := Finset.Ico K (2 * N + 1)) (t := fun k => (II h k).filter (· ≤ N))
    exact_mod_cast (by dsimp only [F] at h1; omega : (AA h ∩ Icc 1 N).ncard ≤ (Bfin (gg h) s).card + (NN h K + 1) + ∑ k ∈ Finset.Ico K (2 * N + 1), ((II h k).filter (· ≤ N)).card)
  have c2 : ((Bfin (gg h) s).card : ℝ) ≤ gg h * 2 ^ s := by exact_mod_cast Bfin_card _ _
  have c3 : ∑ k ∈ Finset.Ico K (2 * N + 1), (((II h k).filter (· ≤ N)).card : ℝ) ≤ 4 * N * (1 / 2) ^ K := by
    have hcc (k : ℕ) (hk : 1 ≤ k) : (((II h k).filter (· ≤ N)).card : ℝ) ≤ 2 * N * (1 / 2) ^ k := by
      by_cases hne : ((II h k).filter (· ≤ N)).Nonempty
      · obtain ⟨x, hx⟩ := hne; simp only [II, Finset.mem_filter, Finset.mem_Ioc] at hx
        have h1 := hLh k hk; have h2 := hLm k
        have hc : ((II h k).filter (· ≤ N)).card ≤ LL h k := (Finset.card_filter_le _ _).trans (by unfold II; rw [Nat.card_Ioc]; omega)
        have h3' : (LL h k : ℝ) * 2 ^ k ≤ 2 * N := by exact_mod_cast (by omega : LL h k * 2 ^ k ≤ 2 * N)
        calc (((II h k).filter (· ≤ N)).card : ℝ) ≤ LL h k := by exact_mod_cast hc
          _ ≤ 2 * N / 2 ^ k := (le_div_iff₀ (by positivity)).mpr h3'
          _ = 2 * N * (1 / 2) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hgt : ∑ k ∈ Finset.Ico K (2 * N + 1), ((1 : ℝ) / 2) ^ k ≤ 2 * (1 / 2) ^ K := by
      rcases le_or_gt K (2 * N + 1) with hKM | hKM
      · rw [Finset.sum_Ico_eq_sum_range]; simp_rw [pow_add]; rw [← Finset.mul_sum]
        nlinarith [sum_geometric_two_le (2 * N + 1 - K), show (0 : ℝ) ≤ (1 / 2) ^ K by positivity]
      · rw [Finset.Ico_eq_empty (by omega)]; simp
    calc _ ≤ ∑ k ∈ Finset.Ico K (2 * N + 1), 2 * (N : ℝ) * (1 / 2) ^ k := Finset.sum_le_sum fun k hk => hcc k (by rw [Finset.mem_Ico] at hk; omega)
      _ = 2 * N * ∑ k ∈ Finset.Ico K (2 * N + 1), ((1 : ℝ) / 2) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * N * (2 * (1 / 2) ^ K) := mul_le_mul_of_nonneg_left hgt (by positivity)
      _ = 4 * N * (1 / 2) ^ K := by ring
  have haM : M ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact Nat.le_log_of_pow_le (by norm_num) hN1)
  have hmM : 6 * (gg h : ℝ) / ε ≤ 2 ^ a := (Nat.le_ceil _).trans (show (M : ℝ) ≤ 2 ^ a by exact_mod_cast (by have := Nat.lt_two_pow_self (n := a); omega : M ≤ 2 ^ a))
  have hm2 : ((2 : ℝ) ^ a) ^ 2 ≤ N := by
    exact_mod_cast (calc (2 ^ a) ^ 2 = 2 ^ (a * 2) := by rw [pow_mul]
      _ ≤ 2 ^ (a * gg h) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega))
  have hB : (gg h : ℝ) * 2 ^ s ≤ ε * N / 3 := by
    have : 6 * (gg h : ℝ) ≤ ε * 2 ^ a := by rw [div_le_iff₀ hε] at hmM; linarith
    dsimp [s]; rw [pow_succ]; nlinarith [show (0 : ℝ) < 2 ^ a by positivity]
  have hC : (NN h K : ℝ) + 1 ≤ ε * N / 3 := by
    have : 3 * ((NN h K : ℝ) + 1) / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
    rw [div_le_iff₀ hε] at this; linarith
  have hD : 4 * (N : ℝ) * (1 / 2) ^ K ≤ ε * N / 3 := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; linarith

end E337

open E337 in
theorem OMA.solution : type_of% @Erdos337.erdos_337.variants.h_fold := fun h hh => by
  refine ⟨AA h, ⟨gg h, Eventually.of_forall fun n => ?_⟩, littleO hh, fun ht => ?_⟩
  · obtain ⟨f, hf, hs⟩ := decomp (gg h) (by unfold gg; omega) n
    exact Set.mem_nsmul.mpr ⟨fun r => ⟨f r, Or.inl (hf r)⟩, by simpa only [List.sum_ofFn] using hs⟩
  · obtain ⟨N0, hN0⟩ := (ht.eventually_gt_atTop 2).exists_forall_of_atTop
    have hkl := (arith hh).2.2.2.2.1 (N0 + 1)
    have hge : N0 ≤ NN h (N0 + 1) := by
      have : N0 + 1 < NN h (N0 + 1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have h1 := hN0 _ hge
    have up : ((h • AA h ∩ Icc 1 (NN h (N0 + 1))).ncard : ℝ) ≤ 2 * LL h (N0 + 1) := by exact_mod_cast upper hh N0
    have lo : (LL h (N0 + 1) : ℝ) ≤ (AA h ∩ Icc 1 (NN h (N0 + 1))).ncard := by
      have hLN : LL h (N0 + 1) ≤ NN h (N0 + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have hc : (II h (N0 + 1)).card = LL h (N0 + 1) := by unfold II; rw [Nat.card_Ioc]; omega
      have hsub : (II h (N0 + 1) : Set ℕ) ⊆ AA h ∩ Icc 1 (NN h (N0 + 1)) := fun x hx =>
        ⟨Or.inr ⟨N0 + 1, hx⟩, by have := Finset.mem_Ioc.mp (Finset.mem_coe.mp hx); exact ⟨by omega, this.2⟩⟩
      exact_mod_cast (hc ▸ Set.ncard_coe_finset (II h (N0 + 1)) ▸ Set.ncard_le_ncard hsub
        ((Set.finite_Icc _ _).subset Set.inter_subset_right))
    have hL : (1 : ℝ) ≤ LL h (N0 + 1) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ LL h (N0 + 1))
    rw [lt_div_iff₀ (by linarith)] at h1; linarith
