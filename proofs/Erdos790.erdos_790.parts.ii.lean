import FormalConjectures.ErdosProblems.«790»
import Mathlib

namespace OMA.E790
open Finset Filter Real Erdos790

noncomputable def elem (A : Finset ℤ) (s : ℕ) : ℤ :=
  if h : s < A.card then A.orderEmbOfFin rfl ⟨s, h⟩ else 0
def rank (A : Finset ℤ) (a : ℤ) : ℕ := (A.filter (· < a)).card
def splitPt (h i : ℕ) : ℕ := i / 2 ^ (h + 1) * 2 ^ (h + 1) + 2 ^ h
noncomputable def Dset (A : Finset ℤ) (a : ℤ) : Finset ℤ :=
  ((range (Nat.clog 2 A.card)).filter (splitPt · (rank A a) < A.card)).image fun h => |elem A (splitPt h (rank A a)) - a|
def dyIdx (a : ℤ) : ℕ := Nat.log 2 a.toNat
def window (N : ℕ) (δ : ℤ) (M : ℕ) : Finset ℕ :=
  (range (M + 1)).filter fun j => δ ≤ 2 * (N : ℤ) * 2 ^ (j + 1) ∧ (2 : ℤ) ^ j ≤ 2 * δ
noncomputable def Fset (A : Finset ℤ) (a : ℤ) : Finset ℕ :=
  ((insert a (Dset A a)).biUnion fun δ => window A.card δ (A.sup dyIdx)).erase (dyIdx a)
def K (N : ℕ) : ℕ := (Nat.clog 2 N + 1) * (Nat.clog 2 N + 5)
def idx (A : Finset ℤ) (j : ℕ) : Fin (A.sup dyIdx + 1) := Fin.ofNat (A.sup dyIdx + 1) j

lemma bit_split (L i k : ℕ) (hik : i < k) (hk : k < 2 ^ L) :
    ∃ h < L, splitPt h i = splitPt h k ∧ i < splitPt h i ∧ splitPt h k ≤ k := by
  classical
  have hL : i / 2 ^ L = k / 2 ^ L := by rw [Nat.div_eq_of_lt hk, Nat.div_eq_of_lt (hik.trans hk)]
  have hex : ∃ m, i / 2 ^ m = k / 2 ^ m := ⟨L, hL⟩
  set m := Nat.find hex
  have hm : i / 2 ^ m = k / 2 ^ m := Nat.find_spec hex
  have hmL : m ≤ L := Nat.find_min' hex hL
  have hm0 : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
  obtain ⟨h, hh⟩ : ∃ h, m = h + 1 := ⟨m - 1, by omega⟩
  have hne : i / 2 ^ h ≠ k / 2 ^ h := Nat.find_min hex (by omega)
  rw [hh] at hm hmL
  have hpos : 0 < 2 ^ h := by positivity
  set q := i / 2 ^ (h + 1) with hq
  have hi2 : i / 2 ^ h / 2 = q := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hk2 : k / 2 ^ h / 2 = q := by rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hm]
  have hle : i / 2 ^ h ≤ k / 2 ^ h := Nat.div_le_div_right hik.le
  have hsp : splitPt h i = (2 * q + 1) * 2 ^ h := by unfold splitPt; rw [← hq, pow_succ]; ring
  have hspk : splitPt h k = splitPt h i := by unfold splitPt; rw [← hm]
  refine ⟨h, by omega, hspk.symm, ?_, ?_⟩
  · rw [hsp]; exact (Nat.div_lt_iff_lt_mul hpos).1 (by omega)
  · rw [hspk, hsp]; exact (Nat.le_div_iff_mul_le hpos).1 (by omega)

lemma rank_orderEmb (A : Finset ℤ) (i : Fin A.card) : rank A (A.orderEmbOfFin rfl i) = i := by
  have h : A.filter (· < A.orderEmbOfFin rfl i) = (Iio i).map (A.orderEmbOfFin rfl).toEmbedding := by
    ext x; simp only [mem_filter, Finset.mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hx, hlt⟩ => ?_, fun ⟨j, hj, hjeq⟩ => hjeq ▸ ⟨orderEmbOfFin_mem A rfl j, (A.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    exact ⟨j, (A.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
  unfold rank; rw [h, card_map, Fin.card_Iio]

lemma distance_lists (A : Finset ℤ) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) :
    ∃ δ, (δ ∈ Dset A a ∨ δ ∈ Dset A b) ∧ b - a ≤ 2 * δ ∧ δ ≤ b - a := by
  have emb : ∀ {x}, x ∈ A → ∃ i : Fin A.card, A.orderEmbOfFin rfl i = x := fun {x} hx => by
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    exact this
  obtain ⟨ia, rfl⟩ := emb ha; obtain ⟨ib, rfl⟩ := emb hb
  have hra : rank A (A.orderEmbOfFin rfl ia) = ia := rank_orderEmb A ia
  have hrb : rank A (A.orderEmbOfFin rfl ib) = ib := rank_orderEmb A ib
  have hik : (ia : ℕ) < ib := (A.orderEmbOfFin rfl).lt_iff_lt.mp hab
  obtain ⟨h, hL, heq, his, hsk⟩ := bit_split (Nat.clog 2 A.card) ia ib hik (ib.2.trans_le (Nat.le_pow_clog (by norm_num) _))
  have hsn : splitPt h ib < A.card := hsk.trans_lt ib.2
  have hsn' : splitPt h ia < A.card := heq ▸ hsn
  set e := elem A (splitPt h ib)
  have el : ∀ {s t : ℕ} (hs : s < A.card) (ht : t < A.card), s < t → elem A s < elem A t := fun hs ht hst => by
    simp only [elem, hs, ht, dite_true]; exact (A.orderEmbOfFin rfl).lt_iff_lt.mpr hst
  have ela : elem A ia = A.orderEmbOfFin rfl ia := by simp [elem, ia.2]
  have elb : elem A ib = A.orderEmbOfFin rfl ib := by simp [elem, ib.2]
  have hae : A.orderEmbOfFin rfl ia < e := by rw [← ela]; exact el ia.2 hsn (heq ▸ his)
  have heb : e ≤ A.orderEmbOfFin rfl ib := by
    rcases lt_or_eq_of_le hsk with hlt | hq
    · rw [← elb]; exact (el hsn ib.2 hlt).le
    · dsimp [e]; rw [hq, elb]
  have memD : ∀ {c : ℤ}, splitPt h (rank A c) < A.card → |elem A (splitPt h (rank A c)) - c| ∈ Dset A c := fun hs =>
    mem_image.2 ⟨h, mem_filter.2 ⟨mem_range.2 hL, hs⟩, rfl⟩
  have hDa : |e - A.orderEmbOfFin rfl ia| ∈ Dset A (A.orderEmbOfFin rfl ia) := by
    have := memD (c := A.orderEmbOfFin rfl ia) (by rwa [hra]); rwa [hra, heq] at this
  have hDb : |e - A.orderEmbOfFin rfl ib| ∈ Dset A (A.orderEmbOfFin rfl ib) := by
    have := memD (c := A.orderEmbOfFin rfl ib) (by rwa [hrb]); rwa [hrb] at this
  rw [abs_of_pos (by linarith)] at hDa; rw [abs_of_nonpos (by linarith)] at hDb
  by_cases hc : A.orderEmbOfFin rfl ib - A.orderEmbOfFin rfl ia ≤ 2 * (e - A.orderEmbOfFin rfl ia)
  · exact ⟨_, Or.inl hDa, hc, by linarith⟩
  · exact ⟨_, Or.inr hDb, by linarith, by linarith⟩

lemma two_pow_dyIdx_le {z : ℤ} (hz : 0 < z) : (2 : ℤ) ^ dyIdx z ≤ z := by
  have : ((2 ^ dyIdx z : ℕ) : ℤ) ≤ ((z.toNat : ℕ) : ℤ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  rwa [Int.toNat_of_nonneg hz.le, Nat.cast_pow, Nat.cast_ofNat] at this

lemma lt_two_pow_dyIdx_succ {z : ℤ} (hz : 0 < z) : z < (2 : ℤ) ^ (dyIdx z + 1) := by
  have : ((z.toNat : ℕ) : ℤ) < ((2 ^ (dyIdx z + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) z.toNat
  rwa [Int.toNat_of_nonneg hz.le, Nat.cast_pow, Nat.cast_ofNat] at this

lemma card_Fset_le (A : Finset ℤ) (a : ℤ) : (Fset A a).card ≤ K A.card := by
  have hw : ∀ δ, (window A.card δ (A.sup dyIdx)).card ≤ Nat.clog 2 A.card + 5 := fun δ => by
    rcases (window A.card δ (A.sup dyIdx)).eq_empty_or_nonempty with h | hne
    · simp [h]
    set j0 := (window A.card δ (A.sup dyIdx)).min' hne
    have hj0 : j0 ∈ window A.card δ (A.sup dyIdx) := min'_mem _ hne
    have hsub : window A.card δ (A.sup dyIdx) ⊆ Ico j0 (j0 + (Nat.clog 2 A.card + 4)) := fun j hj => by
      have hle := min'_le _ _ hj; simp only [window, mem_filter] at hj hj0; rw [mem_Ico]
      refine ⟨hle, ?_⟩
      have hN : (A.card : ℤ) ≤ 2 ^ Nat.clog 2 A.card := by exact_mod_cast Nat.le_pow_clog (by norm_num) A.card
      have h1 : (2 : ℤ) ^ j ≤ 2 ^ (j0 + Nat.clog 2 A.card + 3) := by
        calc (2 : ℤ) ^ j ≤ 2 * δ := hj.2.2
          _ ≤ 2 * (2 * A.card * 2 ^ (j0 + 1)) := by linarith [hj0.2.1]
          _ = 8 * A.card * 2 ^ j0 := by ring
          _ ≤ 8 * 2 ^ Nat.clog 2 A.card * 2 ^ j0 := by gcongr
          _ = 2 ^ (j0 + Nat.clog 2 A.card + 3) := by ring
      have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h1; omega
    calc _ ≤ (Ico j0 (j0 + (Nat.clog 2 A.card + 4))).card := card_le_card hsub
      _ = Nat.clog 2 A.card + 4 := by simp
      _ ≤ _ := by omega
  have hDp : (insert a (Dset A a)).card ≤ Nat.clog 2 A.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ((card_filter_le _ _).trans (by simp))) 1)
  unfold Fset K
  calc _ ≤ ((insert a (Dset A a)).biUnion fun δ => window A.card δ (A.sup dyIdx)).card := card_erase_le
    _ ≤ ∑ δ ∈ insert a (Dset A a), (window A.card δ (A.sup dyIdx)).card := card_biUnion_le
    _ ≤ ∑ _δ ∈ insert a (Dset A a), (Nat.clog 2 A.card + 5) := sum_le_sum fun δ _ => hw δ
    _ = (insert a (Dset A a)).card * (Nat.clog 2 A.card + 5) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hDp

lemma obstruction (A : Finset ℤ) (hpos : ∀ a ∈ A, 0 < a) {x : ℤ} (hx : x ∈ A)
    {S : Finset ℤ} (hS : S ⊆ A) (h2 : 2 ≤ S.card) (hsum : ∑ s ∈ S, s = x) :
    ∃ z ∈ S, ∃ a, (a = x ∨ a ∈ S) ∧ dyIdx z ∈ Fset A a := by
  have hSne : S.Nonempty := card_pos.mp (by omega)
  set b₁ := S.max' hSne; have hb₁ := S.max'_mem hSne
  set T := S.erase b₁; have hTcard : T.card = S.card - 1 := card_erase_of_mem hb₁
  have hTne : T.Nonempty := card_pos.mp (by omega)
  set z := T.max' hTne; have hzT := T.max'_mem hTne
  have hzS := mem_of_mem_erase hzT; have hz := hpos z (hS hzS)
  have hzb : z < b₁ := lt_of_le_of_ne (S.le_max' z hzS) (ne_of_mem_erase hzT)
  have hsplit : b₁ + ∑ s ∈ T, s = x := by rw [add_sum_erase S (fun s => s) hb₁]; exact hsum
  have hTle : ∑ s ∈ T, s ≤ (T.card : ℤ) * z := by simpa [nsmul_eq_mul] using sum_le_card_nsmul T id z fun s hs => T.le_max' s hs
  have hTge : z ≤ ∑ s ∈ T, s := single_le_sum (f := id) (fun s hs => (hpos s (hS (mem_of_mem_erase hs))).le) hzT
  have hSle : ∑ s ∈ S, s ≤ (S.card : ℤ) * b₁ := by simpa [nsmul_eq_mul] using sum_le_card_nsmul S id b₁ fun s hs => S.le_max' s hs
  have hcard : (S.card : ℤ) ≤ A.card := by exact_mod_cast card_le_card hS
  have hcardT : (T.card : ℤ) ≤ S.card := by exact_mod_cast (by omega : T.card ≤ S.card)
  have hdz : x - b₁ ≤ (S.card : ℤ) * z := by nlinarith [mul_le_mul_of_nonneg_right hcardT hz.le]
  have hzx : 2 * z < x := by linarith
  have hdx : dyIdx z ≠ dyIdx x := by
    have h1 := two_pow_dyIdx_le hz
    have h2 : (2 : ℤ) ^ (dyIdx z + 1) ≤ x := by rw [pow_succ]; linarith
    have h3 : 2 ^ (dyIdx z + 1) ≤ x.toNat := by
      have : ((2 ^ (dyIdx z + 1) : ℕ) : ℤ) ≤ ((x.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (by linarith)]; push_cast; exact h2
      exact_mod_cast this
    have := Nat.le_log_of_pow_le (by norm_num) h3; unfold dyIdx at *; omega
  have memF : ∀ {a δ : ℤ}, δ ∈ insert a (Dset A a) → δ ≤ 2 * (A.card : ℤ) * z → z ≤ 2 * δ → dyIdx z ≠ dyIdx a → dyIdx z ∈ Fset A a :=
    fun {a δ} hδ h1 h2 hne => mem_erase.2 ⟨hne, mem_biUnion.2 ⟨δ, hδ, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_sup (f := dyIdx) (hS hzS))),
      (by have := lt_two_pow_dyIdx_succ hz; nlinarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℤ) ≤ 2 * A.card)]),
      by linarith [two_pow_dyIdx_le hz]⟩⟩⟩
  refine ⟨z, hzS, ?_⟩
  by_cases hcase : dyIdx b₁ = dyIdx z
  · have hb2 : b₁ < 2 * z := by have := lt_two_pow_dyIdx_succ (lt_trans hz hzb); rw [hcase, pow_succ] at this; linarith [two_pow_dyIdx_le hz]
    refine ⟨x, Or.inl rfl, memF (mem_insert_self _ _) ?_ (by linarith) hdx⟩
    nlinarith [mul_le_mul hcard hb2.le (lt_trans hz hzb).le (by positivity)]
  · obtain ⟨δ, hδ, hd1, hd2⟩ := distance_lists A (hS hb₁) hx (by linarith)
    have hNz : (S.card : ℤ) * z ≤ (A.card : ℤ) * z := mul_le_mul_of_nonneg_right hcard hz.le
    rcases hδ with hδ | hδ
    · exact ⟨b₁, Or.inr hb₁, memF (mem_insert_of_mem hδ) (by nlinarith) (by linarith) (Ne.symm hcase)⟩
    · exact ⟨x, Or.inl rfl, memF (mem_insert_of_mem hδ) (by nlinarith) (by linarith) hdx⟩

open Classical in
lemma exists_coloring_many_good {α ι : Type*} [Fintype ι] (S : Finset α) (g : α → ι)
    (G : α → Finset ι) (m : ℕ) (hm : 0 < m) (hg : ∀ a ∈ S, g a ∉ G a)
    (hG : ∀ a ∈ S, 2 * (G a).card ≤ m) :
    ∃ χ : ι → Fin m, S.card ≤ 2 * (S.filter fun a => ∀ j ∈ G a, χ j ≠ χ (g a)).card := by
  have hcol : ∀ {j k : ι}, j ≠ k → m * (univ.filter fun χ : ι → Fin m => χ j = χ k).card = Fintype.card (ι → Fin m) := fun {j k} hjk => by
    set e := Equiv.funSplitAt j (Fin m); have hk : k ≠ j := hjk.symm
    have h1 : (univ.filter fun χ : ι → Fin m => χ j = χ k).card = Fintype.card ({ i // i ≠ j } → Fin m) := by
      rw [card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
      have : ∀ (b : Fin m) (f : { i // i ≠ j } → Fin m),
          (if (e.symm (b, f)) j = (e.symm (b, f)) k then 1 else 0 : ℕ) = if f ⟨k, hk⟩ = b then 1 else 0 := fun b f => by
        simp only [e, Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_symm_mk, hk, dite_false, dite_true]
        by_cases h : b = f ⟨k, hk⟩ <;> simp [h, Ne.symm]
      simp only [this, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  set N := Fintype.card (ι → Fin m)
  let good : (ι → Fin m) → ℕ := fun χ => (S.filter fun a => ∀ j ∈ G a, χ j ≠ χ (g a)).card
  let bad : (ι → Fin m) → ℕ := fun χ => (S.filter fun a => ¬ ∀ j ∈ G a, χ j ≠ χ (g a)).card
  have hbad : ∀ χ, bad χ ≤ ∑ a ∈ S, ∑ j ∈ G a, (if χ j = χ (g a) then 1 else 0 : ℕ) := fun χ => by
    rw [show bad χ = ∑ a ∈ S, if ¬ ∀ j ∈ G a, χ j ≠ χ (g a) then 1 else 0 from card_filter _ _]
    refine sum_le_sum fun a _ => ?_
    by_cases h : ∀ j ∈ G a, χ j ≠ χ (g a)
    · rw [if_neg (not_not_intro h)]; exact Nat.zero_le _
    · rw [if_pos h]; push Not at h; obtain ⟨j, hj, hjeq⟩ := h
      simpa [hjeq] using single_le_sum (f := fun j => (if χ j = χ (g a) then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) hj
  have hsum : m * ∑ χ, bad χ ≤ ∑ a ∈ S, (G a).card * N :=
    (Nat.mul_le_mul_left _ (sum_le_sum fun χ _ => hbad χ)).trans_eq (by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm]
      have hga : ∀ j ∈ G a, (∑ x : ι → Fin m, m * if x j = x (g a) then 1 else 0) = N := fun j hj => by
        rw [← mul_sum, ← card_filter]; exact hcol (fun h => hg a ha (h ▸ hj))
      rw [sum_congr rfl hga, sum_const, smul_eq_mul])
  have hsum2 : 2 * ∑ χ, bad χ ≤ S.card * N := Nat.le_of_mul_le_mul_left (by
    calc m * (2 * ∑ χ, bad χ) = 2 * (m * ∑ χ, bad χ) := by ring
      _ ≤ 2 * ∑ a ∈ S, (G a).card * N := Nat.mul_le_mul_left _ hsum
      _ = ∑ a ∈ S, 2 * (G a).card * N := by rw [mul_sum]; simp [mul_assoc]
      _ ≤ ∑ _a ∈ S, m * N := sum_le_sum fun a ha => Nat.mul_le_mul_right _ (hG a ha)
      _ = m * (S.card * N) := by rw [sum_const, smul_eq_mul]; ring) hm
  have htot : ∑ χ, good χ + ∑ χ, bad χ = S.card * N := by
    rw [← sum_add_distrib, sum_congr rfl fun χ _ => card_filter_add_card_filter_not _, sum_const, card_univ, smul_eq_mul, mul_comm]
  show ∃ χ, S.card ≤ 2 * good χ
  by_contra hcon; push Not at hcon
  have hlt := sum_lt_sum_of_nonempty (⟨fun _ => ⟨0, hm⟩, mem_univ _⟩ : (univ : Finset (ι → Fin m)).Nonempty) fun χ _ => hcon χ
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hlt
  change 2 * ∑ χ, good χ < N * S.card at hlt
  nlinarith

lemma positive_case (A : Finset ℤ) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧ A.card ≤ 4 * K A.card * B.card := by
  classical
  have hm : 0 < 2 * K A.card := by unfold K; positivity
  have hni : ∀ a ∈ A, idx A (dyIdx a) ∉ (Fset A a).image (idx A) := fun a ha h => by
    obtain ⟨j, hj, heq⟩ := mem_image.1 h
    obtain ⟨hne, δ, _, hw⟩ := (mem_erase.1 hj).imp id mem_biUnion.1
    have hda : dyIdx a < A.sup dyIdx + 1 := Nat.lt_succ_of_le (le_sup (f := dyIdx) ha)
    have hv := congrArg Fin.val heq; simp only [idx, Fin.val_ofNat] at hv
    rw [Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hw).1), Nat.mod_eq_of_lt hda] at hv; exact hne hv
  obtain ⟨χ, hχ⟩ := exists_coloring_many_good A (fun a => idx A (dyIdx a)) (fun a => (Fset A a).image (idx A))
    (2 * K A.card) hm hni (fun a _ => by have := card_image_le (s := Fset A a) (f := idx A); have := card_Fset_le A a; omega)
  set T := A.filter fun a => ∀ j ∈ (Fset A a).image (idx A), χ j ≠ χ (idx A (dyIdx a))
  have ⟨c, hc⟩ : ∃ c : Fin (2 * K A.card), T.card ≤ 2 * K A.card * (T.filter fun a => χ (idx A (dyIdx a)) = c).card := by
    by_contra h; push Not at h
    have hlt := sum_lt_sum_of_nonempty (⟨⟨0, hm⟩, mem_univ _⟩ : (univ : Finset (Fin (2 * K A.card))).Nonempty) fun c _ => h c
    rw [← mul_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  set B := A.filter fun a => χ (idx A (dyIdx a)) = c ∧ ∀ j ∈ (Fset A a).image (idx A), χ j ≠ c
  refine ⟨B, filter_subset _ _, fun x hx S hS h2 hsum => ?_, ?_⟩
  · have hSB : S ⊆ B := hS.trans (erase_subset _ _)
    obtain ⟨z, hzS, a, ha, hmem⟩ := obstruction A hpos (mem_filter.1 hx).1 (hSB.trans (filter_subset _ _)) h2 hsum
    have haB : a ∈ B := ha.elim (· ▸ hx) (hSB ·)
    exact (mem_filter.1 haB).2.2 _ (mem_image_of_mem _ hmem) (mem_filter.1 (hSB hzS)).2.1
  · have hsub : T.filter (fun a => χ (idx A (dyIdx a)) = c) ⊆ B := fun a ha => by
      obtain ⟨hT, hca⟩ := mem_filter.1 ha; obtain ⟨haA, hg⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨haA, hca, fun j hj => hca ▸ hg j hj⟩
    have h0 : A.card ≤ 2 * T.card := by convert hχ
    have := Nat.mul_le_mul_left (2 * K A.card) (card_le_card hsub)
    linarith

lemma lower_bound (n : ℕ) (hn : 2 ≤ n) : (1 / 1024 : ℝ) * n / log n ^ 2 ≤ Erdos790.l n := by
  classical
  have hgen : ∀ A : Finset ℤ, A.card = n → ∃ B ⊆ A, DistinctSubsetSumFree B ∧ n ≤ 16 * K n * B.card := fun A hA => by
    have hsp : A.card ≤ 4 * (A.filter (0 < ·)).card ∨ A.card ≤ 4 * (A.filter (· < 0)).card := by
      have hsub : A ⊆ insert 0 (A.filter (0 < ·) ∪ A.filter (· < 0)) := fun x hx => by
        rcases lt_trichotomy x 0 with h | h | h <;> simp [hx, h]
      have := card_le_card hsub; have := card_insert_le (0 : ℤ) (A.filter (0 < ·) ∪ A.filter (· < 0))
      have := card_union_le (A.filter (0 < ·)) (A.filter (· < 0)); omega
    have hKm : ∀ {a b}, a ≤ b → K a ≤ K b := fun h => by
      unfold K; have := Nat.clog_mono_right 2 h; exact Nat.mul_le_mul (by omega) (by omega)
    rcases hsp with h | h
    · set P := A.filter (0 < ·)
      obtain ⟨B, hBP, hB, hcard⟩ := positive_case P fun a ha => (mem_filter.1 ha).2
      have hKP : K P.card ≤ K A.card := hKm (card_le_card (filter_subset (0 < ·) A))
      have := Nat.mul_le_mul_right B.card hKP
      exact ⟨B, hBP.trans (filter_subset _ _), hB, by rw [← hA]; nlinarith⟩
    · set P := (A.filter (· < 0)).image (-·)
      have hPc : P.card = (A.filter (· < 0)).card := card_image_of_injective _ neg_injective
      obtain ⟨B, hBP, hB, hcard⟩ := positive_case P fun a ha => by obtain ⟨y, hy, rfl⟩ := mem_image.1 ha; have := (mem_filter.1 hy).2; omega
      refine ⟨B.image (-·), fun y hy => ?_, fun x hx S hS h2 hsum => ?_, ?_⟩
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hy; obtain ⟨v, hv, rfl⟩ := mem_image.1 (hBP hw); simpa using (mem_filter.1 hv).1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        refine hB y hy (S.image (-·)) (fun z hz => ?_) (by rwa [card_image_of_injective _ neg_injective])
          (by rw [sum_image (fun _ _ _ _ h => neg_injective h), sum_neg_distrib, hsum, neg_neg])
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hz; obtain ⟨hux, huB⟩ := mem_erase.1 (hS hu); obtain ⟨v, hv, rfl⟩ := mem_image.1 huB
        exact mem_erase.2 ⟨fun h => hux (by simpa using h), by simpa using hv⟩
      · rw [card_image_of_injective _ neg_injective, ← hA]
        have hKP : K P.card ≤ K A.card := hKm (by rw [hPc]; exact card_le_card (filter_subset _ _))
        have := Nat.mul_le_mul_right B.card hKP
        nlinarith
  set M := 16 * K n; have hM : 0 < M := by unfold M K; positivity
  set k0 := (n + M - 1) / M with hk0def
  have hk0le : k0 ≤ n := Nat.div_le_of_le_mul (by
    have : n + M ≤ M * n + 1 := by nlinarith
    omega)
  have hk0 : k0 ≤ Erdos790.l n := by
    unfold Erdos790.l
    exact Nat.le_findGreatest hk0le fun A hA => by
      obtain ⟨B, hBA, hB, hnB⟩ := hgen A hA
      exact ⟨B, hBA, hB, (Nat.div_le_iff_le_mul_add_pred hM).2 (by omega)⟩
  have hlow : n ≤ M * Erdos790.l n := by
    have h1 := Nat.div_add_mod (n + M - 1) M; have h2 := Nat.mod_lt (n + M - 1) hM
    rw [← hk0def] at h1
    have h3 : M * k0 ≤ M * Erdos790.l n := Nat.mul_le_mul_left M hk0
    generalize M * k0 = x at h1 h3; omega
  have hK : (K n : ℝ) ≤ 64 * log n ^ 2 := by
    unfold K
    have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    set c := Nat.clog 2 n; set p := c - 1
    have hpl : (p : ℝ) * log 2 < log n := by
      have := log_lt_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ p < n); rwa [log_pow] at this
    have hL2 : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
    have hcR : (c : ℝ) ≤ p + 1 := by exact_mod_cast (by omega : c ≤ p + 1)
    have hpL : (p : ℝ) * 0.69 ≤ log n := by nlinarith [log_two_gt_d9]
    push_cast; nlinarith [mul_le_mul hcR hcR (by positivity) (by positivity), log_two_gt_d9]
  have hlog : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (n : ℝ) ≤ 16 * K n * Erdos790.l n := by exact_mod_cast hlow
  have h3 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (Erdos790.l n))
  rw [div_le_iff₀ (by positivity)]; nlinarith

lemma asymp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - ε) ≤ Erdos790.l n := by
  have hkey : ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤ (1 / 1024 : ℝ) * x / log x ^ 2 := by
    filter_upwards [(isLittleO_log_rpow_atTop (half_pos hε)).bound (sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 1024)),
      eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < log x := log_pos hx1; have hx0 : 0 < x := by linarith
    rw [norm_of_nonneg hl.le, norm_of_nonneg (by positivity)] at hx
    have hsq : log x ^ 2 ≤ (1 / 1024 : ℝ) * x ^ ε := by
      calc log x ^ 2 ≤ (√(1 / 1024 : ℝ) * x ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ hl.le hx 2
        _ = (1 / 1024 : ℝ) * x ^ ε := by rw [mul_pow, sq_sqrt (by norm_num), ← rpow_natCast (x ^ (ε / 2)), ← rpow_mul hx0.le]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc x ^ (1 - ε) * log x ^ 2 ≤ x ^ (1 - ε) * ((1 / 1024 : ℝ) * x ^ ε) := by gcongr
      _ = (1 / 1024 : ℝ) * x := by rw [mul_left_comm, ← rpow_add hx0]; simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hkey, eventually_ge_atTop 2] with n hn h2n
  exact hn.trans (lower_bound n h2n)

end OMA.E790

theorem OMA.solution : type_of% @Erdos790.erdos_790.parts.ii := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [OMA.E790.asymp (1 / 4) (by norm_num), Filter.eventually_ge_atTop 1] with n hn h1n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h1n
  simp only [Function.comp]
  rw [le_div_iff₀ (Real.sqrt_pos.2 hnpos), Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
  norm_num at hn ⊢; exact hn
