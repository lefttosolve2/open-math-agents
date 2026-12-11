import FormalConjectures.ErdosProblems.«781»
import Mathlib.Data.List.GetD

open Erdos781 Finset

private def Forces (k n : ℕ) : Prop :=
  ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n, IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ

private def bStart (w : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, w j
private lemma bStart_succ (w : ℕ → ℕ) (i : ℕ) : bStart w (i + 1) = bStart w i + w i := sum_range_succ w i
private lemma bStart_mono (w : ℕ → ℕ) : Monotone (bStart w) := monotone_nat_of_le_succ fun n ↦ by rw [bStart_succ]; omega

private lemma sampleWave {w : ℕ → ℕ} (hAnti : Antitone w) {s t : ℕ} (hs : 0 < s) (hst : s * (s - 1) + 1 ≤ t)
    (x : Fin t → ℕ) (hx : ∀ i : Fin t, bStart w i ≤ x i ∧ x i < bStart w ((i : ℕ) + 1)) :
    ∃ y : Fin s → Fin t, IsDescendingWave (x ∘ y) ∧
      (∀ i j : Fin s, i < j → x (y i) + w (t - 1) ≤ x (y j)) ∧ ∀ j : Fin s, (j : ℕ) + 1 = s → (y j : ℕ) = t - 1 := by
  let off (r : ℕ) : ℕ := r * (r + 1); let rem (i : Fin s) : ℕ := s - 1 - i; let idx (i : Fin s) : ℕ := t - 1 - off (rem i)
  have hoff_m : Monotone off := fun _ _ h ↦ Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have hoff (i : Fin s) : off (rem i) ≤ t - 1 := by
    have hbd : off (rem i) ≤ off (s - 1) := hoff_m (Nat.sub_le (s - 1) i)
    have htop : off (s - 1) = s * (s - 1) := by dsimp [off]; rw [show s - 1 + 1 = s by omega, Nat.mul_comm]
    rw [htop] at hbd; omega
  have hidx (i : Fin s) : idx i + off (rem i) = t - 1 := Nat.sub_add_cancel (hoff i)
  let y (i : Fin s) : Fin t := ⟨idx i, lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩
  have hSp (i j : Fin s) (hij : i < j) : idx i + 2 ≤ idx j := by
    have := hoff_m (show rem j + 1 ≤ rem i by dsimp [rem]; omega)
    have : off (rem j) + 2 ≤ off (rem j + 1) := by dsimp [off]; nlinarith
    have := hidx i; have := hidx j; omega
  refine ⟨y, ⟨fun i j hij ↦ ((hx (y i)).2.trans_le (bStart_mono w (by have := hSp i j hij; change idx i + 1 ≤ idx j; omega))).trans_le (hx (y j)).1, ?_⟩, ?_, ?_⟩
  · intro i j l hij hjl
    have hri : rem i = rem j + 1 := by dsimp [rem]; omega
    have hrj : rem j = rem l + 1 := by dsimp [rem]; omega
    have hId : off (rem i) + off (rem l) = 2 * off (rem j) + 2 := by rw [hri, hrj]; dsimp [off]; ring
    have h2 : idx i + idx l + 2 = 2 * idx j := by have := hidx i; have := hidx j; have := hidx l; omega
    have hsp := hSp i j (show (i : ℕ) < j by omega); let n := idx j - (idx i + 1)
    have hSum : ∑ q ∈ range n, w (idx j + q) ≤ ∑ q ∈ range n, w (idx i + 1 + q) :=
      sum_le_sum fun q _ ↦ hAnti (Nat.add_le_add_right (by omega) q)
    have hCmp : bStart w (idx i + 1) + bStart w (idx j + n) ≤ bStart w (idx i + 1 + n) + bStart w (idx j) := by
      unfold bStart; rw [sum_range_add w (idx j) n, sum_range_add w (idx i + 1) n]; omega
    rw [show idx i + 1 + n = idx j by omega, show idx j + n = idx l + 1 by omega] at hCmp
    have hxi : x (y i) < bStart w (idx i + 1) := (hx (y i)).2
    have hxj : bStart w (idx j) ≤ x (y j) := (hx (y j)).1
    have hxl : x (y l) < bStart w (idx l + 1) := (hx (y l)).2
    change x (y i) + x (y l) ≤ 2 * x (y j); omega
  · intro i j hij
    have hle := hSp i j hij; have hj : idx j < t := (y j).isLt
    have hw := hAnti (show idx i + 1 ≤ t - 1 by omega)
    have hS := bStart_mono w (show idx i + 1 + 1 ≤ idx j by omega); rw [bStart_succ] at hS
    have hxi : x (y i) < bStart w (idx i + 1) := (hx (y i)).2
    have hxj : bStart w (idx j) ≤ x (y j) := (hx (y j)).1; omega
  · intro j hj; change idx j = t - 1; simp [idx, show rem j = 0 by dsimp [rem]; omega, off]

private def sPref : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => sPref n ++ List.replicate (2 * (n + 1)) (n + 1)

private lemma sPref_len (n : ℕ) : (sPref n).length = n * (n + 1) + 1 := by
  induction n with | zero => rfl | succ n ih => simp only [sPref, List.length_append, List.length_replicate, ih]; ring

private lemma sPref_mem_le {n s : ℕ} (hs : s ∈ sPref n) : s ≤ n := by
  induction n with
  | zero => simpa [sPref] using hs
  | succ n ih => rcases List.mem_append.1 hs with h | h; exact (ih h).trans (Nat.le_succ _); exact (List.mem_replicate.1 h).2.le

private lemma sPref_pw (n : ℕ) : (sPref n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [sPref]
  | succ n ih =>
    rw [sPref, List.pairwise_append]
    exact ⟨ih, List.pairwise_replicate.2 (Or.inr le_rfl), fun a ha b hb ↦ (List.mem_replicate.1 hb).2 ▸ (sPref_mem_le ha).trans (Nat.le_succ _)⟩

private lemma sPref_bar (n j : ℕ) (hj : j < (sPref n).length) (hs : 0 < (sPref n)[j]) :
    (sPref n)[j] * ((sPref n)[j] - 1) + 1 ≤ j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by simpa [sPref] using hj
    simp [sPref] at hs
  | succ n ih =>
    simp only [sPref] at hs ⊢
    by_cases hj' : j < (sPref n).length
    · rw [List.getElem_append_left hj'] at hs ⊢; exact ih hj' hs
    · rw [List.getElem_append_right (Nat.le_of_not_gt hj'), List.getElem_replicate, Nat.add_sub_cancel]
      rw [sPref_len] at hj'; simpa [Nat.mul_comm] using Nat.le_of_not_gt hj'

private lemma sPref_sum (k n : ℕ) (hkn : n ≤ k) :
    (((sPref n).map (k - ·)).sum : ℚ) = k + (k : ℚ) * n * (n + 1) - (n : ℚ) * (n + 1) * (2 * n + 1) / 3 := by
  induction n with
  | zero => simp [sPref]
  | succ n ih =>
    simp only [sPref, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rw [ih (by omega), Nat.cast_sub hkn]; push_cast; ring

private lemma block_layout {k : ℕ} (hk : 2 ≤ k) :
    ∃ (B : ℕ) (w : ℕ → ℕ), Antitone w ∧ 0 < B ∧ w 0 = k ∧ w (B - 1) = 1 ∧
      (∀ j < B, 0 < k - w j → (k - w j) * (k - w j - 1) + 1 ≤ j) ∧ ((∑ j ∈ range B, w j) : ℚ) ≤ ((k : ℚ) ^ 3 - 4 * k + 9) / 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  let L := sPref n ++ [n + 1]; let B := L.length; let st (j : ℕ) := L.getD j (n + 1); let w (j : ℕ) := n + 2 - st j
  have hB : B = (sPref n).length + 1 := by simp [B, L]
  have hL : L.Pairwise (· ≤ ·) := List.pairwise_append.2 ⟨sPref_pw n, by simp, fun a ha b hb ↦ (List.mem_singleton.1 hb) ▸ (sPref_mem_le ha).trans (Nat.le_succ _)⟩
  have hst (j : ℕ) : st j ≤ n + 1 := by
    by_cases hj : j < B
    · have hm : L[j] ∈ sPref n ++ [n + 1] := List.getElem_mem hj
      rw [show st j = L[j] from List.getD_eq_getElem L _ hj]
      rcases List.mem_append.1 hm with h | h; exact (sPref_mem_le h).trans (Nat.le_succ _); exact (List.mem_singleton.1 h).le
    · dsimp [st]; rw [List.getD_eq_default L _ (Nat.le_of_not_gt hj)]
  have hanti : Antitone w := fun i j hij ↦ Nat.sub_le_sub_left (by
    by_cases hj : j < B
    · have hi : i < B := hij.trans_lt hj; dsimp [st]; rw [List.getD_eq_getElem L _ hi, List.getD_eq_getElem L _ hj]
      rcases hij.eq_or_lt with rfl | h; rfl; exact List.pairwise_iff_getElem.1 hL i j hi hj h
    · dsimp [st]; rw [List.getD_eq_default L _ (Nat.le_of_not_gt hj)]; exact hst i) _
  have hlast : st (B - 1) = n + 1 := by
    dsimp [st]; rw [List.getD_eq_getElem L _ (show B - 1 < L.length by omega)]
    change (sPref n ++ [n + 1])[B - 1] = n + 1; rw [List.getElem_append_right (by omega)]; simp
  have hfirst : ∀ m, (sPref m)[0]'(by rw [sPref_len]; omega) = 0 := by
    intro m; induction m with | zero => rfl | succ m ih =>
      change (sPref m ++ List.replicate (2 * (m + 1)) (m + 1))[0] = 0; rw [List.getElem_append_left (by rw [sPref_len]; omega)]; exact ih
  refine ⟨B, w, hanti, by omega, ?_, by change n + 2 - st (B - 1) = 1; rw [hlast]; omega, ?_, ?_⟩
  · change n + 2 - st 0 = n + 2; dsimp [st]; rw [List.getD_eq_getElem L _ (show 0 < L.length by omega)]
    change n + 2 - (sPref n ++ [n + 1])[0] = n + 2; rw [List.getElem_append_left (by rw [sPref_len]; omega), hfirst, Nat.sub_zero]
  · intro j hj hpos
    rw [show n + 2 - w j = st j from Nat.sub_sub_self ((hst j).trans (Nat.le_succ _))] at hpos ⊢
    by_cases hj' : j < (sPref n).length
    · dsimp [st] at hpos ⊢; rw [List.getD_eq_getElem L _ hj] at hpos ⊢; dsimp [L] at hpos ⊢
      rw [List.getElem_append_left hj'] at hpos ⊢; exact sPref_bar n j hj' hpos
    · rw [show j = B - 1 by omega, hlast, Nat.add_sub_cancel, hB, Nat.add_sub_cancel, sPref_len, Nat.mul_comm]
  · have hsum : ∑ j ∈ range B, w j = (L.map (n + 2 - ·)).sum := by
      rw [← Fin.sum_univ_eq_sum_range w B, ← Fin.sum_univ_fun_getElem]
      exact sum_congr rfl fun j _ ↦ by simp only [w, st, List.getD_eq_getElem L _ j.isLt]
    apply le_of_eq; rw [← Nat.cast_sum, hsum, show (L.map (n + 2 - ·)).sum = ((sPref n).map (n + 2 - ·)).sum + 1 by simp [L],
      Nat.cast_add, sPref_sum (n + 2) n (by omega)]; push_cast; ring

private lemma forces_layout {k B : ℕ} {w : ℕ → ℕ} (hB : 0 < B) (hmono : Antitone w) (hw0 : w 0 = k) (hwlast : w (B - 1) = 1)
    (hskip : ∀ j < B, 0 < k - w j → (k - w j) * (k - w j - 1) + 1 ≤ j) : Forces k (bStart w B) := by
  intro col; let N := bStart w B; let C (a : ℕ) : Fin 2 := if ha : a < N then col ⟨a, ha⟩ else 0
  let Mono (j : ℕ) : Prop := ∃ γ : Fin 2, ∀ a, bStart w j ≤ a → a < bStart w (j + 1) → C a = γ
  have hex : ∃ j, j < B ∧ Mono j := ⟨B - 1, by omega, C (bStart w (B - 1)), fun a ha hb ↦ by rw [bStart_succ, hwlast] at hb; rw [show a = bStart w (B - 1) by omega]⟩
  let t := Nat.find hex; have ht : t < B ∧ Mono t := Nat.find_spec hex; obtain ⟨γ, hγ⟩ := ht.2
  let b := bStart w t; let s := k - w t
  have hwk : w t ≤ k := hw0 ▸ hmono (Nat.zero_le t)
  have hend : b + (k - s) = bStart w (t + 1) := by rw [bStart_succ, show k - s = w t by omega]
  have hPrev (i : Fin t) : ∃ a, (bStart w i ≤ a ∧ a < bStart w ((i : ℕ) + 1)) ∧ C a = γ := by
    by_contra h; apply Nat.find_min hex i.isLt
    refine ⟨i.isLt.trans ht.1, ⟨1 - (γ : ℕ), by omega⟩, fun a ha hb ↦ Fin.ext ?_⟩
    have hne : (C a : ℕ) ≠ (γ : ℕ) := fun he ↦ h ⟨a, ⟨ha, hb⟩, Fin.ext he⟩; change (C a : ℕ) = 1 - (γ : ℕ); omega
  obtain ⟨x, hx, hxb, hjoin, hxγ⟩ : ∃ x : Fin s → ℕ, IsDescendingWave x ∧ (∀ i, x i < b) ∧
      (∀ i j : Fin s, (i : ℕ) + 1 = j → (j : ℕ) + 1 = s → x i + b ≤ 2 * x j) ∧ ∀ i, C (x i) = γ := by
    rcases Nat.eq_zero_or_pos s with hz | hspos
    · rw [hz]; exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · choose u hmem hpaint using hPrev
      obtain ⟨e, he, hgap, hlast⟩ := sampleWave hmono hspos (hskip t ht.1 hspos) u hmem
      refine ⟨u ∘ e, he, fun i ↦ (hmem (e i)).2.trans_le (bStart_mono w (by have := (e i).isLt; omega)), fun i j hij hj ↦ ?_, fun i ↦ hpaint (e i)⟩
      have hgap' := hgap i j (show (i : ℕ) < j by omega)
      have hlow := (hmem (e j)).1; rw [hlast j hj] at hlow
      have ht0 : 0 < t := by have := (e j).isLt; omega
      have hb : b = bStart w (t - 1) + w (t - 1) := by simpa only [show t - 1 + 1 = t by omega] using bStart_succ w (t - 1)
      dsimp; omega
  let y (i : Fin k) : ℕ := if h : i.1 < s then x ⟨i.1, h⟩ else b + (i.1 - s)
  have hyB (i : Fin k) : y i < b + (k - s) := by dsimp [y]; split_ifs with h; have := hxb ⟨i.1, h⟩; omega; omega
  have hyN (i : Fin k) : y i < N := (hyB i).trans_le (hend.symm ▸ bStart_mono w (by omega))
  refine ⟨fun i ↦ ⟨y i, hyN i⟩, ⟨fun i j hij ↦ by
    dsimp [y]; split_ifs with hi hj hj
    · exact hx.1 hij
    · have := hxb ⟨i.1, hi⟩; omega
    · omega
    · omega,
    fun i j l hij hjl ↦ by
      dsimp [y]; by_cases hi : i.1 < s <;> by_cases hj : j.1 < s <;> by_cases hl : l.1 < s <;>
        simp only [hi, hj, hl, dite_true, dite_false]
      · exact hx.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ hij hjl
      · have hjs : j.1 + 1 = s := by omega
        have := hjoin ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hjs; omega
      · omega
      · have := hxb ⟨i.1, hi⟩; omega
      · omega
      · omega
      · omega
      · omega⟩, γ, fun i ↦ ?_⟩
  have hcy : C (y i) = γ := by dsimp [y]; split_ifs with h; exact hxγ ⟨i.1, h⟩; exact hγ _ (by omega) (hend ▸ by omega)
  simpa only [C, dif_pos (hyN i)] using hcy

private def pEnd (l : ℕ) : ℕ := l * (l + 1)
private def rev (m : ℕ) (i : Fin (pEnd m)) : ℕ := pEnd m - (i.1 + 1)
private lemma rev_anti (m : ℕ) : StrictAnti (rev m) := fun i j hij ↦ by have := i.isLt; have := j.isLt; unfold rev; omega
private lemma w_ex (m : ℕ) (i : Fin (pEnd m)) : ∃ l, rev m i < pEnd l := ⟨m, by have := i.isLt; unfold rev; omega⟩
private noncomputable def wid (m : ℕ) (i : Fin (pEnd m)) : ℕ := Nat.find (w_ex m i)
private lemma rev_lt (m : ℕ) (i : Fin (pEnd m)) : rev m i < pEnd (wid m i) := Nat.find_spec (w_ex m i)
private lemma w_pos (m : ℕ) (i : Fin (pEnd m)) : 0 < wid m i := by
  by_contra! h; have ht := rev_lt m i; rw [show wid m i = 0 by omega] at ht; simp [pEnd] at ht
private lemma w_le (m : ℕ) (i : Fin (pEnd m)) : wid m i ≤ m := Nat.find_min' (w_ex m i) (by have := i.isLt; unfold rev; omega)
private lemma w_anti (m : ℕ) : Antitone (wid m) := fun _ _ hij ↦ Nat.find_min' (w_ex m _) (((rev_anti m).antitone hij).trans_lt (rev_lt m _))
private lemma pEnd_prev {l : ℕ} (hl : 0 < l) : pEnd (l - 1) + l = l ^ 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0); change q * (q + 1) + (q + 1) = (q + 1) ^ 2; ring
private noncomputable def bCol (m : ℕ) (i : Fin (pEnd m)) : Fin 2 := if rev m i < wid m i ^ 2 then 0 else 1
private def bBase (l : ℕ) (γ : Fin 2) : ℕ := pEnd (l - 1) + γ.1 * l

private lemma blk_bds {m : ℕ} {i : Fin (pEnd m)} {γ : Fin 2} (hc : bCol m i = γ) :
    bBase (wid m i) γ ≤ rev m i ∧ rev m i < bBase (wid m i) γ + wid m i := by
  have hp := pEnd_prev (w_pos m i)
  have hl : pEnd (wid m i - 1) ≤ rev m i := Nat.le_of_not_gt fun h ↦ by
    have hp := w_pos m i; have hmin : wid m i ≤ wid m i - 1 := Nat.find_min' (w_ex m i) h; omega
  have hr : rev m i < wid m i ^ 2 + wid m i := by simpa [pEnd, show wid m i * (wid m i + 1) = wid m i ^ 2 + wid m i by ring] using rev_lt m i
  unfold bCol at hc; split at hc
  · subst γ; simpa [bBase, hp] using And.intro hl ‹_›
  · subst γ; simpa [bBase, hp] using And.intro (Nat.le_of_not_gt ‹_›) hr

private lemma lower_obs (m : ℕ) : ¬ Forces (m + 1) (pEnd m) := by
  intro hf; obtain ⟨x, hx, γ, hc⟩ := hf (bCol m)
  let l := wid m (x (Fin.last m))
  have hanti : Antitone (fun i ↦ wid m (x i)) := fun _ _ h ↦ w_anti m (hx.1.monotone h)
  have hl (i : Fin (m + 1)) : l ≤ wid m (x i) := hanti (Fin.le_last i)
  have hgap_anti : Antitone (fun i : Fin m ↦ (x i.succ).1 - (x i.castSucc).1) := by
    cases m with
    | zero => intro i; exact Fin.elim0 i
    | succ m =>
      refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
      have hw := hx.2 i.castSucc.castSucc i.succ.castSucc i.succ.succ rfl rfl
      change (x i.castSucc.castSucc).1 + (x i.succ.succ).1 ≤ 2 * (x i.succ.castSucc).1 at hw
      simp only [Fin.succ_castSucc]; omega
  have same_gap {i j : Fin (pEnd m)} (h1 : bCol m i = γ) (h2 : bCol m j = γ) (hw : wid m i = wid m j) : j.1 - i.1 < wid m i := by
    have b1 := blk_bds h1; have b2 := blk_bds h2; rw [← hw] at b2; have := w_pos m i; have := i.isLt; have := j.isLt; unfold rev at b1 b2; omega
  have diff_gap {i j : Fin (pEnd m)} (h1 : bCol m i = γ) (h2 : bCol m j = γ) (hw : wid m j < wid m i) : wid m i ≤ j.1 - i.1 := by
    have b1 := blk_bds h1; have b2 := blk_bds h2; have hpi := pEnd_prev (w_pos m i); have hpj := pEnd_prev (w_pos m j)
    have hle : wid m j ≤ wid m i - 1 := by omega
    have hmo : pEnd (wid m j) ≤ pEnd (wid m i - 1) := Nat.mul_le_mul hle (by omega)
    have hsq : wid m j ^ 2 ≤ (wid m i - 1) ^ 2 := Nat.pow_le_pow_left hle _
    have he1 : pEnd (wid m i - 1) = (wid m i - 1) ^ 2 + (wid m i - 1) := by unfold pEnd; ring
    have he2 : pEnd (wid m j) = wid m j ^ 2 + wid m j := by unfold pEnd; ring
    have := i.isLt; have := j.isLt
    fin_cases γ
    · simp only [bBase, Fin.val_zero, zero_mul, add_zero, hpj] at b1 b2; unfold rev at b1 b2; omega
    · simp only [bBase, Fin.val_one, one_mul, hpi, hpj] at b1 b2; unfold rev at b1 b2; omega
  have rep_w {i j : Fin (m + 1)} (hij : i < j) (hw : wid m (x i) = wid m (x j)) : wid m (x i) = l := by
    let ig : Fin m := ⟨i.1, by have := j.isLt; have : i.1 < j.1 := hij; omega⟩
    have hsame : wid m (x ig.castSucc) = wid m (x ig.succ) := by
      have h1 : wid m (x ig.succ) ≤ wid m (x ig.castSucc) := hanti (show ig.castSucc ≤ ig.succ by change i.1 ≤ i.1 + 1; omega)
      have h2 : wid m (x j) ≤ wid m (x ig.succ) := hanti (show ig.succ ≤ j by change i.1 + 1 ≤ j.1; have : i.1 < j.1 := hij; omega)
      have hie : ig.castSucc = i := Fin.ext rfl; rw [hie] at h1 ⊢; omega
    have hsm : (x ig.succ).1 - (x ig.castSucc).1 < wid m (x i) := by
      have := same_gap (hc ig.castSucc) (hc ig.succ) hsame; rwa [show ig.castSucc = i from Fin.ext rfl] at this
    have hall (n : ℕ) (hin : i.1 ≤ n) (hn : n < m + 1) : wid m (x ⟨n, hn⟩) = wid m (x i) := by
      induction n, hin using Nat.le_induction with
      | base => rfl
      | succ n hin ih =>
        let g : Fin m := ⟨n, by omega⟩
        have hnow : wid m (x g.castSucc) = wid m (x i) := ih (by omega)
        have hnx : wid m (x g.succ) ≤ wid m (x g.castSucc) := hanti (show g.castSucc ≤ g.succ by change n ≤ n + 1; omega)
        have hg : (x g.succ).1 - (x g.castSucc).1 ≤ (x ig.succ).1 - (x ig.castSucc).1 := hgap_anti (show ig ≤ g from hin)
        change wid m (x g.succ) = wid m (x i)
        by_contra! hne; have := diff_gap (hc g.castSucc) (hc g.succ) (by omega : wid m (x g.succ) < wid m (x g.castSucc)); omega
    exact (hall m (by have := i.isLt; omega) (by omega)).symm
  let code (i : Fin (m + 1)) : Fin m :=
    if h : wid m (x i) = l then ⟨m - l + (rev m (x i) - bBase l γ), by
      have hlp : 0 < l := w_pos _ _
      have := (blk_bds (hc i)).2; rw [h] at this; have hml := w_le m (x i); rw [h] at hml; omega⟩
    else ⟨m - wid m (x i), Nat.sub_lt ((w_pos m (x i)).trans_le (w_le m (x i))) (w_pos m (x i))⟩
  have hinj : Function.Injective code := fun i j hij ↦ by
    have hv := congrArg Fin.val hij; have := hl i; have := hl j; have := w_le m (x i); have := w_le m (x j)
    by_cases hi : wid m (x i) = l <;> by_cases hj : wid m (x j) = l <;> simp only [code, hi, hj, dite_true, dite_false, Fin.val_mk] at hv
    · have b1 := (blk_bds (hc i)).1; have b2 := (blk_bds (hc j)).1; rw [hi] at b1; rw [hj] at b2
      exact hx.1.injective (congrArg Fin.val ((rev_anti m).injective (by omega : rev m (x i) = rev m (x j))))
    · omega
    · omega
    · rcases lt_trichotomy i j with h | rfl | h
      · exact (hi (rep_w h (by omega))).elim
      · rfl
      · exact (hj (rep_w h (by omega))).elim
  have hcard := Fintype.card_le_of_injective code hinj; simp at hcard

theorem OMA.solution : type_of% @Erdos781.erdos_781.variants.brown_erdos_freedman := by
  intro k hk
  rcases eq_or_ne k 1 with rfl | hne
  · have h1 : Forces 1 1 := fun c ↦ ⟨fun _ ↦ 0, ⟨fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl _ h).elim, fun _ _ _ _ _ ↦ by norm_num⟩, c 0, fun _ ↦ rfl⟩
    have hu : Erdos781.f 1 ≤ 1 := Nat.sInf_le (s := {n | Forces 1 n}) h1
    have hf : Forces 1 (Erdos781.f 1) := Nat.sInf_mem (s := {n | Forces 1 n}) ⟨1, h1⟩
    obtain ⟨x, _⟩ := hf (fun _ ↦ 0); have := (x 0).isLt
    refine ⟨by omega, ?_⟩
    have : (Erdos781.f 1 : ℚ) ≤ 1 := by exact_mod_cast hu
    push_cast; norm_num; linarith
  obtain ⟨B, w, hw, hB, hw0, hwlast, hskip, hsum⟩ := block_layout (by omega : 2 ≤ k)
  let N := bStart w B; have hforce : Forces k N := forces_layout hB hw hw0 hwlast hskip
  have hu : Erdos781.f k ≤ N := Nat.sInf_le (s := {n | Forces k n}) hforce
  have hf : Forces k (Erdos781.f k) := Nat.sInf_mem (s := {n | Forces k n}) ⟨N, hforce⟩
  refine ⟨?_, (Nat.cast_le.2 hu).trans (by simpa [N, bStart, Nat.cast_sum] using hsum)⟩
  by_contra! hbad
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have heq : (m + 1) ^ 2 - (m + 1) = pEnd m := Nat.sub_eq_of_eq_add (by unfold pEnd; ring)
  have hle : Erdos781.f (m + 1) ≤ pEnd m := by rw [← heq]; exact Nat.le_of_lt_succ hbad
  exact lower_obs m (fun c ↦ by
    obtain ⟨x, hx, γ, hγ⟩ := hf (fun i ↦ c (Fin.castLE hle i))
    exact ⟨fun i ↦ Fin.castLE hle (x i), hx, γ, hγ⟩)
