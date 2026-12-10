import FormalConjectures.ErdosProblems.«781»
import Mathlib.Data.List.GetD

namespace E781
open Finset

theorem appC {k s b : ℕ} (hsk : s ≤ k) (x : Fin s → ℕ) (hx : Erdos781.IsDescendingWave x)
    (hbef : ∀ i, x i < b) (hjn : ∀ i j : Fin s, (i : ℕ) + 1 = j → (j : ℕ) + 1 = s → x i + b ≤ 2 * x j)
    (c : ℕ → Fin 2) (γ : Fin 2) (hc : ∀ i, c (x i) = γ) (hbl : ∀ a, b ≤ a → a < b + (k - s) → c a = γ) :
    ∃ y : Fin k → ℕ, Erdos781.IsDescendingWave y ∧ (∀ i, y i < b + (k - s)) ∧ ∀ i, c (y i) = γ := by
  let y (i : Fin k) := if h : i.val < s then x ⟨i.val, h⟩ else b + (i.val - s)
  refine ⟨y, ⟨fun {i j} hij ↦ ?_, fun {i j l} hij hjl ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · have : i.val < j.val := hij; dsimp [y]; split_ifs with hi hj hj
    · exact hx.1 this
    · have := hbef ⟨i.val, hi⟩; omega
    · omega
    · omega
  · dsimp [y]
    by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s <;> by_cases hl : (l : ℕ) < s <;>
      simp only [hi, hj, hl, dite_true, dite_false]
    · exact hx.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨l.val, hl⟩ hij hjl
    · have hls : l.val = s := by omega
      have hjs : j.val + 1 = s := by omega
      have hh := hjn ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hjs
      omega
    · omega
    · have := hbef ⟨i.val, hi⟩; omega
    · omega
    · omega
    · omega
    · omega
  · have := i.isLt; dsimp [y]; split_ifs with hs
    · have := hbef ⟨i.val, hs⟩; omega
    · omega
  · have := i.isLt; dsimp [y]; split_ifs with hs
    · exact hc ⟨i.val, hs⟩
    · exact hbl _ (by omega) (by omega)

def Frc (k n : ℕ) : Prop :=
  ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n, Erdos781.IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ

theorem frcM {k n m : ℕ} (hnm : n ≤ m) (h : Frc k n) : Frc k m := fun c ↦
  let ⟨x, hx, γ, hγ⟩ := h fun i ↦ c (Fin.castLE hnm i); ⟨fun i ↦ Fin.castLE hnm (x i), hx, γ, hγ⟩

theorem frc1 : Frc 1 1 := fun c ↦
  ⟨fun _ ↦ 0, ⟨fun {i j} hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim, fun _ _ _ _ _ ↦ by norm_num⟩,
    c 0, fun _ ↦ rfl⟩

def bS (w : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, w j
theorem bS_succ (w : ℕ → ℕ) (i : ℕ) : bS w (i + 1) = bS w i + w i := sum_range_succ w i
theorem bS_mono (w : ℕ → ℕ) : Monotone (bS w) := monotone_nat_of_le_succ fun n ↦ by rw [bS_succ]; omega

theorem bS_cmp (w : ℕ → ℕ) (ha : Antitone w) (a b n : ℕ) (hab : a ≤ b) :
    bS w a + bS w (b + n) ≤ bS w (a + n) + bS w b := by
  have hSum : ∑ j ∈ range n, w (b + j) ≤ ∑ j ∈ range n, w (a + j) :=
    sum_le_sum fun j _ ↦ ha (Nat.add_le_add_right hab j)
  unfold bS; rw [sum_range_add, sum_range_add]; omega

theorem smpW (w : ℕ → ℕ) (ha : Antitone w) {s t : ℕ} (hs : 0 < s) (hst : s * (s - 1) + 1 ≤ t)
    (x : Fin t → ℕ) (hx : ∀ i : Fin t, bS w i ≤ x i ∧ x i < bS w ((i : ℕ) + 1)) :
    ∃ y : Fin s → Fin t, Erdos781.IsDescendingWave (x ∘ y) ∧
      (∀ i j : Fin s, i < j → x (y i) + w (t - 1) ≤ x (y j)) ∧ ∀ j : Fin s, (j : ℕ) + 1 = s → (y j : ℕ) = t - 1 := by
  let off (r : ℕ) := r * (r + 1); let rem (i : Fin s) := s - 1 - (i : ℕ); let idx (i : Fin s) := t - 1 - off (rem i)
  have hm : Monotone off := fun _ _ hr ↦ Nat.mul_le_mul hr (Nat.add_le_add_right hr 1)
  have hoff (i : Fin s) : off (rem i) ≤ t - 1 := by
    have hrm : rem i ≤ s - 1 := Nat.sub_le _ _
    have hbd := hm hrm
    have ht : off (s - 1) = s * (s - 1) := by unfold off; rw [show s - 1 + 1 = s by omega, Nat.mul_comm]
    omega
  have hidx (i : Fin s) : idx i + off (rem i) = t - 1 := Nat.sub_add_cancel (hoff i)
  let y (i : Fin s) : Fin t := ⟨idx i, lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩
  have hSp (i j : Fin s) (hij : i < j) : idx i + 2 ≤ idx j := by
    have hi := i.isLt; have hj := j.isLt; have : (i : ℕ) < j := hij
    have hCmp := hm (by dsimp [rem]; omega : rem j + 1 ≤ rem i)
    have hGn : off (rem j) + 2 ≤ off (rem j + 1) := by unfold off; nlinarith
    have := hidx i; have := hidx j; omega
  have hSc (i j l : Fin s) (hij : (i : ℕ) + 1 = j) (hjl : (j : ℕ) + 1 = l) : idx i + idx l + 2 = 2 * idx j := by
    have hi := i.isLt; have hj := j.isLt; have hl := l.isLt
    have hri : rem i = rem j + 1 := by dsimp [rem]; omega
    have hrj : rem j = rem l + 1 := by dsimp [rem]; omega
    have hId : off (rem i) + off (rem l) = 2 * off (rem j) + 2 := by rw [hri, hrj]; unfold off; ring
    have := hidx i; have := hidx j; have := hidx l; omega
  refine ⟨y, ⟨fun {i j} hij ↦ ?_, fun {i j l} hij hjl ↦ ?_⟩, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · have := hSp i j hij; exact ((hx (y i)).2.trans_le (bS_mono w (by omega : idx i + 1 ≤ idx j))).trans_le (hx (y j)).1
  · let n := idx j - (idx i + 1)
    have hSp' := hSp i j (show (i : ℕ) < j by omega); have hSc' := hSc i j l hij hjl
    have hL : idx i + 1 + n = idx j := by dsimp [n]; omega
    have hR : idx j + n = idx l + 1 := by dsimp [n]; omega
    have hSt := bS_cmp w ha (idx i + 1) (idx j) n (by omega)
    rw [hL, hR] at hSt
    have hxi : x (y i) < bS w (idx i + 1) := (hx (y i)).2
    have hxj : bS w (idx j) ≤ x (y j) := (hx (y j)).1
    have hxl : x (y l) < bS w (idx l + 1) := (hx (y l)).2
    change x (y i) + x (y l) ≤ 2 * x (y j); omega
  · have hle := hSp i j hij; have hj : idx j < t := (y j).isLt; have hw := ha (by omega : idx i + 1 ≤ t - 1)
    have hSt := bS_mono w (by omega : idx i + 1 + 1 ≤ idx j)
    rw [bS_succ w (idx i + 1)] at hSt
    have hxi : x (y i) < bS w (idx i + 1) := (hx (y i)).2
    have hxj : bS w (idx j) ≤ x (y j) := (hx (y j)).1
    omega
  · have hRm : rem j = 0 := by dsimp [rem]; omega
    change idx j = t - 1; simp [idx, hRm, off]

def sp : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => sp n ++ List.replicate (2 * (n + 1)) (n + 1)

lemma sp_len (n : ℕ) : (sp n).length = n * (n + 1) + 1 := by
  induction n with | zero => rfl | succ n ih => simp [sp, ih]; ring

lemma sp_mem {n s : ℕ} (hs : s ∈ sp n) : s ≤ n := by
  induction n with
  | zero => simpa [sp] using hs
  | succ n ih =>
    rw [sp, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (ih hs).trans (Nat.le_succ _)
    · exact (List.mem_replicate.mp hs).2.le

lemma sp_pw (n : ℕ) : (sp n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [sp]
  | succ n ih =>
    rw [sp, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩
    rw [(List.mem_replicate.mp hb).2]; exact (sp_mem ha).trans (Nat.le_succ _)

lemma sp_pos (n : ℕ) : 0 < (sp n).length := by rw [sp_len]; omega

lemma sp_first (n : ℕ) : (sp n)[0]'(sp_pos n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (sp n ++ List.replicate (2 * (n + 1)) (n + 1))[0] = 0
    rw [List.getElem_append_left (sp_pos n)]; exact ih

lemma sp_bar (n j : ℕ) (hj : j < (sp n).length) (hs : 0 < (sp n)[j]) : (sp n)[j] * ((sp n)[j] - 1) + 1 ≤ j := by
  induction n with
  | zero =>
    have : j = 0 := by simpa [sp] using hj
    subst j; simp [sp] at hs
  | succ n ih =>
    simp only [sp] at hs ⊢
    by_cases hj' : j < (sp n).length
    · rw [List.getElem_append_left hj'] at hs ⊢; exact ih hj' hs
    · rw [List.getElem_append_right (Nat.le_of_not_gt hj'), List.getElem_replicate, Nat.add_sub_cancel]
      rw [sp_len] at hj'; simpa [Nat.mul_comm] using Nat.le_of_not_gt hj'

lemma sp_sum (k n : ℕ) (hkn : n ≤ k) :
    (((sp n).map fun s ↦ k - s).sum : ℚ) = k + (k : ℚ) * n * (n + 1) - (n : ℚ) * (n + 1) * (2 * n + 1) / 3 := by
  induction n with
  | zero => simp [sp]
  | succ n ih =>
    simp only [sp, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rw [ih (by omega), Nat.cast_sub hkn]; push_cast; ring

lemma exLay (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℕ, ∃ w : ℕ → ℕ, Antitone w ∧ 0 < B ∧ w 0 = k ∧ w (B - 1) = 1 ∧
      (∀ j < B, 0 < k - w j → (k - w j) * (k - w j - 1) + 1 ≤ j) ∧
      ((∑ j ∈ range B, w j) : ℚ) ≤ ((k : ℚ) ^ 3 - 4 * k + 9) / 3 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = n + 2 := by omega
  clear hn; subst k
  let L := sp n ++ [n + 1]; let B := L.length
  let st (j : ℕ) := L.getD j (n + 1); let w (j : ℕ) := n + 2 - st j
  have hB : B = (sp n).length + 1 := by simp [B, L]
  have hL : L.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨sp_pw _, by simp, fun a ha b hb ↦ by rw [List.mem_singleton.mp hb]; exact (sp_mem ha).trans (Nat.le_succ _)⟩
  have hst (j : ℕ) : st j ≤ n + 1 := by
    by_cases hj : j < B
    · have hm : st j ∈ sp n ++ [n + 1] := by change L.getD j (n + 1) ∈ L; rw [List.getD_eq_getElem L _ hj]; exact List.getElem_mem hj
      rcases List.mem_append.mp hm with hm | hm
      · exact (sp_mem hm).trans (Nat.le_succ _)
      · exact (List.mem_singleton.mp hm).le
    · dsimp [st]; rw [List.getD_eq_default L _ (Nat.le_of_not_gt hj)]
  have hanti : Antitone w := fun i j hij ↦ Nat.sub_le_sub_left (by
    by_cases hj : j < B
    · have hi : i < B := hij.trans_lt hj; dsimp [st]; rw [List.getD_eq_getElem L _ hi, List.getD_eq_getElem L _ hj]
      rcases hij.eq_or_lt with rfl | hij'
      · rfl
      · exact List.pairwise_iff_getElem.mp hL i j hi hj hij'
    · dsimp [st]; rw [List.getD_eq_default L _ (Nat.le_of_not_gt hj)]; exact hst i) _
  have hBp : 0 < B := by omega
  have hlast : st (B - 1) = n + 1 := by
    dsimp [st]; rw [List.getD_eq_getElem L _ (by change B - 1 < B; omega)]
    change (sp n ++ [n + 1])[B - 1] = n + 1; rw [List.getElem_append_right (by omega)]; simp
  refine ⟨B, w, hanti, hBp, ?_, ?_, ?_, ?_⟩
  · change n + 2 - st 0 = n + 2; dsimp [st]; rw [List.getD_eq_getElem L _ hBp]
    change n + 2 - (sp n ++ [n + 1])[0] = n + 2
    rw [List.getElem_append_left (sp_pos n), sp_first n, Nat.sub_zero]
  · change n + 2 - st (B - 1) = 1; rw [hlast]; omega
  · intro j hj hpos
    rw [show n + 2 - w j = st j from Nat.sub_sub_self ((hst j).trans (Nat.le_succ _))] at hpos ⊢
    by_cases hj' : j < (sp n).length
    · dsimp [st] at hpos ⊢; rw [List.getD_eq_getElem L _ hj] at hpos ⊢; dsimp [L] at hpos ⊢
      rw [List.getElem_append_left hj'] at hpos ⊢; exact sp_bar n j hj' hpos
    · rw [show j = B - 1 by omega, hlast, Nat.add_sub_cancel, hB, Nat.add_sub_cancel, sp_len, Nat.mul_comm (n + 1) n]
  · have hsum : (∑ j ∈ range B, w j) = (L.map fun s ↦ n + 2 - s).sum := by
      rw [← Fin.sum_univ_eq_sum_range w B, ← Fin.sum_univ_fun_getElem]
      exact sum_congr rfl fun j _ ↦ by simp only [w, st, List.getD_eq_getElem L _ j.isLt]
    apply le_of_eq
    rw [← Nat.cast_sum, hsum, show (L.map fun s ↦ n + 2 - s).sum = ((sp n).map fun s ↦ n + 2 - s).sum + 1 by simp [L],
      Nat.cast_add, sp_sum (n + 2) n (by omega)]
    push_cast; ring

def pE (l : ℕ) := l * (l + 1)
def rv (m : ℕ) (i : Fin (pE m)) := pE m - (i.val + 1)
lemma wd_ex (m : ℕ) (i : Fin (pE m)) : ∃ l, rv m i < pE l := ⟨m, by have := i.isLt; unfold rv; omega⟩
noncomputable def wd (m : ℕ) (i : Fin (pE m)) := Nat.find (wd_ex m i)
lemma rv_lt (m : ℕ) (i : Fin (pE m)) : rv m i < pE (wd m i) := Nat.find_spec (wd_ex m i)
lemma wd_pos (m : ℕ) (i : Fin (pE m)) : 0 < wd m i := by
  by_contra! h; have ht := rv_lt m i; rw [show wd m i = 0 by omega] at ht; simp [pE] at ht
lemma wd_le (m : ℕ) (i : Fin (pE m)) : wd m i ≤ m := Nat.find_min' _ (by have := i.isLt; unfold rv; omega)
lemma wd_anti (m : ℕ) : Antitone (wd m) := fun i j hij ↦ Nat.find_min' _ <| by
  have : StrictAnti (rv m) := fun _ _ h ↦ by unfold rv; omega
  exact (this.antitone hij).trans_lt (rv_lt m i)
lemma pE_prev {l : ℕ} (hl : 0 < l) : pE (l - 1) + l = l ^ 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0); change q * (q + 1) + (q + 1) = (q + 1) ^ 2; ring
noncomputable def bCol (m : ℕ) (i : Fin (pE m)) : Fin 2 := if rv m i < wd m i ^ 2 then 0 else 1
def bBas (l : ℕ) (γ : Fin 2) := pE (l - 1) + γ.val * l

lemma bBd {m : ℕ} {i : Fin (pE m)} {γ : Fin 2} (hc : bCol m i = γ) :
    bBas (wd m i) γ ≤ rv m i ∧ rv m i < bBas (wd m i) γ + wd m i := by
  have hp := pE_prev (wd_pos m i)
  have hl : pE (wd m i - 1) ≤ rv m i := Nat.le_of_not_gt fun h ↦ by
    have := wd_pos m i; have : wd m i ≤ wd m i - 1 := Nat.find_min' (wd_ex m i) h; omega
  have hr := rv_lt m i; rw [show pE (wd m i) = wd m i ^ 2 + wd m i by unfold pE; ring] at hr
  unfold bCol at hc; split at hc
  · next h => subst γ; simpa [bBas, hp] using And.intro hl h
  · next h => subst γ; simpa [bBas, hp] using And.intro (Nat.le_of_not_gt h) hr

lemma smGap {m : ℕ} {i j : Fin (pE m)} {γ : Fin 2} (hi : bCol m i = γ) (hj : bCol m j = γ) (hw : wd m i = wd m j) :
    j.val - i.val < wd m i := by
  have h1 := bBd hi; have h2 := bBd hj; rw [← hw] at h2
  have := wd_pos m i; have := i.isLt; have := j.isLt; unfold rv at h1 h2; omega

lemma dfGap {m : ℕ} {i j : Fin (pE m)} {γ : Fin 2} (hi : bCol m i = γ) (hj : bCol m j = γ) (hw : wd m j < wd m i) :
    wd m i ≤ j.val - i.val := by
  have h1 := bBd hi; have h2 := bBd hj; have hp := wd_pos m i; have hp' := wd_pos m j
  have hw' : wd m j ≤ wd m i - 1 := by omega
  have hm : pE (wd m j) ≤ pE (wd m i - 1) := Nat.mul_le_mul hw' (by omega)
  have hsq : wd m j ^ 2 ≤ (wd m i - 1) ^ 2 := Nat.pow_le_pow_left hw' _
  have hpi := pE_prev hp; have hpj := pE_prev hp'
  have : pE (wd m i - 1) = (wd m i - 1) ^ 2 + (wd m i - 1) := by unfold pE; ring
  have : pE (wd m j) = wd m j ^ 2 + wd m j := by unfold pE; ring
  have := i.isLt; have := j.isLt
  fin_cases γ
  · simp only [bBas, zero_mul, add_zero] at h1 h2; rw [hpj] at h2; unfold rv at h1 h2; omega
  · simp only [bBas, one_mul, hpi, hpj] at h1 h2; unfold rv at h1 h2; omega

def wGap {m N : ℕ} (x : Fin (m + 1) → Fin N) (i : Fin m) := (x i.succ).val - (x i.castSucc).val

lemma wGap_anti {m N : ℕ} {x : Fin (m + 1) → Fin N} (hx : Erdos781.IsDescendingWave fun i ↦ (x i : ℕ)) :
    Antitone (wGap x) := by
  cases m with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m =>
    refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
    have hw := hx.2 i.castSucc.castSucc i.succ.castSucc i.succ.succ rfl rfl
    change (x i.castSucc.castSucc).val + (x i.succ.succ).val ≤ 2 * (x i.succ.castSucc).val at hw
    simp only [wGap, Fin.succ_castSucc]; omega

lemma repW {m : ℕ} {x : Fin (m + 1) → Fin (pE m)} (hx : Erdos781.IsDescendingWave fun i ↦ (x i : ℕ))
    {γ : Fin 2} (hc : ∀ i, bCol m (x i) = γ) {i j : Fin (m + 1)} (hij : i < j) (hw : wd m (x i) = wd m (x j)) :
    wd m (x i) = wd m (x (Fin.last m)) := by
  have han : Antitone fun i ↦ wd m (x i) := fun _ _ h ↦ wd_anti m (hx.1.monotone h)
  have hi := i.isLt; have hj := j.isLt; have : i.val < j.val := hij
  let iG : Fin m := ⟨i, by omega⟩
  have hsm : wd m (x iG.castSucc) = wd m (x iG.succ) := by
    have h1 := han (by change iG.val ≤ iG.val + 1; omega : iG.castSucc ≤ iG.succ)
    have h2 := han (by change i.val + 1 ≤ j.val; omega : iG.succ ≤ j)
    change wd m (x iG.succ) ≤ wd m (x iG.castSucc) at h1; change wd m (x j) ≤ wd m (x iG.succ) at h2
    have hq : iG.castSucc = i := Fin.ext rfl; rw [hq] at h1 ⊢; omega
  have hsm' : wGap x iG < wd m (x i) := smGap (hc _) (hc _) hsm
  have hgs := wGap_anti hx
  have hall (n : ℕ) (hin : i.val ≤ n) (hn : n < m + 1) : wd m (x ⟨n, hn⟩) = wd m (x i) := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hin ih =>
      let g : Fin m := ⟨n, by omega⟩
      have hnow : wd m (x g.castSucc) = wd m (x i) := ih (by omega)
      have hnx : wd m (x g.succ) ≤ wd m (x g.castSucc) := han (by change n ≤ n + 1; omega : g.castSucc ≤ g.succ)
      have hg := hgs (show iG ≤ g from hin)
      change wd m (x g.succ) = wd m (x i)
      by_contra! hne
      have hjmp : wd m (x g.castSucc) ≤ wGap x g := dfGap (hc _) (hc _) (by omega : wd m (x g.succ) < wd m (x g.castSucc))
      omega
  exact (hall m (by omega) (by omega)).symm

lemma loAux (m : ℕ) :
    ∃ c : Fin (pE m) → Fin 2, ¬ ∃ x : Fin (m + 1) → Fin (pE m),
      Erdos781.IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ := by
  refine ⟨bCol m, ?_⟩; rintro ⟨x, hx, γ, hc⟩
  let l := wd m (x (Fin.last m))
  have han : Antitone fun i ↦ wd m (x i) := fun _ _ h ↦ wd_anti m (hx.1.monotone h)
  have hl i : l ≤ wd m (x i) := han (Fin.le_last i)
  have hℓ := wd_pos m (x (Fin.last m))
  let cd (i : Fin (m + 1)) : Fin m :=
    if h : wd m (x i) = l then ⟨m - l + (rv m (x i) - bBas l γ), by have := (bBd (hc i)).2; rw [h] at this; have := wd_le m (x i); omega⟩
    else ⟨m - wd m (x i), Nat.sub_lt (hℓ.trans_le (wd_le _ _)) (wd_pos _ _)⟩
  have hcd : Function.Injective cd := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; have := hl i; have := hl j; have := wd_le m (x i); have := wd_le m (x j)
    by_cases hi : wd m (x i) = l <;> by_cases hj : wd m (x j) = l
    · simp only [cd, dif_pos hi, dif_pos hj] at hval
      have h1 := (bBd (hc i)).1; have h2 := (bBd (hc j)).1; rw [hi] at h1; rw [hj] at h2
      have hrv : rv m (x i) = rv m (x j) := by omega
      have hrva : StrictAnti (rv m) := fun a b h ↦ by unfold rv; change pE m - (b.val + 1) < pE m - (a.val + 1); omega
      exact hx.1.injective (congrArg Fin.val (hrva.injective hrv))
    · simp only [cd, dif_pos hi, dif_neg hj] at hval; omega
    · simp only [cd, dif_neg hi, dif_pos hj] at hval; omega
    · simp only [cd, dif_neg hi, dif_neg hj] at hval
      rcases lt_trichotomy i j with h | h | h
      · exact (hi (repW hx hc h (by omega))).elim
      · exact h
      · exact (hj (repW hx hc h (by omega))).elim
  have hcard := Fintype.card_le_of_injective cd hcd
  simp only [Fintype.card_fin] at hcard
  omega

theorem frcLay (k B : ℕ) (w : ℕ → ℕ) (hB : 0 < B) (hmn : Antitone w) (hw0 : w 0 = k) (hwl : w (B - 1) = 1)
    (hskip : ∀ j < B, 0 < k - w j → (k - w j) * (k - w j - 1) + 1 ≤ j) : Frc k (bS w B) := fun col ↦ by
  let N := bS w B; let C (a : ℕ) : Fin 2 := if ha : a < N then col ⟨a, ha⟩ else 0
  let Mn (j : ℕ) := ∃ γ : Fin 2, ∀ a, bS w j ≤ a → a < bS w (j + 1) → C a = γ
  have hLst : Mn (B - 1) := ⟨C (bS w (B - 1)), fun a ha hb ↦ by rw [bS_succ, hwl] at hb; rw [show a = bS w (B - 1) by omega]⟩
  let hex : ∃ j, j < B ∧ Mn j := ⟨B - 1, by omega, hLst⟩
  let t := Nat.find hex; have ht := Nat.find_spec hex; obtain ⟨γ, hγ⟩ := ht.2
  let b := bS w t; let s := k - w t
  have hwk : w t ≤ k := hw0 ▸ hmn (Nat.zero_le t)
  have hsk : s ≤ k := by dsimp [s]; omega
  have hsl : k - s = w t := by dsimp [s]; omega
  have hend : b + (k - s) = bS w (t + 1) := by rw [bS_succ, hsl]
  have hPrv (i : Fin t) : ∃ a, (bS w i ≤ a ∧ a < bS w ((i : ℕ) + 1)) ∧ C a = γ := by
    by_contra h
    refine Nat.find_min hex i.isLt ⟨i.isLt.trans ht.1, ⟨1 - (γ : ℕ), by omega⟩, fun a ha hb ↦ Fin.ext ?_⟩
    have hne : (C a : ℕ) ≠ (γ : ℕ) := fun he ↦ h ⟨a, ⟨ha, hb⟩, Fin.ext he⟩
    change (C a : ℕ) = 1 - (γ : ℕ); omega
  have hPre : ∃ x : Fin s → ℕ, Erdos781.IsDescendingWave x ∧ (∀ i, x i < b) ∧
      (∀ i j : Fin s, (i : ℕ) + 1 = j → (j : ℕ) + 1 = s → x i + b ≤ 2 * x j) ∧ ∀ i, C (x i) = γ := by
    rcases Nat.eq_zero_or_pos s with hz | hp
    · rw [hz]; exact ⟨Fin.elim0, ⟨fun {i} ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · choose u hm hpt using hPrv
      obtain ⟨e, he, hgp, hlst⟩ := smpW w hmn hp (hskip t ht.1 hp) u hm
      refine ⟨u ∘ e, he, fun i ↦ (hm (e i)).2.trans_le (bS_mono w (by have := (e i).isLt; omega)), fun i j hij hj ↦ ?_, fun i ↦ hpt (e i)⟩
      have hlt : i < j := by change (i : ℕ) < j; omega
      have hgp' := hgp i j hlt
      have hlw := (hm (e j)).1; rw [hlst j hj] at hlw
      have htpos : 0 < t := Nat.zero_lt_of_lt (e j).isLt
      have hb' : b = bS w (t - 1) + w (t - 1) := by
        have htEq : t - 1 + 1 = t := by omega
        simpa only [htEq] using bS_succ w (t - 1)
      dsimp only [Function.comp_apply]
      omega
  obtain ⟨x, hx, hxb, hjn, hxγ⟩ := hPre
  obtain ⟨y, hy, hyB, hyC⟩ := appC hsk x hx hxb hjn C γ hxγ fun a ha hb ↦ hγ a ha (hend ▸ hb)
  have hyN (i : Fin k) : y i < N := (hyB i).trans_le (by change b + (k - s) ≤ bS w B; rw [hend]; exact bS_mono w (by omega))
  exact ⟨fun i ↦ ⟨y i, hyN i⟩, hy, γ, fun i ↦ by simpa only [C, dif_pos (hyN i)] using hyC i⟩

end E781

theorem OMA.solution : type_of% @Erdos781.erdos_781.variants.brown_erdos_freedman := by
  intro k hk
  by_cases hk1 : k = 1
  · subst k
    have hm1 : sInf {n | E781.Frc 1 n} ∈ {n | E781.Frc 1 n} := Nat.sInf_mem ⟨1, E781.frc1⟩
    have hf1 : E781.Frc 1 (Erdos781.f 1) := hm1
    have h1 : 1 ≤ Erdos781.f 1 := by obtain ⟨x, _⟩ := hf1 (fun _ ↦ 0); have := (x 0).isLt; omega
    have hu : Erdos781.f 1 ≤ 1 := Nat.sInf_le (s := {n | E781.Frc 1 n}) E781.frc1
    constructor
    · simpa using h1
    · norm_num; omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨B, w, hw, hB, hw0, hwl, hsk, hsum⟩ := E781.exLay k hk2
  have hfc := E781.frcLay k B w hB hw hw0 hwl hsk
  have htot : (E781.bS w B : ℚ) ≤ ((k : ℚ) ^ 3 - 4 * k + 9) / 3 := by simpa only [E781.bS, Nat.cast_sum] using hsum
  refine ⟨?_, (Nat.cast_le.mpr (Nat.sInf_le (s := {n | E781.Frc k n}) hfc)).trans htot⟩
  by_contra! hbad
  have hle : Erdos781.f k ≤ k ^ 2 - k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have he : (m + 1) ^ 2 - (m + 1) = E781.pE m := Nat.sub_eq_of_eq_add (by unfold E781.pE; ring)
  rw [he] at hle
  obtain ⟨c, hc⟩ := E781.loAux m
  have hmm : sInf {n | E781.Frc (m + 1) n} ∈ {n | E781.Frc (m + 1) n} := Nat.sInf_mem ⟨E781.bS w B, hfc⟩
  have hfm : E781.Frc (m + 1) (Erdos781.f (m + 1)) := hmm
  exact hc (E781.frcM hle hfm c)
