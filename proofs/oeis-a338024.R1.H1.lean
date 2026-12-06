import OMAReductions.R_oeis_a338024_R1

namespace OMA.P338024
open OMA.S_oeis_a338024

def build (A : ℕ → Fin 4 → Bool) : ℕ → ℕ
  | 0 => 1
  | j+1 => (if A j 0 then build A j <<< (0 * 4 ^ j) else 0) ||| (if A j 1 then build A j <<< (1 * 4 ^ j) else 0)
      ||| (if A j 2 then build A j <<< (2 * 4 ^ j) else 0) ||| (if A j 3 then build A j <<< (3 * 4 ^ j) else 0)

def allowed (k : ℕ) (p : Fin 4) (i : ℕ) (q : Fin 4) : Bool :=
  if i < k then (q ≠ p && q ≠ p + 1) else if i = k then q = p else true

def stepK (n X k : ℕ) : ℕ :=
  ((X &&& (build (allowed k 0) n ||| build (allowed k 1) n ||| build (allowed k 2) n)) <<< 4 ^ k)
  ||| ((X &&& build (allowed k 3) n) >>> (3 * 4 ^ k))

def nxt (n X : ℕ) : ℕ → ℕ
  | 0 => X
  | k+1 => nxt n X k ||| stepK n X k

def R (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => nxt n (R n m) n

def code {n : ℕ} (s : Fin n → Fin 4) : ℕ := ∑ i : Fin n, (s i : ℕ) * 4 ^ (i : ℕ)

theorem code_castSucc {j : ℕ} (s : Fin (j+1) → Fin 4) :
    code s = code (Fin.init s) + (s (Fin.last j) : ℕ) * 4 ^ j := by
  simp [code, Fin.sum_univ_castSucc, Fin.init]

theorem build_spec (A : ℕ → Fin 4 → Bool) : ∀ (j : ℕ) (s : Fin j → Fin 4),
    (∀ i : Fin j, A i (s i) = true) → (build A j).testBit (code s) = true := by
  intro j
  induction j with
  | zero => intro s _; simp [build, code]
  | succ j ih =>
    intro s hs
    have h1 := ih (Fin.init s) (fun i => hs i.castSucc)
    have hl := hs (Fin.last j)
    simp only [Fin.val_last] at hl
    rw [code_castSucc]
    have key : ∀ d : ℕ, (build A j <<< (d * 4 ^ j)).testBit (code (Fin.init s) + d * 4 ^ j) = true := by
      intro d; rw [Nat.testBit_shiftLeft]; simp [h1]
    generalize s (Fin.last j) = v at hl ⊢
    fin_cases v <;> simp_all [build]

theorem code_update {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) (v : Fin 4) :
    code (Function.update s k v) + (s k : ℕ) * 4 ^ (k : ℕ) = code s + (v : ℕ) * 4 ^ (k : ℕ) := by
  unfold code
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have : ∑ i ∈ Finset.univ.erase k, ((Function.update s k v i : Fin 4) : ℕ) * 4 ^ (i : ℕ)
      = ∑ i ∈ Finset.univ.erase k, (s i : ℕ) * 4 ^ (i : ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

theorem legal_allowed {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) (h : Legal s k) (i : Fin n) :
    allowed k (s k) i (s i) = true := by
  unfold allowed
  by_cases hik : (i : ℕ) < k
  · have := h i (Fin.lt_def.mpr hik)
    simp [hik, this.1, this.2]
  · by_cases hik' : (i : ℕ) = k
    · have : i = k := Fin.ext hik'
      subst this; simp
    · simp [hik, hik']

theorem stepK_spec {n X : ℕ} (s : Fin n → Fin 4) (k : Fin n) (hX : X.testBit (code s) = true)
    (h : Legal s k) : (stepK n X k).testBit (code (Function.update s k (s k + 1))) = true := by
  have hM := build_spec (allowed k (s k)) n s (legal_allowed s k h)
  have hcu := code_update s k (s k + 1)
  generalize code (Function.update s k (s k + 1)) = ct at hcu ⊢
  generalize code s = c at hX hM hcu
  generalize s k = v at hM hcu
  fin_cases v
  all_goals
    simp only [stepK, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp_all
  all_goals first
    | (have e : ct = c + 4 ^ (k : ℕ) := by omega
       subst e; simp_all)
    | (have e : c = 3 * 4 ^ (k : ℕ) + ct := by omega
       subst e; simp_all)

theorem nxt_mono {n X c : ℕ} (h : X.testBit c = true) : ∀ K, (nxt n X K).testBit c = true
  | 0 => h
  | K+1 => by simp [nxt, nxt_mono h K]

theorem nxt_step {n X c k : ℕ} (h : (stepK n X k).testBit c = true) :
    ∀ K, k < K → (nxt n X K).testBit c = true
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | K+1, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · simp [nxt, nxt_step h K hk]
    · subst hk; simp [nxt, h]

theorem step_sound {n X : ℕ} {s t : Fin n → Fin 4} (hX : X.testBit (code s) = true)
    (h : Step s t) : (nxt n X n).testBit (code t) = true := by
  obtain ⟨k, hk, rfl⟩ := h
  exact nxt_step (stepK_spec s k hX hk) n k.isLt

theorem R_mono {n c m : ℕ} (h : (R n m).testBit c = true) : ∀ m', m ≤ m' → (R n m').testBit c = true := by
  intro m' hm
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ m' _ ih => exact nxt_mono ih n

theorem reach {n m : ℕ} (h : Solvable n m) : (R n m).testBit (code (fun _ : Fin n => (1 : Fin 4))) = true := by
  obtain ⟨f, h0, hl, hs⟩ := h
  have key : ∀ i : ℕ, (hi : i < m + 1) → (R n i).testBit (code (f ⟨i, hi⟩)) = true := by
    intro i
    induction i with
    | zero => intro hi; have : f ⟨0, hi⟩ = fun _ => 0 := h0; simp [h0, code, R]
    | succ i ih =>
      intro hi
      exact step_sound (ih (by omega)) (hs ⟨i, by omega⟩)
  have := key m (by omega)
  rwa [show (⟨m, _⟩ : Fin (m+1)) = Fin.last m from rfl, hl] at this

theorem a_eq (n v : ℕ) (hv : Solvable n (v + 1))
    (hlow : (R n v).testBit (code (fun _ : Fin n => (1 : Fin 4))) = false) : a n = v + 1 := by
  have hne : ({m : ℕ | Solvable n m}).Nonempty := ⟨_, hv⟩
  have hm : Solvable n (a n) := Nat.sInf_mem hne
  have hle : a n ≤ v + 1 := Nat.sInf_le hv
  by_contra hne'
  have := R_mono (reach hm) v (by omega)
  rw [hlow] at this
  exact Bool.false_ne_true this

def path {n : ℕ} (L : List (Fin n)) (d : Fin n) : ℕ → (Fin n → Fin 4)
  | 0 => fun _ => 0
  | i+1 => Function.update (path L d i) (L.getD i d) (path L d i (L.getD i d) + 1)

theorem solv_of_path {n m : ℕ} (L : List (Fin n)) (d : Fin n)
    (hleg : ∀ i : Fin m, ∀ j : Fin n, j < L.getD i d →
      path L d i j ≠ path L d i (L.getD i d) ∧ path L d i j ≠ path L d i (L.getD i d) + 1)
    (hend : path L d m = fun _ => 1) : Solvable n m :=
  ⟨fun i => path L d i, rfl, hend, fun i => ⟨L.getD i d, hleg i, rfl⟩⟩

theorem a1 : a 1 = 1 := by
  apply a_eq 1 0
  · apply solv_of_path ([0] : List (Fin 1)) 0 <;> decide +kernel
  · decide +kernel

theorem a2 : a 2 = 6 := by
  apply a_eq 2 5
  · apply solv_of_path ([0,0,0,1,0,0] : List (Fin 2)) 0 <;> decide +kernel
  · decide +kernel

theorem a3 : a 3 = 15 := by
  apply a_eq 3 14
  · apply solv_of_path ([0,0,0,1,0,1,0,1,0,2,1,0,1,0,0] : List (Fin 3)) 0 <;> decide +kernel
  · decide +kernel

theorem a4 : a 4 = 28 := by
  apply a_eq 4 27
  · apply solv_of_path ([0,0,0,1,1,2,0,1,2,0,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0] : List (Fin 4)) 0 <;> decide +kernel
  · decide +kernel

theorem a5 : a 5 = 57 := by
  apply a_eq 5 56
  · apply solv_of_path ([0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,0,0,2,3,0,0,1,2,0,1,2,0,0,4,1,0,1,0,0,3,2,0,0,1,3,0,0,2,1,0,2,1,0,1,0,0] : List (Fin 5)) 0 <;> decide +kernel
  · decide +kernel

theorem a6 : a 6 = 98 := by
  apply a_eq 6 97
  · apply solv_of_path ([0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,1,4,0,0,2,1,1,3,0,0,4,1,1,2,0,0,3,1,0,1,0,0,4,2,0,2,0,0,1,1,3,0,1,3,0,0,5,1,1,2,0,1,2,0,0,4,1,1,3,0,0,2,1,1,4,0,0,3,1,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0] : List (Fin 6)) 0 <;> decide +kernel
  · decide +kernel

theorem a7 : a 7 = 179 := by
  apply a_eq 7 178
  · apply solv_of_path ([0,0,0,1,0,1,0,1,0,0,2,2,3,0,0,1,2,0,0,3,1,1,4,0,0,2,1,0,2,1,0,0,3,2,0,2,0,0,4,1,0,1,0,0,5,2,0,2,0,0,3,1,0,1,0,0,4,2,0,2,0,0,5,1,0,1,0,0,3,2,0,2,0,0,4,1,0,1,0,0,5,2,0,2,0,0,3,1,1,4,0,0,2,1,1,3,0,0,4,1,1,2,0,1,2,0,0,6,1,1,3,0,0,2,1,0,0,3,2,0,2,0,0,5,1,0,1,0,0,4,2,0,2,0,0,3,1,0,1,0,0,5,2,0,2,0,0,4,1,1,3,0,0,2,1,1,4,0,0,3,1,0,3,1,0,1,0,2,1,0,2,1,0,2,1,0,1,0,0] : List (Fin 7)) 0 <;> decide +kernel
  · decide +kernel

theorem a0 : a 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨fun _ _ => 0, rfl, funext fun i => i.elim0, fun i => i.elim0⟩

end OMA.P338024

theorem OMA.solution : OMA.R_oeis_a338024_R1.H1 := by
  intro n hn
  interval_cases n <;> simp [OMA.P338024.a0, OMA.P338024.a1, OMA.P338024.a2, OMA.P338024.a3,
    OMA.P338024.a4, OMA.P338024.a5, OMA.P338024.a6, OMA.P338024.a7]

