import OMAStatements.S_mo_265370
import Mathlib

namespace OMA.P_mo_265370

open OMA.S_mo_265370

lemma two_pow_add (k x : ℕ) (h : x < 2 ^ k) : 2 ^ k + x = 2 ^ k ^^^ x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i k with h1 | h1 | h1
  · rw [Nat.testBit_two_pow_add_gt h1]; simp [h1.ne']
  · subst h1; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]; simp
  · have h2 : 2 ^ k + x < 2 ^ i := by
      have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h1
      rw [pow_succ] at this; omega
    have h3 : x < 2 ^ i := by omega
    rw [Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]; simp [h1.ne]

lemma I2 (p x y : ℕ) : (p ^^^ x) ^^^ (p ^^^ y) = x ^^^ y := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases p.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma I3 (a v : ℕ) : a ^^^ (v ^^^ a) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases v.testBit i <;> rfl

lemma I4 (p x y : ℕ) : (p ^^^ x) ^^^ (y ^^^ x) = p ^^^ y := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases p.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma I5 (v u : ℕ) : (v ^^^ u) ^^^ u = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases u.testBit i <;> cases v.testBit i <;> rfl

lemma I7 (x a y : ℕ) : x ^^^ (a ^^^ y) = a ^^^ (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma I8 (a x y : ℕ) : (a ^^^ x) ^^^ y = a ^^^ (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma split (k x : ℕ) (h : x < 2 ^ (k + 1)) :
    x < 2 ^ k ∨ ∃ x', x' < 2 ^ k ∧ x = 2 ^ k + x' := by
  rw [pow_succ] at h
  by_cases hx : x < 2 ^ k
  · exact Or.inl hx
  · exact Or.inr ⟨x - 2 ^ k, by omega, by omega⟩

lemma mex_not_mem (s : Finset ℕ) : mex s ∉ s := by
  unfold mex
  exact Nat.find_spec (Infinite.exists_notMem_finset s)

lemma mem_of_lt_mex (s : Finset ℕ) (v : ℕ) (h : v < mex s) : v ∈ s := by
  unfold mex at h
  have := Nat.find_min (Infinite.exists_notMem_finset s) h
  exact not_not.1 this

lemma xv_lt (a : ℕ) (tail : List ℕ) (x : ℕ) (h : x < 2 ^ tail.length) :
    xorValue (a :: tail) x = xorValue tail x := by
  simp [xorValue, h]

lemma xv_ge (a : ℕ) (tail : List ℕ) (x' : ℕ) :
    xorValue (a :: tail) (2 ^ tail.length + x') = a ^^^ xorValue tail x' := by
  simp [xorValue]

lemma xv_xor (L : List ℕ) : ∀ x y, x < 2 ^ L.length → y < 2 ^ L.length →
    xorValue L (x ^^^ y) = xorValue L x ^^^ xorValue L y := by
  induction L with
  | nil => intro x y _ _; simp [xorValue]
  | cons a tail ih =>
    intro x y hx hy
    rw [List.length_cons] at hx hy
    rcases split _ x hx with hx | ⟨x', hx', rfl⟩ <;> rcases split _ y hy with hy | ⟨y', hy', rfl⟩
    · rw [xv_lt _ _ _ (Nat.xor_lt_two_pow hx hy), xv_lt _ _ _ hx, xv_lt _ _ _ hy, ih x y hx hy]
    · have e : x ^^^ (2 ^ tail.length + y') = 2 ^ tail.length + (x ^^^ y') := by
        rw [two_pow_add _ _ hy', two_pow_add _ _ (Nat.xor_lt_two_pow hx hy'), I7]
      rw [e, xv_ge, xv_ge, xv_lt _ _ _ hx, ih x y' hx hy', I7]
    · have e : (2 ^ tail.length + x') ^^^ y = 2 ^ tail.length + (x' ^^^ y) := by
        rw [two_pow_add _ _ hx', two_pow_add _ _ (Nat.xor_lt_two_pow hx' hy), I8]
      rw [e, xv_ge, xv_ge, xv_lt _ _ _ hy, ih x' y hx' hy, I8]
    · have e : (2 ^ tail.length + x') ^^^ (2 ^ tail.length + y') = x' ^^^ y' := by
        rw [two_pow_add _ _ hx', two_pow_add _ _ hy', I2]
      rw [e, xv_ge, xv_ge, xv_lt _ _ _ (Nat.xor_lt_two_pow hx' hy'), ih x' y' hx' hy', I2]

lemma labels_length (n r : ℕ) : ∀ k, (labels n r k).length = k := by
  intro k
  induction k with
  | zero => simp [labels]
  | succ k ih => simp [labels, ih]

/-- The label of square `k`. -/
def lab (n r k : ℕ) : ℕ :=
  mex (((Finset.range (2 ^ k)).filter (fun y => allowed n r (2 ^ k ^^^ y))).image
    (xorValue (labels n r k)))

lemma labels_succ (n r k : ℕ) : labels n r (k + 1) = lab n r k :: labels n r k := rfl

lemma g_succ_lt (n r k x : ℕ) (h : x < 2 ^ k) :
    xorValue (labels n r (k + 1)) x = xorValue (labels n r k) x := by
  rw [labels_succ]
  exact xv_lt _ _ _ (by rw [labels_length]; exact h)

lemma g_succ_ge (n r k x' : ℕ) :
    xorValue (labels n r (k + 1)) (2 ^ k + x') = lab n r k ^^^ xorValue (labels n r k) x' := by
  have := xv_ge (lab n r k) (labels n r k) x'
  rw [labels_length] at this
  rw [labels_succ]
  exact this

lemma g_xor (n r k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    xorValue (labels n r k) (x ^^^ y)
      = xorValue (labels n r k) x ^^^ xorValue (labels n r k) y := by
  apply xv_xor
  · rw [labels_length]; exact hx
  · rw [labels_length]; exact hy

lemma g_ne_zero (n r : ℕ) : ∀ k m, m < 2 ^ k → m ≠ 0 → allowed n r m = true →
    xorValue (labels n r k) m ≠ 0 := by
  intro k
  induction k with
  | zero => intro m hm hm0; simp at hm; exact absurd hm hm0
  | succ k ih =>
    intro m hm hm0 hal
    rcases split _ m hm with hm | ⟨y, hy, rfl⟩
    · rw [g_succ_lt _ _ _ _ hm]; exact ih m hm hm0 hal
    · rw [g_succ_ge]
      intro h0
      rw [Nat.xor_eq_zero_iff] at h0
      apply mex_not_mem (((Finset.range (2 ^ k)).filter
        (fun y => allowed n r (2 ^ k ^^^ y))).image (xorValue (labels n r k)))
      rw [two_pow_add _ _ hy] at hal
      have : lab n r k = mex (((Finset.range (2 ^ k)).filter
        (fun y => allowed n r (2 ^ k ^^^ y))).image (xorValue (labels n r k))) := rfl
      rw [← this, h0]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, hal⟩)

lemma g_reach (n r : ℕ) : ∀ k x, x < 2 ^ k → ∀ v, v < xorValue (labels n r k) x →
    ∃ y, y < x ∧ allowed n r (x ^^^ y) = true ∧ xorValue (labels n r k) y = v := by
  intro k
  induction k with
  | zero =>
    intro x hx v hv
    simp [labels, xorValue] at hv
  | succ k ih =>
    intro x hx v hv
    rcases split _ x hx with hx | ⟨x', hx', rfl⟩
    · rw [g_succ_lt _ _ _ _ hx] at hv
      obtain ⟨y, hy, hal, hg⟩ := ih x hx v hv
      exact ⟨y, hy, hal, by rw [g_succ_lt _ _ _ _ (lt_trans hy hx)]; exact hg⟩
    · rw [g_succ_ge] at hv
      rcases Nat.lt_xor_cases hv with h | h
      · -- v ^^^ g x' < lab
        have hmem := mem_of_lt_mex _ _ h
        rw [Finset.mem_image] at hmem
        obtain ⟨y', hy', hgy⟩ := hmem
        rw [Finset.mem_filter, Finset.mem_range] at hy'
        have hlt : y' ^^^ x' < 2 ^ k := Nat.xor_lt_two_pow hy'.1 hx'
        refine ⟨y' ^^^ x', by omega, ?_, ?_⟩
        · rw [two_pow_add _ _ hx', I4]; exact hy'.2
        · rw [g_succ_lt _ _ _ _ hlt, g_xor _ _ _ _ _ hy'.1 hx', hgy, I5]
      · -- v ^^^ lab < g x'
        obtain ⟨y', hy', hal, hg⟩ := ih x' hx' _ h
        have hy2 : y' < 2 ^ k := lt_trans hy' hx'
        refine ⟨2 ^ k + y', by omega, ?_, ?_⟩
        · rw [two_pow_add _ _ hx', two_pow_add _ _ hy2, I2]; exact hal
        · rw [g_succ_ge, hg, I3]

lemma allowed_iff (n r mask : ℕ) : allowed n r mask = true ↔ (board n mask).rank ≤ r := by
  unfold allowed
  rw [decide_eq_true_iff]
  have h : (Finset.univ.image (board n mask).mulVec).card = 2 ^ (board n mask).rank := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have e : Set.range (board n mask).mulVec
        = (LinearMap.range (board n mask).mulVecLin : Set (Fin n → ZMod 2)) := by
      ext v; simp
    rw [e, ← Nat.card_coe_set_eq]
    have := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := LinearMap.range (board n mask).mulVecLin)
    rw [Matrix.rank]
    simpa using this
  rw [h]
  exact Nat.pow_le_pow_iff_right (by norm_num)

end OMA.P_mo_265370

open OMA.S_mo_265370 OMA.P_mo_265370 in
theorem OMA.solution : type_of% @OMA.S_mo_265370.main := by
  intro n r _ x hx
  constructor
  · intro y hy hrank heq
    have hy2 : y < 2 ^ (n * n) := lt_trans hy hx
    have h1 := g_xor n r (n * n) x y hx hy2
    rw [heq, Nat.xor_self] at h1
    refine g_ne_zero n r (n * n) (x ^^^ y) (Nat.xor_lt_two_pow hx hy2) ?_
      ((allowed_iff _ _ _).2 hrank) h1
    intro h0
    rw [Nat.xor_eq_zero_iff] at h0
    omega
  · intro v hv
    obtain ⟨y, hy, hal, hg⟩ := g_reach n r (n * n) x hx v hv
    exact ⟨y, hy, (allowed_iff _ _ _).1 hal, hg⟩
