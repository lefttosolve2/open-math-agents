import OMAStatements.S_mo_364303
import Mathlib

namespace Mo364303Part1

open scoped BigOperators Matrix

/-! ## Section 1: Complete classification of connected acyclic quivers with `B² = -P_σ` -/

section MatrixClassification

variable {V : Type} [Fintype V] [DecidableEq V]

private def permMat (σ : Equiv.Perm V) : Matrix V V ℤ :=
  Matrix.of fun i j => if j = σ i then 1 else 0

private def isSource (E : Matrix V V ℤ) (s : V) : Prop :=
  ∀ m : V, E s m = 0

private def isSink (E : Matrix V V ℤ) (t : V) : Prop :=
  ∀ m : V, E m t = 0

structure AcycQuiverMat (E C : Matrix V V ℤ) : Prop where
  E_nonneg : ∀ i j, 0 ≤ E i j
  C_nonneg : ∀ i j, 0 ≤ C i j
  E_diag : ∀ i, E i i = 0
  C_diag : ∀ i, C i i = 1
  C_eq_right : C = 1 + C * E
  C_eq_left : C = 1 + E * C
  acyc : ∀ i j, 0 < C i j → 0 < C j i → i = j
  conn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < E b a ∨ 0 < E a b) i j

lemma AcycQuiverMat.transpose {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) :
    AcycQuiverMat Eᵀ Cᵀ where
  E_nonneg i j := h.E_nonneg j i
  C_nonneg i j := h.C_nonneg j i
  E_diag i := h.E_diag i
  C_diag i := h.C_diag i
  C_eq_right := by
    have := congrArg Matrix.transpose h.C_eq_left
    simpa [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul] using this
  C_eq_left := by
    have := congrArg Matrix.transpose h.C_eq_right
    simpa [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul] using this
  acyc i j hij hji := h.acyc i j hji hij
  conn i j := by
    induction h.conn i j with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail hab.symm

lemma AcycQuiverMat.sub_mul_C {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) :
    (1 - E) * C = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact h.C_eq_left

lemma AcycQuiverMat.C_mul_sub {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) :
    C * (1 - E) = 1 := by
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  exact h.C_eq_right

lemma AcycQuiverMat.E_le_C {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) (i j : V) :
    E i j ≤ C i j := by
  have h1 := congrFun (congrFun h.C_eq_right i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at h1
  rw [h1]
  have hsum : E i j ≤ ∑ r : V, C i r * E r j := by
    have hmem : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
    calc E i j = C i i * E i j := by rw [h.C_diag, one_mul]
      _ ≤ ∑ r : V, C i r * E r j :=
        Finset.single_le_sum (fun r _ => mul_nonneg (h.C_nonneg i r) (h.E_nonneg r j)) hmem
  by_cases hij : i = j
  · subst hij; simp only [if_true]; linarith
  · simp only [hij, if_false, zero_add]; exact hsum

lemma AcycQuiverMat.C_trans {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) {a b c : V}
    (h1 : 0 < C c b) (h2 : 0 < C b a) : 0 < C c a := by
  by_cases hcb : c = b
  · subst hcb; exact h2
  · have heq := congrFun (congrFun h.C_eq_left c) b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, hcb, if_false, zero_add] at heq
    rw [heq] at h1
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h1)
    have hEr : 0 < E c r := by
      by_contra hle; push Not at hle
      have : E c r = 0 := le_antisymm hle (h.E_nonneg c r)
      simp [this] at hr
    have hCr : 0 < C r b := by
      by_contra hle; push Not at hle
      have : C r b = 0 := le_antisymm hle (h.C_nonneg r b)
      simp [this] at hr
    -- Use C * C ≥ C: in fact C c a ≥ E c r * C r a; by induction on card {x | 0 < C x b}
    have hsub : Finset.univ.filter (fun x => 0 < C c x) ⊂
        Finset.univ.filter (fun x => 0 < C r x) ∨ True := Or.inr trivial
    -- Simpler: use C_eq_left repeatedly? Actually let's prove C_mul_pos below!
    clear hsub
    have hmul : ∀ n : ℕ, ∀ x y z : V,
        (Finset.univ.filter (fun w => 0 < C x w)).card = n →
        0 < C x y → 0 < C y z → 0 < C x z := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro x y z hcard hxy hyz
        by_cases hxy' : x = y
        · subst hxy'; exact hyz
        · have hx := congrFun (congrFun h.C_eq_left x) y
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, hxy', if_false,
            zero_add] at hx
          rw [hx] at hxy
          obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hxy)
          have hExu : 0 < E x u := lt_of_le_of_ne (h.E_nonneg x u)
            (fun h0 => hu (by simp [← h0]))
          have hCuy : 0 < C u y := lt_of_le_of_ne (h.C_nonneg u y)
            (fun h0 => hu (by simp [← h0]))
          have hlt : (Finset.univ.filter (fun w => 0 < C u w)).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨x, by simp [h.C_diag], ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              by_contra hCux; push Not at hCux
              have hxu : x = u := h.acyc x u (lt_of_lt_of_le hExu (h.E_le_C x u)) hCux
              subst hxu; linarith [h.E_diag x]
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              have hxw := congrFun (congrFun h.C_eq_left x) w
              simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at hxw
              rw [hxw]
              have h1' : 0 ≤ (if x = w then (1 : ℤ) else 0) := by split_ifs <;> norm_num
              have h2' : E x u * C u w ≤ ∑ t : V, E x t * C t w :=
                Finset.single_le_sum (fun t _ => mul_nonneg (h.E_nonneg x t) (h.C_nonneg t w))
                  (Finset.mem_univ u)
              have h3' : 0 < E x u * C u w := mul_pos hExu hw
              linarith
          have hCuz : 0 < C u z := ih _ hlt u y z rfl hCuy hyz
          have hxz := congrFun (congrFun h.C_eq_left x) z
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at hxz
          rw [hxz]
          have h1' : 0 ≤ (if x = z then (1 : ℤ) else 0) := by split_ifs <;> norm_num
          have h2' : E x u * C u z ≤ ∑ t : V, E x t * C t z :=
            Finset.single_le_sum (fun t _ => mul_nonneg (h.E_nonneg x t) (h.C_nonneg t z))
              (Finset.mem_univ u)
          have h3' : 0 < E x u * C u z := mul_pos hExu hCuz
          linarith
    exact hmul _ c b a rfl (by rw [heq]; exact h1) h2

lemma AcycQuiverMat.C_source {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) {s : V}
    (hs : isSource E s) (m : V) : C s m = if s = m then 1 else 0 := by
  have heq := congrFun (congrFun h.C_eq_left s) m
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at heq
  rw [heq]
  have : (∑ r : V, E s r * C r m) = 0 :=
    Finset.sum_eq_zero fun r _ => by simp [hs r]
  omega

lemma AcycQuiverMat.exists_source_le {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) (v : V) :
    ∃ s : V, isSource E s ∧ 0 < C v s := by
  suffices ∀ n : ℕ, ∀ x : V, (Finset.univ.filter (fun w => 0 < C x w)).card = n →
      ∃ s : V, isSource E s ∧ 0 < C x s from this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard
    by_cases hs : isSource E x
    · exact ⟨x, hs, by simp [h.C_diag]⟩
    · unfold isSource at hs; push Not at hs
      obtain ⟨m, hm⟩ := hs
      have hpos : 0 < E x m := lt_of_le_of_ne (h.E_nonneg x m) (Ne.symm hm)
      have hCxm : 0 < C x m := lt_of_lt_of_le hpos (h.E_le_C x m)
      have hlt : (Finset.univ.filter (fun w => 0 < C m w)).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, by simp [h.C_diag], ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          by_contra hCmx; push Not at hCmx
          have hxm : x = m := h.acyc x m hCxm hCmx
          subst hxm; linarith [h.E_diag x]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact h.C_trans hCxm hw
      obtain ⟨s, hs, hCms⟩ := ih _ hlt m rfl
      exact ⟨s, hs, h.C_trans hCxm hCms⟩

lemma AcycQuiverMat.exists_source_path2 {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) {u v w : V}
    (huv : 0 < E v u) (hvw : 0 < E w v) :
    ∃ s a b : V, isSource E s ∧ 0 < E a s ∧ 0 < E b a := by
  suffices ∀ n : ℕ, ∀ x y z : V, (Finset.univ.filter (fun t => 0 < C x t)).card = n →
      0 < E y x → 0 < E z y → ∃ s a b : V, isSource E s ∧ 0 < E a s ∧ 0 < E b a from
    this _ u v w rfl huv hvw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hcard hxy hyz
    by_cases hs : isSource E x
    · exact ⟨x, y, z, hs, hxy, hyz⟩
    · unfold isSource at hs; push Not at hs
      obtain ⟨m, hm⟩ := hs
      have hmx : 0 < E x m := lt_of_le_of_ne (h.E_nonneg x m) (Ne.symm hm)
      have hCxm : 0 < C x m := lt_of_lt_of_le hmx (h.E_le_C x m)
      have hlt : (Finset.univ.filter (fun t => 0 < C m t)).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, by simp [h.C_diag], ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          by_contra hCmx; push Not at hCmx
          have hxm : x = m := h.acyc x m hCxm hCmx
          subst hxm; linarith [h.E_diag x]
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact h.C_trans hCxm ht
      exact ih _ hlt m x y rfl hmx hxy

lemma AcycQuiverMat.C_ge_add_step {E C : Matrix V V ℤ} (h : AcycQuiverMat E C) {s r k : V}
    (hrk : r ≠ k) (hsk : s ≠ k) :
    E k s + C k r * E r s ≤ C k s := by
  have heq := congrFun (congrFun h.C_eq_right k) s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Ne.symm hsk, if_false,
    zero_add] at heq
  rw [heq]
  have hpair : ({k, r} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
    (fun t _ _ => mul_nonneg (h.C_nonneg k t) (h.E_nonneg t s))
  rw [Finset.sum_pair hrk.symm, h.C_diag, one_mul] at hsum
  exact hsum

lemma AcycQuiverMat.source_out {E C : Matrix V V ℤ} (h : AcycQuiverMat E C)
    {σ : Equiv.Perm V} (hB : ((1 - E) * Cᵀ) * ((1 - E) * Cᵀ) = -permMat σ)
    {s : V} (hs : isSource E s) :
    (∑ k : V, C k s * E k s = if σ s = s then 2 else 1) ∧
    (∀ k : V, 0 < E k s → E k s = 1 ∧ C k s = 1) ∧
    (∑ k : V, E k s = if σ s = s then 2 else 1) := by
  set B := (1 - E) * Cᵀ
  have hBrow : ∀ k, B s k = C k s := by
    intro k
    simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single s]
    · simp [hs s]
    · intro m _ hms; simp [Ne.symm hms, hs m]
    · simp
  have hBcol : ∀ k, B k s = (if k = s then 1 else 0) - E k s := by
    intro k
    simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single s]
    · simp [h.C_diag]
    · intro m _ hms; simp [h.C_source hs m, Ne.symm hms]
    · simp
  have hB2ss : (B * B) s s = 1 - ∑ k : V, C k s * E k s := by
    simp only [Matrix.mul_apply, hBrow, hBcol, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single s]
    · simp [h.C_diag]
    · intro k _ hk; simp [hk]
    · simp
  have hrhs : (B * B) s s = -(if s = σ s then (1 : ℤ) else 0) := by
    rw [hB]; simp [permMat]
  have hsum1 : ∑ k : V, C k s * E k s = if σ s = s then 2 else 1 := by
    by_cases hσ : σ s = s
    · rw [if_pos hσ.symm] at hrhs; rw [if_pos hσ]; linarith
    · rw [if_neg (Ne.symm hσ)] at hrhs; rw [if_neg hσ]; linarith
  have hle2 : ∑ k : V, C k s * E k s ≤ 2 := by
    rw [hsum1]; split_ifs <;> norm_num
  have hterm : ∀ k : V, 0 < E k s → E k s = 1 ∧ C k s = 1 := by
    intro k hEk
    have hCk := h.E_le_C k s
    have hsingle : C k s * E k s ≤ 2 :=
      le_trans (Finset.single_le_sum
        (fun t _ => mul_nonneg (h.C_nonneg t s) (h.E_nonneg t s)) (Finset.mem_univ k)) hle2
    have hE1 : E k s = 1 := by
      by_contra hne
      have hge2 : 2 ≤ E k s := by omega
      have hCge2 : 2 ≤ C k s := le_trans hge2 hCk
      nlinarith
    refine ⟨hE1, ?_⟩
    by_contra hCne
    have hCge2 : 2 ≤ C k s := by omega
    have hsk : s ≠ k := by rintro rfl; linarith [h.E_diag s]
    have heq := congrFun (congrFun h.C_eq_right k) s
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Ne.symm hsk, if_false,
      zero_add] at heq
    have hex : ∃ r : V, r ≠ k ∧ 0 < C k r * E r s := by
      by_contra hall; push Not at hall
      have hsumk : ∑ r : V, C k r * E r s = C k k * E k s := by
        rw [Finset.sum_eq_single k]
        · intro r _ hrk
          exact le_antisymm (hall r hrk) (mul_nonneg (h.C_nonneg k r) (h.E_nonneg r s))
        · simp
      rw [h.C_diag, one_mul, hE1] at hsumk
      omega
    obtain ⟨r, hrk, hrpos⟩ := hex
    have hEr : 1 ≤ E r s := by
      have : 0 < E r s := lt_of_le_of_ne (h.E_nonneg r s) (fun h0 => by simp [← h0] at hrpos)
      omega
    have hCr : 1 ≤ C r s := le_trans hEr (h.E_le_C r s)
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, r} : Finset V))
      (fun t _ _ => mul_nonneg (h.C_nonneg t s) (h.E_nonneg t s))
    rw [Finset.sum_pair hrk.symm] at hpair
    have : 3 ≤ C k s * E k s + C r s * E r s := by nlinarith
    linarith
  refine ⟨hsum1, hterm, ?_⟩
  rw [← hsum1]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h0 : E k s = 0
  · simp [h0]
  · have hpos : 0 < E k s := lt_of_le_of_ne (h.E_nonneg k s) (Ne.symm h0)
    rw [(hterm k hpos).2, one_mul]

lemma AcycQuiverMat.no_path2 {E C : Matrix V V ℤ} (h : AcycQuiverMat E C)
    {σ : Equiv.Perm V} (hB : ((1 - E) * Cᵀ) * ((1 - E) * Cᵀ) = -permMat σ)
    {u v w : V} (huv : 0 < E v u) (hvw : 0 < E w v) : False := by
  obtain ⟨s, a, b, hs, has, hba⟩ := h.exists_source_path2 huv hvw
  have ⟨_, hterm, _⟩ := h.source_out hB hs
  have hsa : s ≠ a := by rintro rfl; linarith [h.E_diag s]
  have hab : a ≠ b := by rintro rfl; linarith [h.E_diag a]
  have hCas : 0 < C a s := lt_of_lt_of_le has (h.E_le_C a s)
  have hCba : 0 < C b a := lt_of_lt_of_le hba (h.E_le_C b a)
  have hCbs : 0 < C b s := h.C_trans hCba hCas
  have hsb : s ≠ b := by
    rintro rfl
    exact hsa (h.acyc s a hCba hCas)
  have hEbs : E b s = 0 := by
    by_contra hne
    have hpos : 0 < E b s := lt_of_le_of_ne (h.E_nonneg b s) (Ne.symm hne)
    have ⟨hE1, hC1⟩ := hterm b hpos
    have hge := h.C_ge_add_step hab hsb
    have : 1 ≤ C b a * E a s := by nlinarith
    linarith
  have hCkb : ∀ k : V, 0 < E k s → C k b = 0 := by
    intro k hEk
    by_contra hne
    have hCpos : 0 < C k b := lt_of_le_of_ne (h.C_nonneg k b) (Ne.symm hne)
    have ⟨hE1, hC1⟩ := hterm k hEk
    have hsk : s ≠ k := by rintro rfl; linarith [h.E_diag s]
    have hak : a ≠ k := by
      rintro rfl
      exact hab (h.acyc a b hCpos hCba)
    have hCka : 1 ≤ C k a := h.C_trans hCpos hCba
    have hge := h.C_ge_add_step hak hsk
    have : 1 ≤ C k a * E a s := by nlinarith
    linarith
  set B := (1 - E) * Cᵀ
  have hBcol : ∀ k, B k s = (if k = s then 1 else 0) - E k s := by
    intro k
    simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single s]
    · simp [h.C_diag]
    · intro m _ hms; simp [h.C_source hs m, Ne.symm hms]
    · simp
  have hBrow : ∀ k, B b k = C k b - ∑ m : V, E b m * C k m := by
    intro k
    simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  have hB2bs : (B * B) b s = ∑ k : V, (∑ m : V, E b m * C k m) * E k s := by
    simp only [Matrix.mul_apply, hBrow, hBcol]
    have hsimp : ∀ k : V,
        (C k b - ∑ m : V, E b m * C k m) * ((if k = s then 1 else 0) - E k s) =
        (if k = s then C s b - ∑ m : V, E b m * C s m else 0) -
        C k b * E k s + (∑ m : V, E b m * C k m) * E k s := by
      intro k; by_cases hks : k = s <;> simp only [hks, if_true, if_false] <;> ring
    simp_rw [hsimp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ k : V, if k = s then C s b - ∑ m : V, E b m * C s m else 0) = 0 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ s), h.C_source hs b, if_neg hsb]
      have : (∑ m : V, E b m * C s m) = E b s := by
        rw [Finset.sum_eq_single s]
        · simp [h.C_diag]
        · intro m _ hms; simp [h.C_source hs m, Ne.symm hms]
        · simp
      rw [this, hEbs, sub_zero]
    have h2 : (∑ k : V, C k b * E k s) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h0 : E k s = 0
      · simp [h0]
      · rw [hCkb k (lt_of_le_of_ne (h.E_nonneg k s) (Ne.symm h0)), zero_mul]
    rw [h1, h2, sub_zero, zero_add]
  have hpos : 1 ≤ (B * B) b s := by
    rw [hB2bs]
    have hka : (∑ m : V, E b m * C a m) * E a s ≤
        ∑ k : V, (∑ m : V, E b m * C k m) * E k s :=
      Finset.single_le_sum
        (fun k _ => mul_nonneg
          (Finset.sum_nonneg fun m _ => mul_nonneg (h.E_nonneg b m) (h.C_nonneg k m))
          (h.E_nonneg k s))
        (Finset.mem_univ a)
    have hma : E b a * C a a ≤ ∑ m : V, E b m * C a m :=
      Finset.single_le_sum (fun m _ => mul_nonneg (h.E_nonneg b m) (h.C_nonneg a m))
        (Finset.mem_univ a)
    rw [h.C_diag, mul_one] at hma
    nlinarith
  have hle0 : (B * B) b s ≤ 0 := by
    rw [hB]; simp only [Matrix.neg_apply, permMat, Matrix.of_apply]; split_ifs <;> norm_num
  linarith

lemma AcycQuiverMat.classify [Nonempty V] {E C : Matrix V V ℤ} (h : AcycQuiverMat E C)
    {σ : Equiv.Perm V} (hB : ((1 - E) * Cᵀ) * ((1 - E) * Cᵀ) = -permMat σ) :
    (∃ e : V ≃ Fin 3, ∀ u v : V,
      E v u = if ((e u).1 = 0 ∧ (e v).1 = 1) ∨ ((e u).1 = 2 ∧ (e v).1 = 1) then 1 else 0) ∨
    (∃ e : V ≃ Fin 3, ∀ u v : V,
      E v u = if ((e u).1 = 1 ∧ (e v).1 = 0) ∨ ((e u).1 = 1 ∧ (e v).1 = 2) then 1 else 0) := by
  -- Dual equation for Eᵀ, Cᵀ:
  set B := (1 - E) * Cᵀ
  set B' := (1 - Eᵀ) * C
  have hBB' : B * B' = 1 := by
    have hmid : Cᵀ * (1 - Eᵀ) = 1 := by
      have := congrArg Matrix.transpose h.sub_mul_C
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] using this
    calc (1 - E) * Cᵀ * ((1 - Eᵀ) * C)
        = (1 - E) * (Cᵀ * (1 - Eᵀ)) * C := by simp only [Matrix.mul_assoc]
      _ = (1 - E) * C := by rw [hmid, Matrix.mul_one]
      _ = 1 := h.sub_mul_C
  have hPinv : permMat σ * permMat σ.symm = 1 := by
    ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [eq_comm]
    · intro k _ hk; simp [hk]
    · simp
  have hB'2 : B' * B' = -permMat σ.symm := by
    have h1 : (B * B) * (B' * B') = 1 := by
      rw [Matrix.mul_assoc B B (B' * B'), ← Matrix.mul_assoc B B' B', hBB', Matrix.one_mul, hBB']
    rw [hB] at h1
    calc B' * B' = 1 * (B' * B') := (Matrix.one_mul _).symm
      _ = (-permMat σ.symm * -permMat σ) * (B' * B') := by
          have hPinv' : permMat σ.symm * permMat σ = 1 := by
            ext i j
            simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single (σ.symm i)]
            · simp [eq_comm]
            · intro k _ hk; simp [hk]
            · simp
          rw [neg_mul_neg, hPinv']
      _ = -permMat σ.symm * (-permMat σ * (B' * B')) := by simp only [Matrix.mul_assoc]
      _ = -permMat σ.symm := by rw [h1, Matrix.mul_one]
  -- Since there is no path of length 2, C = 1 + E!
  have hCE : ∀ i j, C i j = (if i = j then 1 else 0) + E i j := by
    intro i j
    have heq := congrFun (congrFun h.C_eq_left i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at heq
    rw [heq]; congr 1
    rw [Finset.sum_eq_single j]
    · rw [h.C_diag, mul_one]
    · intro r _ hrj
      by_cases hE : E i r = 0
      · simp [hE]
      · have hEpos : 0 < E i r := lt_of_le_of_ne (h.E_nonneg i r) (Ne.symm hE)
        have hCrj : C r j = 0 := by
          have hr := congrFun (congrFun h.C_eq_left r) j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, hrj, if_false,
            zero_add] at hr
          rw [hr]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases hErt : E r t = 0
          · simp [hErt]
          · exact False.elim (h.no_path2 hB
              (lt_of_le_of_ne (h.E_nonneg r t) (Ne.symm hErt)) hEpos)
        simp [hCrj]
    · simp
  -- Formula for (B * B) s₁ s₂ for two distinct sources s₁ ≠ s₂:
  have hB2_src : ∀ s₁ s₂ : V, isSource E s₁ → isSource E s₂ → s₁ ≠ s₂ →
      (B * B) s₁ s₂ = -∑ k : V, E k s₁ * E k s₂ := by
    intro s₁ s₂ hs₁ hs₂ hne
    have hrow : ∀ k, B s₁ k = C k s₁ := by
      intro k
      simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single s₁]
      · simp [hs₁ s₁]
      · intro m _ hm; simp [Ne.symm hm, hs₁ m]
      · simp
    have hcol : ∀ k, B k s₂ = (if k = s₂ then 1 else 0) - E k s₂ := by
      intro k
      simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single s₂]
      · simp [h.C_diag]
      · intro m _ hm; simp [h.C_source hs₂ m, Ne.symm hm]
      · simp
    simp only [Matrix.mul_apply, hrow, hcol, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ k : V, C k s₁ * if k = s₂ then 1 else 0) = 0 := by
      simp [h.C_source hs₂ s₁, Ne.symm hne]
    rw [h1, zero_sub]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hCE k s₁]
    by_cases hks : k = s₁
    · subst hks; simp [hs₁ s₂]
    · simp [hks]
  -- Pick a source s₀:
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨s, hs, _⟩ := h.exists_source_le v₀
  have ⟨_, hs_term, hs_deg⟩ := h.source_out hB hs
  -- Helper: any vertex with an incoming arrow is a sink, and with an outgoing arrow is a source
  have sink_of_in : ∀ {a b}, 0 < E b a → isSink E b := by
    intro a b hab m
    by_contra hne
    exact h.no_path2 hB hab (lt_of_le_of_ne (h.E_nonneg m b) (Ne.symm hne))
  have src_of_out : ∀ {a b}, 0 < E b a → isSource E a := by
    intro a b hab m
    by_contra hne
    exact h.no_path2 hB (lt_of_le_of_ne (h.E_nonneg a m) (Ne.symm hne)) hab
  -- Helper: a subset S closed under undirected edges containing s is all of V
  have closed_eq_univ : ∀ S : Finset V, s ∈ S →
      (∀ a ∈ S, ∀ b : V, (0 < E b a ∨ 0 < E a b) → b ∈ S) → ∀ x : V, x ∈ S := by
    intro S hsS hcl x
    induction h.conn s x with
    | refl => exact hsS
    | tail _ hab ih => exact hcl _ ih _ hab
  by_cases hσs : σ s = s
  · -- Case 1: σ s = s → A3Source (s → t₁, s → t₂)
    right
    rw [if_pos hσs] at hs_deg
    have hcard : (Finset.univ.filter (fun k => 0 < E k s)).card = 2 := by
      have hsum : ∑ k ∈ Finset.univ.filter (fun k => 0 < E k s), (1 : ℤ) = 2 := by
        rw [← hs_deg, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 0 < E k s
        · rw [if_pos hk]; exact ((hs_term k hk).1).symm
        · push Not at hk; rw [if_neg (not_lt.mpr hk), le_antisymm hk (h.E_nonneg k s)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      exact_mod_cast hsum
    rw [Finset.card_eq_two] at hcard
    obtain ⟨t₁, t₂, ht12, hfilt⟩ := hcard
    have ht1 : 0 < E t₁ s := by
      have : t₁ ∈ Finset.univ.filter (fun k => 0 < E k s) := by rw [hfilt]; simp
      exact (Finset.mem_filter.mp this).2
    have ht2 : 0 < E t₂ s := by
      have : t₂ ∈ Finset.univ.filter (fun k => 0 < E k s) := by rw [hfilt]; simp
      exact (Finset.mem_filter.mp this).2
    have hst1 : s ≠ t₁ := by rintro rfl; linarith [h.E_diag s]
    have hst2 : s ≠ t₂ := by rintro rfl; linarith [h.E_diag s]
    have hno_other_in : ∀ t ∈ ({t₁, t₂} : Finset V), ∀ m : V, 0 < E t m → m = s := by
      intro t ht m hEtm
      by_contra hms
      have hm_src : isSource E m := src_of_out hEtm
      have hB2sm := hB2_src s m hs hm_src (Ne.symm hms)
      have h0 : (B * B) s m = 0 := by
        rw [hB]; simp [permMat, hσs, hms]
      have hEt : 0 < E t s := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hle : E t s * E t m ≤ ∑ k : V, E k s * E k m :=
        Finset.single_le_sum (fun k _ => mul_nonneg (h.E_nonneg k s) (h.E_nonneg k m))
          (Finset.mem_univ t)
      have : 1 ≤ E t s * E t m := by nlinarith
      linarith
    have huniv : ∀ x : V, x ∈ ({t₁, s, t₂} : Finset V) := by
      refine closed_eq_univ {t₁, s, t₂} (by simp) fun a ha b hab => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · rcases hab with h1 | h2
        · linarith [sink_of_in ht1 b]
        · right; left; exact hno_other_in a (by simp) b h2
      · rcases hab with h1 | h2
        · have : b ∈ ({t₁, t₂} : Finset V) := by rw [← hfilt]; simp [h1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · left; rfl
          · right; right; rfl
        · linarith [hs b]
      · rcases hab with h1 | h2
        · linarith [sink_of_in ht2 b]
        · right; left; exact hno_other_in a (by simp) b h2
    let f : Fin 3 → V := ![t₁, s, t₂]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first | exact absurd hij ht12 | exact absurd hij ht12.symm |
        exact absurd hij hst1 | exact absurd hij hst1.symm |
        exact absurd hij hst2 | exact absurd hij hst2.symm
    have hfsurj : Function.Surjective f := by
      intro x
      have hx := huniv x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    let e : V ≃ Fin 3 := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).symm
    refine ⟨e, fun u v => ?_⟩
    obtain ⟨i, rfl⟩ := hfsurj u
    obtain ⟨j, rfl⟩ := hfsurj v
    have hei : ∀ a : Fin 3, e (f a) = a := fun a => (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).symm_apply_apply a
    rw [hei i, hei j]
    fin_cases i <;> fin_cases j <;> simp [f]
    · exact sink_of_in ht1 t₁
    · exact sink_of_in ht1 s
    · exact sink_of_in ht1 t₂
    · exact (hs_term t₁ ht1).1
    · exact h.E_diag s
    · exact (hs_term t₂ ht2).1
    · exact sink_of_in ht2 t₁
    · exact sink_of_in ht2 s
    · exact sink_of_in ht2 t₂
  · -- Case 2: σ s ≠ s → A3Sink (s → t ← s₂)
    left
    rw [if_neg hσs] at hs_deg
    have hcard : (Finset.univ.filter (fun k => 0 < E k s)).card = 1 := by
      have hsum : ∑ k ∈ Finset.univ.filter (fun k => 0 < E k s), (1 : ℤ) = 1 := by
        rw [Finset.sum_filter]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans hs_deg
        by_cases hk : 0 < E k s
        · rw [if_pos hk]; exact ((hs_term k hk).1).symm
        · push Not at hk; rw [if_neg (not_lt.mpr hk), le_antisymm hk (h.E_nonneg k s)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      exact_mod_cast hsum
    rw [Finset.card_eq_one] at hcard
    obtain ⟨t, hfilt⟩ := hcard
    have hts : 0 < E t s := by
      have : t ∈ Finset.univ.filter (fun k => 0 < E k s) := by rw [hfilt]; simp
      exact (Finset.mem_filter.mp this).2
    have hst : s ≠ t := by rintro rfl; linarith [h.E_diag s]
    have hE_s : ∀ k, E k s = if k = t then 1 else 0 := by
      intro k
      by_cases hkt : k = t
      · rw [if_pos hkt, hkt]; exact (hs_term t hts).1
      · simp only [hkt, if_false]
        by_contra hne
        have : k ∈ ({t} : Finset V) := by
          rw [← hfilt]; simp [lt_of_le_of_ne (h.E_nonneg k s) (Ne.symm hne)]
        exact hkt (Finset.mem_singleton.mp this)
    have ht_sink : isSink E t := sink_of_in hts
    have ht_src' : isSource Eᵀ t := ht_sink
    have ⟨_, ht_term, ht_deg⟩ := h.transpose.source_out hB'2 ht_src'
    -- Compute (B * B) s t = 2 - ∑ m, E t m:
    have hB2st : (B * B) s t = 2 - ∑ m : V, E t m := by
      have hrow : ∀ k, B s k = (if k = s then 1 else 0) + (if k = t then 1 else 0) := by
        intro k
        simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single s]
        · simp [hs s, hCE k s, hE_s k]
        · intro m _ hm; simp [Ne.symm hm, hs m]
        · simp
      simp only [Matrix.mul_apply, hrow, add_mul, Finset.sum_add_distrib]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hBst : B s t = 1 := by rw [hrow t]; simp [hst.symm]
      have hBtt : B t t = 1 - ∑ m : V, E t m := by
        have hsplit : B t t = ∑ m : V, ((if t = m then (1 : ℤ) else 0) * C t m - E t m * C t m) := by
          simp only [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hsplit, Finset.sum_sub_distrib]
        have hfirst : (∑ m : V, (if t = m then (1 : ℤ) else 0) * C t m) = 1 := by
          rw [Finset.sum_eq_single t]
          · simp [h.C_diag]
          · intro m _ hm; simp [Ne.symm hm]
          · simp
        rw [hfirst]; congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h0 : E t m = 0
        · simp [h0]
        · have hpos : 0 < E t m := lt_of_le_of_ne (h.E_nonneg t m) (Ne.symm h0)
          have hmt : m ≠ t := by rintro rfl; linarith [h.E_diag m]
          have hEt1 : E t m = 1 := (ht_term m hpos).1
          have hEt1' : E t m = 1 := hEt1
          rw [hCE t m, if_neg hmt.symm, zero_add, hEt1']; ring
      linarith
    have hB2st_le : (B * B) s t ≤ 0 := by
      rw [hB]; simp only [Matrix.neg_apply, permMat, Matrix.of_apply]; split_ifs <;> norm_num
    have hindeg2 : ∑ m : V, E t m = 2 := by
      have : ∑ m : V, Eᵀ m t = if σ.symm t = t then 2 else 1 := ht_deg
      simp only [Matrix.transpose_apply] at this
      split_ifs at this <;> linarith
    have hcard_in : (Finset.univ.filter (fun m => 0 < E t m)).card = 2 := by
      have hsum : ∑ m ∈ Finset.univ.filter (fun m => 0 < E t m), (1 : ℤ) = 2 := by
        rw [← hindeg2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : 0 < E t m
        · rw [if_pos hm]; exact ((ht_term m hm).1).symm
        · push Not at hm; rw [if_neg (not_lt.mpr hm), le_antisymm hm (h.E_nonneg t m)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      exact_mod_cast hsum
    have hs_mem : s ∈ Finset.univ.filter (fun m => 0 < E t m) := by simp [hts]
    obtain ⟨s₂, hs₂_mem, hss2_ne⟩ : ∃ s₂ ∈ Finset.univ.filter (fun m => 0 < E t m), s₂ ≠ s :=
      Finset.exists_mem_ne (by omega) s
    have hfilt_in : Finset.univ.filter (fun m => 0 < E t m) = {s, s₂} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hcard_in, Finset.card_pair hss2_ne.symm]
    have hts2 : 0 < E t s₂ := (Finset.mem_filter.mp hs₂_mem).2
    have hs2t : s₂ ≠ t := by rintro rfl; linarith [h.E_diag s₂]
    have hs2 : isSource E s₂ := src_of_out hts2
    have hB2_s2_s : (B * B) s₂ s = -1 := by
      rw [hB2_src s₂ s hs2 hs hss2_ne]
      have h1 : E t s₂ = 1 := (ht_term s₂ hts2).1
      rw [Finset.sum_eq_single t]
      · rw [hE_s t, if_pos rfl, h1]; ring
      · intro m _ hm; rw [hE_s m, if_neg hm, mul_zero]
      · simp
    have hσs2 : σ s₂ ≠ s₂ := by
      intro heq
      have : (B * B) s₂ s = 0 := by rw [hB]; simp [permMat, heq, hss2_ne.symm]
      linarith
    have ⟨_, hs2_term, hs2_deg⟩ := h.source_out hB hs2
    rw [if_neg hσs2] at hs2_deg
    have hE_s2 : ∀ k, E k s₂ = if k = t then 1 else 0 := by
      intro k
      by_cases hkt : k = t
      · have h1 : E t s₂ = 1 := (ht_term s₂ hts2).1; simp [hkt, h1]
      · simp only [hkt, if_false]
        by_contra hne
        have hpos : 0 < E k s₂ := lt_of_le_of_ne (h.E_nonneg k s₂) (Ne.symm hne)
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({k, t} : Finset V)) (fun r _ _ => h.E_nonneg r s₂)
        rw [Finset.sum_pair hkt] at hpair
        linarith
    have huniv : ∀ x : V, x ∈ ({s, t, s₂} : Finset V) := by
      refine closed_eq_univ {s, t, s₂} (by simp) fun a ha b hab => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · rcases hab with h1 | h2
        · rw [hE_s b] at h1; by_cases hbt : b = t <;> simp [hbt] at h1 ⊢
        · linarith [hs b]
      · rcases hab with h1 | h2
        · linarith [ht_sink b]
        · have : b ∈ ({s, s₂} : Finset V) := by rw [← hfilt_in]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · left; rfl
          · right; right; rfl
      · rcases hab with h1 | h2
        · rw [hE_s2 b] at h1; by_cases hbt : b = t <;> simp [hbt] at h1 ⊢
        · linarith [hs2 b]
    let f : Fin 3 → V := ![s, t, s₂]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first | exact absurd hij hst | exact absurd hij hst.symm |
        exact absurd hij hss2_ne | exact absurd hij hss2_ne.symm |
        exact absurd hij hs2t | exact absurd hij hs2t.symm
    have hfsurj : Function.Surjective f := by
      intro x
      have hx := huniv x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    let e : V ≃ Fin 3 := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).symm
    refine ⟨e, fun u v => ?_⟩
    obtain ⟨i, rfl⟩ := hfsurj u
    obtain ⟨j, rfl⟩ := hfsurj v
    have hei : ∀ a : Fin 3, e (f a) = a :=
      fun a => (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).symm_apply_apply a
    rw [hei i, hei j]
    fin_cases i <;> fin_cases j <;> simp [f, hE_s, hE_s2, hst, hs2t, ht_sink s, ht_sink t, ht_sink s₂]

end MatrixClassification

end Mo364303Part1

namespace Mo364303Part2

open scoped BigOperators TensorProduct Matrix
open OMA.S_mo_364303

lemma KDual.ext {k R M : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] {α β : KDual k R M}
    (h : ∀ m : M, α.toFun m = β.toFun m) : α = β := by
  cases α; cases β; simp only [KDual.mk.injEq]; exact funext h

/-! ## Section 2: Uniqueness of `τ_R(M)`, transport along `AlgEquiv`, and superfluousness -/

lemma projCover_equiv {R M P Q : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R P] [Module.Projective R Q]
    {f : P →ₗ[R] M} {g : Q →ₗ[R] M}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hkf : IsSuperfluous (LinearMap.ker f)) (hkg : IsSuperfluous (LinearMap.ker g)) :
    ∃ e : P ≃ₗ[R] Q, g.comp e.toLinearMap = f := by
  obtain ⟨α, hα⟩ := Module.projective_lifting_property g f hg
  have hα_surj : Function.Surjective α := by
    have htop : LinearMap.ker g ⊔ LinearMap.range α = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, hx⟩ := hf (g y)
      have hmem : y - α x ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hα, hx, sub_self]
      have : y = (y - α x) + α x := by abel
      rw [this]
      exact Submodule.add_mem_sup hmem ⟨x, rfl⟩
    have hr := hkg _ htop
    intro y
    have : y ∈ LinearMap.range α := by rw [hr]; trivial
    exact this
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property α LinearMap.id hα_surj
  have hβ_surj : Function.Surjective β := by
    have htop : LinearMap.ker f ⊔ LinearMap.range β = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmem : x - β (α x) ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, ← hα]
        simp only [LinearMap.comp_apply]
        have : α (β (α x)) = α x := by
          simpa using congrArg (fun h : Q →ₗ[R] Q => h (α x)) hβ
        rw [this, sub_self]
      have : x = (x - β (α x)) + β (α x) := by abel
      rw [this]
      exact Submodule.add_mem_sup hmem ⟨α x, rfl⟩
    have hr := hkf _ htop
    intro x
    have : x ∈ LinearMap.range β := by rw [hr]; trivial
    exact this
  have hα_inj : Function.Injective α := by
    intro x₁ x₂ hx
    obtain ⟨y₁, rfl⟩ := hβ_surj x₁
    obtain ⟨y₂, rfl⟩ := hβ_surj x₂
    have h1 : α (β y₁) = y₁ := by simpa using congrArg (fun h : Q →ₗ[R] Q => h y₁) hβ
    have h2 : α (β y₂) = y₂ := by simpa using congrArg (fun h : Q →ₗ[R] Q => h y₂) hβ
    rw [h1, h2] at hx
    rw [hx]
  exact ⟨LinearEquiv.ofBijective α ⟨hα_inj, hα_surj⟩, hα⟩

noncomputable def kdualCongr {k R X Y : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (e : X ≃ₗ[Rᵐᵒᵖ] Y) : KDual k R Y ≃ₗ[R] KDual k R X where
  toFun ψ := ⟨fun x => ψ.toFun (e x),
    fun x y => by rw [map_add, ψ.map_add'],
    fun c x => by rw [map_smul, ψ.map_ksmul']⟩
  map_add' _ _ := rfl
  map_smul' r ψ := KDual.ext fun x => congrArg ψ.toFun (map_smul e (MulOpposite.op r) x).symm
  invFun φ := ⟨fun y => φ.toFun (e.symm y),
    fun x y => by rw [map_add, φ.map_add'],
    fun c y => by rw [map_smul, φ.map_ksmul']⟩
  left_inv ψ := KDual.ext fun y => by simp
  right_inv φ := KDual.ext fun x => by simp

lemma arTranslate_unique {k R M : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M]
    {P₁ P₀ Q₁ Q₀ : Type} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₀] [Module R Q₀]
    {f : P₁ →ₗ[R] P₀} {g : P₀ →ₗ[R] M} {f' : Q₁ →ₗ[R] Q₀} {g' : Q₀ →ₗ[R] M}
    (h1 : IsMinProjPresentation R M f g) (h2 : IsMinProjPresentation R M f' g') :
    Nonempty (KDual k R (TransposeOfMap R f) ≃ₗ[R] KDual k R (TransposeOfMap R f')) := by
  obtain ⟨_, hP₀, _, hP₁, hg, hrf, hkg, hkf⟩ := h1
  obtain ⟨_, hQ₀, _, hQ₁, hg', hrf', hkg', hkf'⟩ := h2
  obtain ⟨e₀, he₀⟩ := projCover_equiv hg hg' hkg hkg'
  have hker_map : ∀ x : P₀, x ∈ LinearMap.ker g ↔ e₀ x ∈ LinearMap.ker g' := by
    intro x
    simp only [LinearMap.mem_ker]
    have : g' (e₀ x) = g x := congrArg (fun h : P₀ →ₗ[R] M => h x) he₀
    rw [this]
  let fK : P₁ →ₗ[R] LinearMap.ker g' :=
    LinearMap.codRestrict (LinearMap.ker g') (e₀.toLinearMap.comp f) fun x =>
      (hker_map (f x)).mp (by rw [← hrf]; exact ⟨x, rfl⟩)
  let fK' : Q₁ →ₗ[R] LinearMap.ker g' :=
    LinearMap.codRestrict (LinearMap.ker g') f' fun x => by rw [← hrf']; exact ⟨x, rfl⟩
  have hfK_surj : Function.Surjective fK := by
    rintro ⟨y, hy⟩
    have hx : e₀.symm y ∈ LinearMap.range f := by
      rw [hrf]; exact (hker_map (e₀.symm y)).mpr (by simpa using hy)
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, Subtype.ext ?_⟩
    change e₀ (f z) = y
    rw [hz, e₀.apply_symm_apply]
  have hfK'_surj : Function.Surjective fK' := by
    rintro ⟨y, hy⟩
    rw [← hrf'] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩
  have hker_fK : LinearMap.ker fK = LinearMap.ker f := by
    ext z; simp [fK]
  have hker_fK' : LinearMap.ker fK' = LinearMap.ker f' := by
    ext z; simp [fK']
  obtain ⟨e₁, he₁⟩ := projCover_equiv hfK_surj hfK'_surj
    (hker_fK ▸ hkf) (hker_fK' ▸ hkf')
  have hcomm : f'.comp e₁.toLinearMap = e₀.toLinearMap.comp f := by
    ext z
    have := congrArg (fun x : LinearMap.ker g' => x.1)
      (congrArg (fun h : P₁ →ₗ[R] LinearMap.ker g' => h z) he₁)
    exact this
  let d₁ : HomToRing R Q₁ ≃ₗ[Rᵐᵒᵖ] HomToRing R P₁ :=
    { toFun := fun φ => ⟨φ.hom.comp e₁.toLinearMap⟩
      invFun := fun ψ => ⟨ψ.hom.comp e₁.symm.toLinearMap⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => congrArg HomToRing.mk (LinearMap.ext fun x => by simp)
      right_inv := fun ψ => congrArg HomToRing.mk (LinearMap.ext fun x => by simp) }
  have hrange : Submodule.map d₁.toLinearMap (LinearMap.range (ringDualMap R f')) =
      LinearMap.range (ringDualMap R f) := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨φ₀, rfl⟩, rfl⟩
      refine ⟨⟨φ₀.hom.comp e₀.toLinearMap⟩, congrArg HomToRing.mk ?_⟩
      change (φ₀.hom.comp e₀.toLinearMap).comp f = (φ₀.hom.comp f').comp e₁.toLinearMap
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hcomm]
    · rintro ⟨ψ₀, rfl⟩
      refine ⟨ringDualMap R f' ⟨ψ₀.hom.comp e₀.symm.toLinearMap⟩, ⟨_, rfl⟩,
        congrArg HomToRing.mk ?_⟩
      change ((ψ₀.hom.comp e₀.symm.toLinearMap).comp f').comp e₁.toLinearMap = ψ₀.hom.comp f
      ext z; change ψ₀.hom (e₀.symm ((f'.comp e₁.toLinearMap) z)) = ψ₀.hom (f z)
      rw [hcomm]; simp
  let eTr : TransposeOfMap R f' ≃ₗ[Rᵐᵒᵖ] TransposeOfMap R f :=
    Submodule.Quotient.equiv _ _ d₁ hrange
  exact ⟨kdualCongr eTr⟩

lemma isSuperfluous_of_nilpotent {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (I : Ideal R) {n : ℕ} (hn : I ^ n = ⊥) {K : Submodule R P} (hK : K ≤ I • ⊤) :
    IsSuperfluous K := by
  intro N hKN
  have htop : (⊤ : Submodule R P) ≤ I • (⊤ : Submodule R P) ⊔ N :=
    hKN ▸ sup_le_sup_right hK N
  have hind : ∀ m : ℕ, (⊤ : Submodule R P) ≤ (I ^ m) • (⊤ : Submodule R P) ⊔ N := by
    intro m
    induction m with
    | zero =>
      refine le_sup_of_le_left ?_
      change (⊤ : Submodule R P) ≤ (1 : Ideal R) • ⊤
      rw [Ideal.one_eq_top, Submodule.top_smul]
    | succ m ih =>
      have hmono : (I ^ m) • (⊤ : Submodule R P) ≤
          (I ^ m) • (I • (⊤ : Submodule R P) ⊔ N) :=
        Submodule.smul_mono le_rfl htop
      calc (⊤ : Submodule R P) ≤ (I ^ m) • (⊤ : Submodule R P) ⊔ N := ih
        _ ≤ (I ^ m) • (I • (⊤ : Submodule R P) ⊔ N) ⊔ N := sup_le_sup_right hmono N
        _ = (I ^ (m + 1)) • (⊤ : Submodule R P) ⊔ N := by
            have hp : I ^ (m + 1) = I ^ m • I := by
              change npowRec (m + 1) I = _; rfl
            have hle : (I ^ m) • N ≤ N := Submodule.smul_le_right
            rw [Submodule.smul_sup, ← Submodule.smul_assoc, ← hp, sup_assoc,
              sup_eq_right.mpr hle]
  have h := hind n
  rw [hn, Submodule.bot_smul, bot_sup_eq, top_le_iff] at h
  exact h

/-- Transport the `τ_{A^e}(A)` left/right isomorphism property along any `k`-algebra isomorphism. -/
lemma envIso_congr {k A B : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A ≃ₐ[k] B) :
    (∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k A) T),
      IsAuslanderReitenTranslate k (EnvAlg k A) (EnvRegular k A) T ∧
      IsoAsLeftMod k A T (EnvRegular k A) ∧
      IsoAsRightMod k A T (EnvRegular k A)) ↔
    (∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k B) T),
      IsAuslanderReitenTranslate k (EnvAlg k B) (EnvRegular k B) T ∧
      IsoAsLeftMod k B T (EnvRegular k B) ∧
      IsoAsRightMod k B T (EnvRegular k B)) := by
  suffices hdir : ∀ {A' B' : Type} [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
      (ψ : A' ≃ₐ[k] B'),
      (∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k A') T),
        IsAuslanderReitenTranslate k (EnvAlg k A') (EnvRegular k A') T ∧
        IsoAsLeftMod k A' T (EnvRegular k A') ∧
        IsoAsRightMod k A' T (EnvRegular k A')) →
      (∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k B') T),
        IsAuslanderReitenTranslate k (EnvAlg k B') (EnvRegular k B') T ∧
        IsoAsLeftMod k B' T (EnvRegular k B') ∧
        IsoAsRightMod k B' T (EnvRegular k B')) from
    ⟨hdir φ, hdir φ.symm⟩
  intro A' B' _ _ _ _ ψ ⟨T, iT1, iT2, hAR, hL, hR⟩
  let ψop : A'ᵐᵒᵖ ≃ₐ[k] B'ᵐᵒᵖ := ψ.op
  let ψe : EnvAlg k A' ≃ₐ[k] EnvAlg k B' := Algebra.TensorProduct.congr ψ ψop
  let pullMod : ∀ (X : Type) [AddCommGroup X] [Module (EnvAlg k A') X], Module (EnvAlg k B') X :=
    fun X _ _ => Module.compHom X ψe.symm.toRingHom
  obtain ⟨P₁, P₀, iP1, mP1, iP0, mP0, f, g, hmin, ⟨eT⟩⟩ := hAR
  let mTB : Module (EnvAlg k B') T := pullMod T
  let mP1B : Module (EnvAlg k B') P₁ := pullMod P₁
  let mP0B : Module (EnvAlg k B') P₀ := pullMod P₀
  let fB : P₁ →ₗ[EnvAlg k B'] P₀ :=
    { toFun := f, map_add' := map_add f, map_smul' := fun r x => f.map_smul (ψe.symm r) x }
  let gB : P₀ →ₗ[EnvAlg k B'] EnvRegular k B' :=
    { toFun := fun x => ⟨ψ (g x).val⟩
      map_add' := fun x y => congrArg EnvRegular.mk (by
        rw [map_add]; exact map_add ψ (g x).val (g y).val)
      map_smul' := fun r x => congrArg EnvRegular.mk (by
        have hgs : g (ψe.symm r • x) = @HSMul.hSMul (EnvAlg k A') (EnvRegular k A') _
            (@instHSMul _ _ inferInstance) (ψe.symm r) (g x) := g.map_smul (ψe.symm r) x
        have hval := congrArg (fun z : EnvRegular k A' => ψ z.val) hgs
        refine hval.trans ?_
        change ψ (envActionLinear k A' (ψe.symm r) (g x).val) =
          envActionLinear k B' r (ψ (g x).val)
        induction r using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          have hsymm : ψe.symm (a ⊗ₜ[k] b) = ψ.symm a ⊗ₜ[k] MulOpposite.op (ψ.symm b.unop) := rfl
          rw [hsymm]
          simp [envActionLinear]
        | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]) }
  have pushSub : ∀ {X : Type} [AddCommGroup X] [mA : Module (EnvAlg k A') X],
      letI : Module (EnvAlg k B') X := pullMod X
      Submodule (EnvAlg k B') X ≃o Submodule (EnvAlg k A') X := by
    intro X _ mA
    exact
      { toFun := fun N =>
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun r x hx => by
              have : ψe r • x ∈ N := N.smul_mem (ψe r) hx
              change ψe.symm (ψe r) • x ∈ N at this
              simpa using this }
        invFun := fun N =>
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun r x hx => N.smul_mem (ψe.symm r) hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  have pullFin : ∀ (X : Type) [AddCommGroup X] [Module (EnvAlg k A') X],
      Module.Finite (EnvAlg k A') X → @Module.Finite (EnvAlg k B') X _ _ (pullMod X) := by
    intro X _ _ hfin
    let mXB : Module (EnvAlg k B') X := pullMod X
    rcases hfin with ⟨s, hs⟩
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]; intro x hx
    have hx' : x ∈ Submodule.span (EnvAlg k A') (s : Set X) := by rw [hs]; trivial
    revert hx'
    change x ∈ Submodule.span (EnvAlg k A') (s : Set X) →
      x ∈ Submodule.span (EnvAlg k B') (s : Set X)
    intro hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r y _ hy => ?_) hx
    have hsm := Submodule.smul_mem (Submodule.span (EnvAlg k B') (s : Set X)) (ψe r) hy
    change ψe.symm (ψe r) • y ∈ Submodule.span (EnvAlg k B') (s : Set X) at hsm
    rwa [ψe.symm_apply_apply] at hsm
  have pullProj : ∀ (X : Type) [AddCommGroup X] [Module (EnvAlg k A') X],
      Module.Projective (EnvAlg k A') X → @Module.Projective (EnvAlg k B') _ X _ (pullMod X) := by
    intro X _ _ hproj
    let mXB : Module (EnvAlg k B') X := pullMod X
    obtain ⟨sA, hsA⟩ := (@Module.projective_def (EnvAlg k A') _ X _ _).mp hproj
    let toF : (X →₀ EnvAlg k A') →+ (X →₀ EnvAlg k B') :=
      Finsupp.mapRange.addMonoidHom ψe.toRingEquiv.toAddMonoidHom
    let sB : @LinearMap (EnvAlg k B') (EnvAlg k B') _ _ (RingHom.id _) X (X →₀ EnvAlg k B')
        _ _ mXB _ :=
      @LinearMap.mk _ _ _ _ _ _ _ _ _ mXB _
        ⟨fun x => toF (sA x), fun x y => by rw [map_add, map_add]⟩
        (fun r x => by
          change toF (sA (ψe.symm r • x)) = r • toF (sA x)
          rw [sA.map_smul]
          ext y; simp [toF, smul_eq_mul])
    exact (letI : Module (EnvAlg k B') X := mXB
      Module.Projective.of_split sB (Finsupp.linearCombination (EnvAlg k B') id) (by
    ext x
    change Finsupp.linearCombination (EnvAlg k B') id (toF (sA x)) = x
    have hx : Finsupp.linearCombination (EnvAlg k A') id (sA x) = x := hsA x
    conv_rhs => rw [← hx]
    simp only [Finsupp.linearCombination_apply, toF, Finsupp.mapRange.addMonoidHom_apply]
    rw [Finsupp.sum_mapRange_index (fun a => zero_smul (EnvAlg k B') (id a))]
    refine Finsupp.sum_congr fun y _ => ?_
    change ψe.symm (ψe ((sA x) y)) • y = (sA x) y • y
    rw [ψe.symm_apply_apply]))
  obtain ⟨hfin0, hpr0, hfin1, hpr1, hgsurj, hrf, hkg, hkf⟩ := hmin
  have hminB : IsMinProjPresentation (EnvAlg k B') (EnvRegular k B') fB gB := by
    refine ⟨pullFin P₀ hfin0, pullProj P₀ hpr0, pullFin P₁ hfin1, pullProj P₁ hpr1, ?_, ?_, ?_, ?_⟩
    · rintro ⟨b⟩
      obtain ⟨x, hx⟩ := hgsurj ⟨ψ.symm b⟩
      refine ⟨x, congrArg EnvRegular.mk ?_⟩
      rw [hx]; simp
    · ext x
      have : gB x = 0 ↔ g x = 0 := by
        change (⟨ψ (g x).val⟩ : EnvRegular k B') = ⟨0⟩ ↔ g x = ⟨0⟩
        cases g x; simp
      change (∃ y, f y = x) ↔ gB x = 0
      rw [this, ← LinearMap.mem_ker, ← hrf, LinearMap.mem_range]
    · intro N hN
      let NA : Submodule (EnvAlg k A') P₀ :=
        { carrier := (N : Set P₀), add_mem' := N.add_mem', zero_mem' := N.zero_mem',
          smul_mem' := fun r x hx => by
            have h := N.smul_mem (ψe r) hx
            change ψe.symm (ψe r) • x ∈ N at h; rwa [ψe.symm_apply_apply] at h }
      have hres : NA = ⊤ := hkg NA (by
        rw [eq_top_iff]; intro x _
        have hx : x ∈ LinearMap.ker gB ⊔ N := by rw [hN]; trivial
        rw [Submodule.mem_sup] at hx ⊢
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        refine ⟨y, ?_, z, hz, rfl⟩
        rw [LinearMap.mem_ker] at hy ⊢
        have : ψ (g y).val = 0 := congrArg EnvRegular.val hy
        cases gy : g y with | mk v =>
        rw [gy] at this; exact congrArg EnvRegular.mk ((map_eq_zero_iff ψ ψ.injective).mp this))
      rw [eq_top_iff]; intro x _; exact (show x ∈ NA by rw [hres]; trivial)
    · intro N hN
      let NA : Submodule (EnvAlg k A') P₁ :=
        { carrier := (N : Set P₁), add_mem' := N.add_mem', zero_mem' := N.zero_mem',
          smul_mem' := fun r x hx => by
            have h := N.smul_mem (ψe r) hx
            change ψe.symm (ψe r) • x ∈ N at h; rwa [ψe.symm_apply_apply] at h }
      have hres : NA = ⊤ := hkf NA (by
        rw [eq_top_iff]; intro x _
        have hx : x ∈ LinearMap.ker fB ⊔ N := by rw [hN]; trivial
        rw [Submodule.mem_sup] at hx ⊢
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        exact ⟨y, hy, z, hz, rfl⟩)
      rw [eq_top_iff]; intro x _; exact (show x ∈ NA by rw [hres]; trivial)
  -- Compare TransposeOfMap and KDual:
  let dHom : ∀ (X : Type) [AddCommGroup X] [mA : Module (EnvAlg k A') X],
      letI : Module (EnvAlg k B') X := pullMod X
      HomToRing (EnvAlg k A') X ≃+ HomToRing (EnvAlg k B') X := fun X _ mA =>
    letI : Module (EnvAlg k B') X := pullMod X
    { toFun := fun α => ⟨{ toFun := fun x => ψe (α.hom x)
                           map_add' := fun x y => by simp
                           map_smul' := fun r x => by
                             change ψe (α.hom (ψe.symm r • x)) = r * ψe (α.hom x)
                             rw [α.hom.map_smul, smul_eq_mul, map_mul, ψe.apply_symm_apply] }⟩
      invFun := fun β => ⟨{ toFun := fun x => ψe.symm (β.hom x)
                            map_add' := fun x y => by simp
                            map_smul' := fun r x => by
                              have := β.hom.map_smul (ψe r) x
                              change β.hom (ψe.symm (ψe r) • x) = ψe r * β.hom x at this
                              rw [ψe.symm_apply_apply] at this
                              rw [this, map_mul, ψe.symm_apply_apply]; rfl }⟩
      left_inv := fun α => congrArg HomToRing.mk (LinearMap.ext fun x => ψe.symm_apply_apply (α.hom x))
      right_inv := fun β => congrArg HomToRing.mk (LinearMap.ext fun x => ψe.apply_symm_apply (β.hom x))
      map_add' := fun α β => congrArg HomToRing.mk (LinearMap.ext fun x => map_add ψe (α.hom x) (β.hom x)) }
  let dTr : TransposeOfMap (EnvAlg k A') f ≃+ TransposeOfMap (EnvAlg k B') fB :=
    QuotientAddGroup.quotientAddEquivOfEq (by rfl) |>.symm.trans <| QuotientAddGroup.congr
      (LinearMap.range (ringDualMap (EnvAlg k A') f)).toAddSubgroup
      (LinearMap.range (ringDualMap (EnvAlg k B') fB)).toAddSubgroup (dHom P₁) (by
      ext β
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨α₀, rfl⟩, rfl⟩
        exact ⟨dHom P₀ α₀, rfl⟩
      · rintro ⟨β₀, rfl⟩
        refine ⟨ringDualMap (EnvAlg k A') f ((dHom P₀).symm β₀), ⟨_, rfl⟩, ?_⟩
        exact congrArg HomToRing.mk (LinearMap.ext fun x => ψe.apply_symm_apply (β₀.hom (f x))))
  have hdTr_smul : ∀ (r : EnvAlg k B') (z : TransposeOfMap (EnvAlg k A') f),
      dTr (MulOpposite.op (ψe.symm r) • z) = MulOpposite.op r • dTr z := by
    intro r z
    induction z using Quotient.inductionOn' with
    | h α =>
      change Submodule.Quotient.mk (dHom P₁ (MulOpposite.op (ψe.symm r) • α)) =
        Submodule.Quotient.mk (MulOpposite.op r • dHom P₁ α)
      congr 1
      exact congrArg HomToRing.mk (LinearMap.ext fun x => by
        change ψe (α.hom x * ψe.symm r) = ψe (α.hom x) * r
        rw [map_mul, ψe.apply_symm_apply])
  let dKD : KDual k (EnvAlg k A') (TransposeOfMap (EnvAlg k A') f) ≃ₗ[EnvAlg k B']
      KDual k (EnvAlg k B') (TransposeOfMap (EnvAlg k B') fB) :=
    { toFun := fun α =>
        { toFun := fun w => α.toFun (dTr.symm w)
          map_add' := fun w₁ w₂ => by rw [map_add, α.map_add']
          map_ksmul' := fun c w => by
            have : dTr.symm (algebraMap k (EnvAlg k B')ᵐᵒᵖ c • w) =
                algebraMap k (EnvAlg k A')ᵐᵒᵖ c • dTr.symm w := by
              apply dTr.injective
              rw [dTr.apply_symm_apply]
              have hc : MulOpposite.op (ψe.symm (algebraMap k (EnvAlg k B') c)) =
                  algebraMap k (EnvAlg k A')ᵐᵒᵖ c :=
                congrArg MulOpposite.op (ψe.symm.commutes c)
              have h1 : algebraMap k (EnvAlg k A')ᵐᵒᵖ c • dTr.symm w = MulOpposite.op (ψe.symm (algebraMap k (EnvAlg k B') c)) • dTr.symm w := by rw [hc]
              have h2 : algebraMap k (EnvAlg k B')ᵐᵒᵖ c • w = MulOpposite.op (algebraMap k (EnvAlg k B') c) • w := rfl
              rw [h1, h2, hdTr_smul, dTr.apply_symm_apply]
            rw [this, α.map_ksmul'] }
      invFun := fun β =>
        { toFun := fun z => β.toFun (dTr z)
          map_add' := fun z₁ z₂ => by rw [map_add, β.map_add']
          map_ksmul' := fun c z => by
            have : dTr (algebraMap k (EnvAlg k A')ᵐᵒᵖ c • z) =
                algebraMap k (EnvAlg k B')ᵐᵒᵖ c • dTr z := by
              have hc : MulOpposite.op (ψe.symm (algebraMap k (EnvAlg k B') c)) =
                  algebraMap k (EnvAlg k A')ᵐᵒᵖ c :=
                congrArg MulOpposite.op (ψe.symm.commutes c)
              have h1 : algebraMap k (EnvAlg k A')ᵐᵒᵖ c • z = MulOpposite.op (ψe.symm (algebraMap k (EnvAlg k B') c)) • z := by rw [hc]
              have h2 : algebraMap k (EnvAlg k B')ᵐᵒᵖ c • dTr z = MulOpposite.op (algebraMap k (EnvAlg k B') c) • dTr z := rfl
              rw [h1, h2, hdTr_smul]
            rw [this, β.map_ksmul'] }
      map_add' := fun _ _ => rfl
      map_smul' := fun r α => KDual.ext fun w => by
        change α.toFun (MulOpposite.op (ψe.symm r) • dTr.symm w) =
          α.toFun (dTr.symm (MulOpposite.op r • w))
        congr 1; apply dTr.injective; simp [hdTr_smul]
      left_inv := fun α => KDual.ext fun z => by simp
      right_inv := fun β => KDual.ext fun w => by simp }
  let eTB : T ≃ₗ[EnvAlg k B'] KDual k (EnvAlg k B') (TransposeOfMap (EnvAlg k B') fB) :=
    { toFun := fun t => dKD (eT t)
      invFun := fun w => eT.symm (dKD.symm w)
      map_add' := fun x y => by simp
      map_smul' := fun r t => by
        have : eT (ψe.symm r • t) = ψe.symm r • eT t := eT.map_smul (ψe.symm r) t
        change dKD (eT (ψe.symm r • t)) = r • dKD (eT t)
        rw [this, ← dKD.map_smul]; rfl
      left_inv := fun t => by simp
      right_inv := fun w => by simp }
  let regEq : EnvRegular k A' ≃+ EnvRegular k B' :=
    { toFun := fun x => ⟨ψ x.val⟩
      invFun := fun y => ⟨ψ.symm y.val⟩
      left_inv := fun x => by cases x; simp
      right_inv := fun y => by cases y; simp
      map_add' := fun x y => congrArg EnvRegular.mk (map_add ψ x.val y.val) }
  refine ⟨T, iT1, pullMod T, ⟨P₁, P₀, iP1, pullMod P₁, iP0, pullMod P₀, fB, gB, hminB, ⟨eTB⟩⟩,
    ?_, ?_⟩
  · obtain ⟨eL, heL⟩ := hL
    refine ⟨eL.trans regEq, fun b t => ?_⟩
    have := heL (ψ.symm b) t
    have h1 : ψe.symm (b ⊗ₜ[k] (1 : B'ᵐᵒᵖ)) = ψ.symm b ⊗ₜ[k] (1 : A'ᵐᵒᵖ) := by
      change ψ.symm b ⊗ₜ[k] ψop.symm 1 = _; rw [map_one]
    change regEq (eL (ψe.symm (b ⊗ₜ[k] 1) • t)) = (b ⊗ₜ[k] (1 : B'ᵐᵒᵖ)) • regEq (eL t)
    rw [h1, this]
    exact congrArg EnvRegular.mk (by change ψ (envActionLinear k A' _ (eL t).val) = envActionLinear k B' _ (ψ (eL t).val); simp [envActionLinear])
  · obtain ⟨eR, heR⟩ := hR
    refine ⟨eR.trans regEq, fun b t => ?_⟩
    have := heR (ψ.symm b) t
    have h1 : ψe.symm ((1 : B') ⊗ₜ[k] MulOpposite.op b) =
        (1 : A') ⊗ₜ[k] MulOpposite.op (ψ.symm b) := by
      change ψ.symm 1 ⊗ₜ[k] MulOpposite.op (ψ.symm b) = _; rw [map_one]
    change regEq (eR (ψe.symm (1 ⊗ₜ[k] MulOpposite.op b) • t)) =
      ((1 : B') ⊗ₜ[k] MulOpposite.op b) • regEq (eR t)
    rw [h1, this]
    exact congrArg EnvRegular.mk (by change ψ (envActionLinear k A' _ (eR t).val) = envActionLinear k B' _ (ψ (eR t).val); simp [envActionLinear])

/-! ## Section 3: Concrete Path Algebra `PAlg k V` for finite acyclic quivers -/

structure QPath (V : Type) [Quiver.{0, 0} V] where
  src : V
  tgt : V
  path : Quiver.Path src tgt

structure QArrow (V : Type) [Quiver.{0, 0} V] where
  src : V
  tgt : V
  arr : src ⟶ tgt

lemma path_length_lt_card {V : Type} [Fintype V] [Quiver.{0, 0} V] (hAcyc : IsAcyclic V)
    {u v : V} (p : Quiver.Path u v) : p.length < Fintype.card V := by
  -- Extract the sequence of p.length + 1 vertices visited by p, and split if two coincide
  have hsplit : ∀ {a b : V} (q : Quiver.Path a b) (i : ℕ), i ≤ q.length →
      ∃ (w : V) (q₁ : Quiver.Path a w) (q₂ : Quiver.Path w b),
        q₁.comp q₂ = q ∧ q₁.length = i := by
    intro a b q
    induction q with
    | nil =>
      intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst this
      exact ⟨a, .nil, .nil, rfl, rfl⟩
    | @cons b c q e ih =>
      intro i hi
      rw [Quiver.Path.length_cons] at hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact ⟨c, q.cons e, .nil, rfl, rfl⟩
      · obtain ⟨w, q₁, q₂, hcomp, hlen⟩ := ih i (Nat.lt_succ_iff.mp hlt)
        exact ⟨w, q₁, q₂.cons e, by rw [Quiver.Path.comp_cons, hcomp], hlen⟩
  by_contra hge
  push Not at hge
  let vtx : Fin (p.length + 1) → V := fun i =>
    (hsplit p i.1 (Nat.lt_succ_iff.mp i.2)).choose
  have hnotinj : ¬ Function.Injective vtx := fun hinj => by
    have := Fintype.card_le_of_injective vtx hinj
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hij_ne.symm))
  obtain ⟨pj1, pj2, hpj_comp, hlenj⟩ := (hsplit p j.1 (Nat.lt_succ_iff.mp j.2)).choose_spec
  set wj := vtx j
  obtain ⟨wi, r₁, r₂, hrcomp, hleni⟩ := hsplit pj1 i.1 (by omega)
  -- Show wi = vtx i by uniqueness of prefix of length i!
  have hprefix_eq : ∀ {a b w₁ w₂ : V} (a₁ : Quiver.Path a w₁) (b₁ : Quiver.Path w₁ b)
      (a₂ : Quiver.Path a w₂) (b₂ : Quiver.Path w₂ b),
      a₁.comp b₁ = a₂.comp b₂ → a₁.length = a₂.length → w₁ = w₂ := by
    intro a b w₁ w₂ a₁ b₁
    induction b₁ with
    | nil =>
      intro a₂ b₂ hcomp hlen
      have hlen2 : b₂.length = 0 := by
        have : a₁.length = (a₂.comp b₂).length := congrArg Quiver.Path.length hcomp
        rw [Quiver.Path.length_comp] at this
        omega
      cases b₂ with
      | nil => rfl
      | cons b₂' e => simp at hlen2
    | @cons c d b₁' e₁ ih =>
      intro a₂ b₂ hcomp hlen
      cases b₂ with
      | nil =>
        have : (a₁.comp (b₁'.cons e₁)).length = a₂.length := congrArg Quiver.Path.length hcomp
        simp only [Quiver.Path.comp_cons, Quiver.Path.length_cons,
          Quiver.Path.length_comp] at this
        omega
      | @cons c' _ b₂' e₂ =>
        change (a₁.comp b₁').cons e₁ = (a₂.comp b₂').cons e₂ at hcomp
        have hpair : (⟨c, a₁.comp b₁'⟩ : Σ x : V, Quiver.Path a x) = ⟨c', a₂.comp b₂'⟩ := by
          have := congrArg (fun q : Quiver.Path a d =>
            match q with
            | .nil => (⟨a, .nil⟩ : Σ x : V, Quiver.Path a x)
            | @Quiver.Path.cons _ _ _ x _ r _ => ⟨x, r⟩) hcomp
          exact this
        have hc : c = c' := congrArg Sigma.fst hpair
        subst hc
        have hcomp' : a₁.comp b₁' = a₂.comp b₂' := eq_of_heq (Sigma.mk.inj hpair).2
        exact ih a₂ b₂' hcomp' hlen
  have hi_spec := (hsplit p i.1 (Nat.lt_succ_iff.mp i.2)).choose_spec
  obtain ⟨pi1, pi2, hpi_comp, hleni'⟩ := hi_spec
  have hwi : wi = vtx i := hprefix_eq r₁ (r₂.comp pj2) pi1 pi2
    (by rw [← Quiver.Path.comp_assoc, hrcomp, hpj_comp, hpi_comp]) (by omega)
  have hlen_r2 : r₂.length = j.1 - i.1 := by
    have := congrArg Quiver.Path.length hrcomp
    rw [Quiver.Path.length_comp] at this
    omega
  have hwi_wj : wi = wj := hwi.trans hij_eq
  cases hwi_wj
  have h0 := hAcyc _ r₂
  omega

lemma finite_path_of_acyclic {V : Type} [Fintype V] [Quiver.{0, 0} V]
    [∀ u v : V, Fintype (u ⟶ v)] (hAcyc : IsAcyclic V) :
    Finite (QPath V) := by
  have hbdd : ∀ n : ℕ, Finite { p : QPath V // p.path.length = n } := by
    intro n
    induction n with
    | zero =>
      refine Finite.of_injective (fun x : { p : QPath V // p.path.length = 0 } => x.1.src) ?_
      rintro ⟨⟨u₁, v₁, p₁⟩, h₁⟩ ⟨⟨u₂, v₂, p₂⟩, h₂⟩ (huv : u₁ = u₂)
      subst huv
      cases p₁ with
      | nil =>
        cases p₂ with
        | nil => rfl
        | cons _ _ => simp at h₂
      | cons _ _ => simp at h₁
    | succ n ih =>
      have := ih
      let step : (Σ x : { p : QPath V // p.path.length = n }, Σ w : V, (x.1.tgt ⟶ w)) →
          { p : QPath V // p.path.length = n + 1 } :=
        fun ⟨⟨⟨u, v, p⟩, hp⟩, ⟨w, e⟩⟩ =>
          ⟨⟨u, w, p.cons e⟩, by simp [hp]⟩
      refine Finite.of_surjective step ?_
      rintro ⟨⟨u, w, p⟩, hp⟩
      cases p with
      | nil => simp at hp
      | @cons v _ p' e =>
        simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hp
        exact ⟨⟨⟨⟨u, v, p'⟩, hp⟩, ⟨w, e⟩⟩, rfl⟩
  let toSigma : QPath V → Σ n : Fin (Fintype.card V), { p : QPath V // p.path.length = n.1 } :=
    fun p => ⟨⟨p.path.length, path_length_lt_card hAcyc p.path⟩, ⟨p, rfl⟩⟩
  have : ∀ n : Fin (Fintype.card V), Finite { p : QPath V // p.path.length = n.1 } :=
    fun n => hbdd n.1
  exact Finite.of_injective toSigma fun p₁ p₂ h => by
    have := congrArg (fun z : Σ n : Fin (Fintype.card V),
      { p : QPath V // p.path.length = n.1 } => z.2.1) h
    exact this

noncomputable abbrev qpathFintype (V : Type) [Fintype V] [Quiver.{0, 0} V]
    [∀ u v : V, Fintype (u ⟶ v)] (hAcyc : IsAcyclic V) : Fintype (QPath V) :=
  @Fintype.ofFinite _ (finite_path_of_acyclic hAcyc)

noncomputable abbrev pathFintype {V : Type} [Fintype V] [Quiver.{0, 0} V]
    [∀ u v : V, Fintype (u ⟶ v)] (hAcyc : IsAcyclic V) (u v : V) :
    Fintype (Quiver.Path u v) := by
  haveI : Finite (QPath V) := finite_path_of_acyclic hAcyc
  haveI : Finite (Quiver.Path u v) :=
    Finite.of_injective (fun p : Quiver.Path u v => (⟨u, v, p⟩ : QPath V)) fun p₁ p₂ h => by
      cases h; rfl
  exact Fintype.ofFinite _

/-- Concrete path algebra on `QPath V →₀ k`, with `δ p * δ q = δ (q.comp p)` when `q.tgt = p.src`. -/
def PAlg (k V : Type) [Field k] [Quiver.{0, 0} V] : Type :=
  QPath V →₀ k

instance instFunLikePAlg (k V : Type) [Field k] [Quiver.{0, 0} V] :
    FunLike (PAlg k V) (QPath V) k :=
  inferInstanceAs (FunLike (QPath V →₀ k) (QPath V) k)

noncomputable instance (k V : Type) [Field k] [Quiver.{0, 0} V] : AddCommGroup (PAlg k V) :=
  inferInstanceAs (AddCommGroup (QPath V →₀ k))

noncomputable instance (k V : Type) [Field k] [Quiver.{0, 0} V] : Module k (PAlg k V) :=
  inferInstanceAs (Module k (QPath V →₀ k))

noncomputable def pSingle {k V : Type} [Field k] [Quiver.{0, 0} V] (p : QPath V) (c : k) : PAlg k V :=
  Finsupp.single p c

@[simp] lemma palg_zero_apply {k V : Type} [Field k] [Quiver.{0, 0} V] (p : QPath V) :
    (0 : PAlg k V) p = 0 := rfl
@[simp] lemma palg_add_apply {k V : Type} [Field k] [Quiver.{0, 0} V]
    (x y : PAlg k V) (p : QPath V) : (x + y) p = x p + y p := rfl
@[simp] lemma palg_sub_apply {k V : Type} [Field k] [Quiver.{0, 0} V]
    (x y : PAlg k V) (p : QPath V) : (x - y) p = x p - y p := rfl
@[simp] lemma palg_neg_apply {k V : Type} [Field k] [Quiver.{0, 0} V]
    (x : PAlg k V) (p : QPath V) : (-x) p = -x p := rfl
@[simp] lemma palg_smul_apply {k V : Type} [Field k] [Quiver.{0, 0} V]
    (c : k) (x : PAlg k V) (p : QPath V) : (c • x) p = c * x p := rfl
lemma palg_ext {k V : Type} [Field k] [Quiver.{0, 0} V] {x y : PAlg k V}
    (h : ∀ p, x p = y p) : x = y := Finsupp.ext h
@[simp] lemma palg_sum_apply {k V : Type} [Field k] [Quiver.{0, 0} V] {ι : Type*}
    (s : Finset ι) (f : ι → PAlg k V) (p : QPath V) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  exact Finset.induction_on s rfl fun a t ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, palg_add_apply, ih]

lemma pSingle_zero {k V : Type} [Field k] [Quiver.{0, 0} V] (p : QPath V) : pSingle (k := k) p 0 = 0 := Finsupp.single_zero p
@[simp] lemma pSingle_add {k V : Type} [Field k] [Quiver.{0, 0} V] (p : QPath V) (a b : k) : pSingle (k := k) p (a + b) = pSingle p a + pSingle p b := Finsupp.single_add p a b
@[simp] lemma smul_pSingle {k V : Type} [Field k] [Quiver.{0, 0} V] (c : k) (p : QPath V) (a : k) : c • pSingle (k := k) p a = pSingle p (c * a) := by
  change c • Finsupp.single p a = Finsupp.single p (c * a)
  rw [Finsupp.smul_single, smul_eq_mul]

section PAlgRing

variable {k V : Type} [Field k] [Quiver.{0, 0} V]

noncomputable def qpathMul (p q : QPath V) : PAlg k V :=
  @dite _ (q.tgt = p.src) (Classical.propDecidable _)
    (fun h => pSingle ⟨q.src, p.tgt, (h ▸ q.path).comp p.path⟩ 1)
    (fun _ => 0)

noncomputable def palgMul (x y : PAlg k V) : PAlg k V :=
  let xf : QPath V →₀ k := x
  let yf : QPath V →₀ k := y
  xf.sum fun p a => yf.sum fun q b => (a * b) • qpathMul (k := k) p q

lemma palgMul_single_single (p q : QPath V) (a b : k) :
    palgMul (pSingle p a) (pSingle q b) = (a * b) • qpathMul (k := k) p q := by
  let fq : QPath V →₀ k := Finsupp.single q b
  let fp : QPath V →₀ k := Finsupp.single p a
  have hz : (fq.sum fun q' b' => ((0 : k) * b') • qpathMul (k := k) p q') = (0 : PAlg k V) :=
    Finset.sum_eq_zero fun q' _ => by dsimp only; rw [zero_mul, zero_smul]
  show (fp.sum fun p' a' => fq.sum fun q' b' => (a' * b') • qpathMul (k := k) p' q') = _
  rw [Finsupp.sum_single_index hz,
      Finsupp.sum_single_index (by rw [mul_zero, zero_smul])]

lemma palgMul_zero_left (y : PAlg k V) : palgMul (0 : PAlg k V) y = 0 := by
  let yf : QPath V →₀ k := y
  show ((0 : QPath V →₀ k).sum fun p a => yf.sum fun q b => (a * b) • qpathMul (k := k) p q) = 0
  exact Finsupp.sum_zero_index

lemma palgMul_add_left (x₁ x₂ y : PAlg k V) :
    palgMul (x₁ + x₂) y = palgMul x₁ y + palgMul x₂ y := by
  let xf₁ : QPath V →₀ k := x₁; let xf₂ : QPath V →₀ k := x₂; let yf : QPath V →₀ k := y
  show ((xf₁ + xf₂).sum fun p a => yf.sum fun q b => (a * b) • qpathMul (k := k) p q) = _
  exact Finsupp.sum_add_index'
    (fun p => Finset.sum_eq_zero (M := PAlg k V) fun _ _ => by dsimp only; rw [zero_mul, zero_smul])
    (fun p a₁ a₂ => by
      change (∑ q ∈ yf.support, ((a₁ + a₂) * yf q) • qpathMul (k := k) p q) =
        (∑ q ∈ yf.support, (a₁ * yf q) • qpathMul p q) +
        (∑ q ∈ yf.support, (a₂ * yf q) • qpathMul p q)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [add_mul, add_smul])

lemma palgMul_zero_right (x : PAlg k V) : palgMul x (0 : PAlg k V) = 0 := by
  let xf : QPath V →₀ k := x
  show (xf.sum fun p a => (0 : QPath V →₀ k).sum fun q b => (a * b) • qpathMul (k := k) p q) = 0
  exact Finset.sum_eq_zero fun _ _ => Finsupp.sum_zero_index

lemma palgMul_add_right (x y₁ y₂ : PAlg k V) :
    palgMul x (y₁ + y₂) = palgMul x y₁ + palgMul x y₂ := by
  let xf : QPath V →₀ k := x; let yf₁ : QPath V →₀ k := y₁; let yf₂ : QPath V →₀ k := y₂
  have hterm : ∀ (p : QPath V) (a : k),
      ((yf₁ + yf₂).sum fun q b => (a * b) • qpathMul (k := k) p q) =
        (yf₁.sum fun q b => (a * b) • qpathMul (k := k) p q) +
        (yf₂.sum fun q b => (a * b) • qpathMul (k := k) p q) := fun p a =>
    Finsupp.sum_add_index' (fun _ => by rw [mul_zero, zero_smul])
      (fun _ _ _ => by rw [mul_add, add_smul])
  change (∑ p ∈ xf.support, (yf₁ + yf₂).sum fun q b => (xf p * b) • qpathMul (k := k) p q) =
    (∑ p ∈ xf.support, yf₁.sum fun q b => (xf p * b) • qpathMul p q) +
    (∑ p ∈ xf.support, yf₂.sum fun q b => (xf p * b) • qpathMul p q)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => hterm p (xf p)

lemma palgMul_smul_left (c : k) (x y : PAlg k V) :
    palgMul (c • x) y = c • palgMul x y := by
  let xf : QPath V →₀ k := x; let yf : QPath V →₀ k := y
  show ((c • xf).sum fun p a => yf.sum fun q b => (a * b) • qpathMul (k := k) p q) = _
  rw [Finsupp.sum_smul_index' (fun p => Finset.sum_eq_zero (M := PAlg k V) fun _ _ => by
    dsimp only; rw [zero_mul, zero_smul])]
  change (∑ p ∈ xf.support, ∑ q ∈ yf.support, ((c * xf p) * yf q) • qpathMul (k := k) p q) =
    c • ∑ p ∈ xf.support, ∑ q ∈ yf.support, (xf p * yf q) • qpathMul p q
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

lemma palgMul_smul_right (c : k) (x y : PAlg k V) :
    palgMul x (c • y) = c • palgMul x y := by
  let xf : QPath V →₀ k := x; let yf : QPath V →₀ k := y
  have hterm : ∀ (p : QPath V) (a : k),
      ((c • yf).sum fun q b => (a * b) • qpathMul (k := k) p q) =
        c • yf.sum fun q b => (a * b) • qpathMul (k := k) p q := fun p a => by
    rw [Finsupp.sum_smul_index' (fun _ => by rw [mul_zero, zero_smul])]
    change (∑ q ∈ yf.support, (a * (c * yf q)) • qpathMul (k := k) p q) =
      c • ∑ q ∈ yf.support, (a * yf q) • qpathMul p q
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun q _ => by congr 1; ring
  change (∑ p ∈ xf.support, (c • yf).sum fun q b => (xf p * b) • qpathMul (k := k) p q) =
    c • ∑ p ∈ xf.support, yf.sum fun q b => (xf p * b) • qpathMul p q
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => hterm p (xf p)

lemma qpathMul_assoc (p₁ p₂ p₃ : QPath V) :
    palgMul (qpathMul (k := k) p₁ p₂) (pSingle p₃ 1) =
    palgMul (pSingle p₁ 1) (qpathMul (k := k) p₂ p₃) := by
  rcases p₁ with ⟨u₁, v₁, q₁⟩
  rcases p₂ with ⟨u₂, v₂, q₂⟩
  rcases p₃ with ⟨u₃, v₃, q₃⟩
  by_cases h12 : v₂ = u₁ <;> by_cases h23 : v₃ = u₂
  · subst h12; subst h23
    simp [qpathMul, palgMul_single_single, Quiver.Path.comp_assoc]
  · simp [qpathMul, h12, h23, palgMul_single_single, palgMul_zero_right]
  · simp [qpathMul, h12, h23, palgMul_single_single, palgMul_zero_left]
  · simp [qpathMul, h12, h23, palgMul_zero_left, palgMul_zero_right]

lemma palg_ind {motive : PAlg k V → Prop} (h0 : motive 0)
    (hadd : ∀ x y : PAlg k V, motive x → motive y → motive (x + y))
    (hs : ∀ (p : QPath V) (c : k), motive (pSingle p c)) (x : PAlg k V) : motive x :=
  Finsupp.induction_linear (x : QPath V →₀ k) h0 hadd hs

lemma palgMul_assoc (x y z : PAlg k V) :
    palgMul (palgMul x y) z = palgMul x (palgMul y z) := by
  refine palg_ind (motive := fun x => palgMul (palgMul x y) z = palgMul x (palgMul y z)) (x := x) (by simp [palgMul_zero_left])
    (fun _ _ h₁ h₂ => by rw [palgMul_add_left, palgMul_add_left, palgMul_add_left, h₁, h₂])
    fun p₁ a₁ => ?_
  refine palg_ind (motive := fun y => palgMul (palgMul (pSingle p₁ a₁) y) z = palgMul (pSingle p₁ a₁) (palgMul y z)) (x := y) (by simp [palgMul_zero_left, palgMul_zero_right])
    (fun _ _ h₁ h₂ => by
      rw [palgMul_add_right, palgMul_add_left, palgMul_add_left, palgMul_add_right, h₁, h₂])
    fun p₂ a₂ => ?_
  refine palg_ind (motive := fun z => palgMul (palgMul (pSingle p₁ a₁) (pSingle p₂ a₂)) z = palgMul (pSingle p₁ a₁) (palgMul (pSingle p₂ a₂) z)) (x := z) (by simp [palgMul_zero_right])
    (fun _ _ h₁ h₂ => by rw [palgMul_add_right, palgMul_add_right, palgMul_add_right, h₁, h₂])
    fun p₃ a₃ => ?_
  have hs : ∀ (p : QPath V) (a : k), (pSingle p a : PAlg k V) = a • pSingle p 1 := fun p a => by
    rw [smul_pSingle, mul_one]
  rw [hs p₁ a₁, hs p₂ a₂, hs p₃ a₃]
  simp only [palgMul_smul_left, palgMul_smul_right, smul_smul,
    palgMul_single_single, one_mul, one_smul, qpathMul_assoc]
  congr 1; ring

noncomputable def pVert (v : V) : PAlg k V :=
  pSingle ⟨v, v, Quiver.Path.nil⟩ 1

noncomputable def pArr {u v : V} (a : u ⟶ v) : PAlg k V :=
  pSingle ⟨u, v, Quiver.Path.nil.cons a⟩ 1

lemma palgMul_pVert_left (w : V) (p : QPath V) (c : k) :
    palgMul (pVert (k := k) w) (pSingle p c) =
      @ite _ (p.tgt = w) (Classical.propDecidable _) (pSingle p c) 0 := by
  rcases p with ⟨u, v, q⟩
  rw [pVert, palgMul_single_single, one_mul]
  by_cases h : v = w
  · subst h; simp [qpathMul]
  · simp [qpathMul, h]

lemma palgMul_pVert_right (p : QPath V) (c : k) (w : V) :
    palgMul (pSingle p c) (pVert (k := k) w) =
      @ite _ (w = p.src) (Classical.propDecidable _) (pSingle p c) 0 := by
  rcases p with ⟨u, v, q⟩
  rw [pVert, palgMul_single_single, mul_one]
  by_cases h : w = u
  · subst h; simp [qpathMul, Quiver.Path.nil_comp]
  · simp [qpathMul, h]

variable [Fintype V]

noncomputable def palgOne : PAlg k V :=
  ∑ v : V, pVert v

lemma palgOne_mul (x : PAlg k V) : palgMul palgOne x = x := by
  classical
  refine palg_ind (motive := fun x => palgMul palgOne x = x) (x := x) (palgMul_zero_right _)
    (fun _ _ h₁ h₂ => by rw [palgMul_add_right, h₁, h₂]) fun p a => ?_
  have : ∀ s : Finset V,
      palgMul (∑ w ∈ s, pVert (k := k) w) (pSingle p a) =
        if p.tgt ∈ s then pSingle p a else 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [palgMul_zero_left]
    | @insert w s hws ih =>
      rw [Finset.sum_insert hws, palgMul_add_left, ih, palgMul_pVert_left]
      by_cases h : p.tgt = w <;> simp [h, hws]
  simpa [palgOne] using this Finset.univ

lemma palgMul_one (x : PAlg k V) : palgMul x palgOne = x := by
  classical
  refine palg_ind (motive := fun x => palgMul x palgOne = x) (x := x) (palgMul_zero_left _)
    (fun _ _ h₁ h₂ => by rw [palgMul_add_left, h₁, h₂]) fun p a => ?_
  have : ∀ s : Finset V,
      palgMul (pSingle p a) (∑ w ∈ s, pVert (k := k) w) =
        if p.src ∈ s then pSingle p a else 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [palgMul_zero_right]
    | @insert w s hws ih =>
      rw [Finset.sum_insert hws, palgMul_add_right, ih, palgMul_pVert_right]
      by_cases h : w = p.src
      · subst h; simp [hws]
      · simp [h, Ne.symm h]
  simpa [palgOne] using this Finset.univ

noncomputable instance instRingPAlg : Ring (PAlg k V) :=
  { (inferInstance : AddCommGroup (PAlg k V)) with
    mul := palgMul
    one := palgOne
    zero_mul := palgMul_zero_left
    mul_zero := palgMul_zero_right
    left_distrib := palgMul_add_right
    right_distrib := palgMul_add_left
    mul_assoc := palgMul_assoc
    one_mul := palgOne_mul
    mul_one := palgMul_one }

noncomputable instance instAlgebraPAlg : Algebra k (PAlg k V) :=
  Algebra.ofModule palgMul_smul_left palgMul_smul_right

lemma pVert_idem (v : V) : (pVert (k := k) v) * pVert v = pVert v := by
  change palgMul _ _ = _; simp [pVert, palgMul_single_single, qpathMul]

lemma pVert_orth {u v : V} (h : u ≠ v) : (pVert (k := k) u) * pVert v = 0 := by
  change palgMul _ _ = _; simp [pVert, palgMul_single_single, qpathMul, h.symm]

lemma pVert_mul_pArr {u v : V} (a : u ⟶ v) : pVert (k := k) v * pArr a = pArr a := by
  change palgMul _ _ = _; simp [pArr, palgMul_pVert_left]

lemma pArr_mul_pVert {u v : V} (a : u ⟶ v) : pArr (k := k) a * pVert u = pArr a := by
  change palgMul _ _ = _; simp [pArr, palgMul_pVert_right]

private def evalPathAux (mkG : PathGen V → PathAlg k V) :
    {u v : V} → Quiver.Path u v → PathAlg k V
  | u, _, .nil => mkG (Sum.inl u)
  | _, _, .cons p' a => mkG (Sum.inr ⟨_, _, a⟩) * evalPathAux mkG p'

/-- The path algebra `PathAlg k V` is canonically `k`-algebra isomorphic to `PAlg k V`. -/
noncomputable def pathAlgEquiv : PathAlg k V ≃ₐ[k] PAlg k V := by
  let gen : PathGen V → PAlg k V
    | Sum.inl v => pVert v
    | Sum.inr ⟨_, _, a⟩ => pArr a
  let toFree : FreeAlgebra k (PathGen V) →ₐ[k] PAlg k V := FreeAlgebra.lift k gen
  have hrel : ∀ {x y}, PathRel k V x y → toFree x = toFree y := by
    intro x y hr
    cases hr with
    | sum_one =>
      simp only [toFree, map_sum, map_one, FreeAlgebra.lift_ι_apply, gen]; rfl
    | idem v =>
      simp only [toFree, map_mul, FreeAlgebra.lift_ι_apply, gen]; exact pVert_idem v
    | orth h =>
      simp only [toFree, map_mul, map_zero, FreeAlgebra.lift_ι_apply, gen]; exact pVert_orth h
    | arrow_left a =>
      simp only [toFree, map_mul, FreeAlgebra.lift_ι_apply, gen]; exact pVert_mul_pArr a
    | arrow_right a =>
      simp only [toFree, map_mul, FreeAlgebra.lift_ι_apply, gen]; exact pArr_mul_pVert a
  let fwd : PathAlg k V →ₐ[k] PAlg k V := RingQuot.liftAlgHom k ⟨toFree, @hrel⟩
  let mkG : PathGen V → PathAlg k V := fun g =>
    RingQuot.mkAlgHom k (PathRel k V) (FreeAlgebra.ι k g)
  have hmk_sum : (∑ v : V, mkG (Sum.inl v)) = 1 := by
    simp only [mkG, ← map_sum, ← map_one (RingQuot.mkAlgHom k (PathRel k V))]
    exact RingQuot.mkAlgHom_rel k PathRel.sum_one
  have hmk_idem : ∀ v : V, mkG (Sum.inl v) * mkG (Sum.inl v) = mkG (Sum.inl v) := fun v => by
    simp only [mkG, ← map_mul]; exact RingQuot.mkAlgHom_rel k (PathRel.idem v)
  have hmk_orth : ∀ {u v : V}, u ≠ v → mkG (Sum.inl u) * mkG (Sum.inl v) = 0 := fun h => by
    simp only [mkG, ← map_mul, ← map_zero (RingQuot.mkAlgHom k (PathRel k V))]
    exact RingQuot.mkAlgHom_rel k (PathRel.orth h)
  have hmk_al : ∀ {u v : V} (a : u ⟶ v),
      mkG (Sum.inl v) * mkG (Sum.inr ⟨u, v, a⟩) = mkG (Sum.inr ⟨u, v, a⟩) := fun a => by
    simp only [mkG, ← map_mul]; exact RingQuot.mkAlgHom_rel k (PathRel.arrow_left a)
  have hmk_ar : ∀ {u v : V} (a : u ⟶ v),
      mkG (Sum.inr ⟨u, v, a⟩) * mkG (Sum.inl u) = mkG (Sum.inr ⟨u, v, a⟩) := fun a => by
    simp only [mkG, ← map_mul]; exact RingQuot.mkAlgHom_rel k (PathRel.arrow_right a)
  have heval_left : ∀ {u v : V} (p : Quiver.Path u v),
      mkG (Sum.inl v) * evalPathAux mkG p = evalPathAux mkG p := by
    intro u v p
    cases p with
    | nil => simpa [evalPathAux] using hmk_idem u
    | cons p' a => simp only [evalPathAux, ← mul_assoc, hmk_al]
  have heval_right : ∀ {u v : V} (p : Quiver.Path u v),
      evalPathAux mkG p * mkG (Sum.inl u) = evalPathAux mkG p := by
    intro u v p
    induction p with
    | nil => simpa [evalPathAux] using hmk_idem u
    | cons p' a ih => simp only [evalPathAux, mul_assoc, ih]
  have heval_left_ne : ∀ {u v w : V} (p : Quiver.Path u v), w ≠ v →
      mkG (Sum.inl w) * evalPathAux mkG p = 0 := fun p hw => by
    rw [← heval_left p, ← mul_assoc, hmk_orth hw, zero_mul]
  have heval_comp : ∀ {u v w : V} (q : Quiver.Path u v) (p : Quiver.Path v w),
      evalPathAux mkG p * evalPathAux mkG q = evalPathAux mkG (q.comp p) := by
    intro u v w q p
    induction p with
    | nil => simpa [evalPathAux] using heval_left q
    | cons p' a ih => simp only [evalPathAux, Quiver.Path.comp_cons, mul_assoc, ih]
  let bwd : PAlg k V →ₗ[k] PathAlg k V :=
    Finsupp.linearCombination k fun p : QPath V => evalPathAux mkG p.path
  have hfwd_mkG : ∀ g : PathGen V, fwd (mkG g) = gen g := fun g => by
    simp only [fwd, mkG, RingQuot.liftAlgHom_mkAlgHom_apply, toFree, FreeAlgebra.lift_ι_apply]
  have hfwd_eval : ∀ {u v : V} (p : Quiver.Path u v),
      fwd (evalPathAux mkG p) = pSingle ⟨u, v, p⟩ 1 := by
    intro u v p
    induction p with
    | nil => simp only [evalPathAux, hfwd_mkG, gen, pVert]
    | cons p' a ih =>
      simp only [evalPathAux, map_mul, hfwd_mkG, gen, ih]
      change palgMul (pArr a) _ = _
      simp [pArr, palgMul_single_single, qpathMul]
  have hbwd_s : ∀ (p : QPath V) (c : k), bwd (pSingle p c) = c • evalPathAux mkG p.path :=
    fun p c => by
      change Finsupp.linearCombination k (fun q : QPath V => evalPathAux mkG q.path)
        (Finsupp.single p c) = _
      exact Finsupp.sum_single_index (zero_smul k _)
  have hright : ∀ x : PAlg k V, fwd (bwd x) = x :=
    palg_ind (by rw [map_zero, map_zero])
      (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
      (fun ⟨u, v, q⟩ c => by
        rw [hbwd_s, AlgHom.map_smul_of_tower, hfwd_eval, smul_pSingle, mul_one])
  have hbwd_mul : ∀ x y : PAlg k V, bwd (x * y) = bwd x * bwd y := fun x y => by
    refine palg_ind (motive := fun x => bwd (x * y) = bwd x * bwd y) (x := x) (by simp only [zero_mul, map_zero])
      (fun _ _ h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) fun p₁ c₁ => ?_
    refine palg_ind (motive := fun y => bwd (pSingle p₁ c₁ * y) = bwd (pSingle p₁ c₁) * bwd y) (x := y) (by simp only [mul_zero, map_zero])
      (fun _ _ h₁ h₂ => by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) fun p₂ c₂ => ?_
    rcases p₁ with ⟨u₁, v₁, q₁⟩
    rcases p₂ with ⟨u₂, v₂, q₂⟩
    change bwd (palgMul _ _) = _
    rw [palgMul_single_single, map_smul bwd, hbwd_s, hbwd_s, smul_mul_smul_comm]
    congr 1
    by_cases h : v₂ = u₁
    · subst h
      have hqm : qpathMul (k := k) ⟨v₂, v₁, q₁⟩ ⟨u₂, v₂, q₂⟩ =
          pSingle ⟨u₂, v₁, q₂.comp q₁⟩ 1 := by simp [qpathMul]
      rw [hqm, hbwd_s, one_smul, heval_comp]
    · have hqm : qpathMul (k := k) ⟨u₁, v₁, q₁⟩ ⟨u₂, v₂, q₂⟩ = 0 := by simp [qpathMul, h]
      rw [hqm, map_zero bwd, ← heval_right q₁, mul_assoc, heval_left_ne q₂ (Ne.symm h), mul_zero]
  have hbwd_one : bwd 1 = 1 := by
    change bwd (∑ v : V, pVert (k := k) v) = 1
    rw [map_sum]
    have : ∀ v : V, bwd (pVert v) = mkG (Sum.inl v) := fun v => by
      rw [pVert, hbwd_s, one_smul]; simp [evalPathAux]
    simp_rw [this]; exact hmk_sum
  let bwdAlg : PAlg k V →ₐ[k] PathAlg k V := AlgHom.ofLinearMap bwd hbwd_one hbwd_mul
  have hleft : ∀ z : PathAlg k V, bwdAlg (fwd z) = z := by
    have hcomp : bwdAlg.comp fwd = AlgHom.id k (PathAlg k V) := by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext g
      show bwd (fwd (mkG g)) = mkG g
      rw [hfwd_mkG]
      cases g with
      | inl v =>
        change bwd (pVert v) = mkG (Sum.inl v)
        rw [pVert, hbwd_s, one_smul]; simp [evalPathAux]
      | inr a =>
        rcases a with ⟨u, v, e⟩
        change bwd (pArr e) = mkG (Sum.inr ⟨u, v, e⟩)
        rw [pArr, hbwd_s, one_smul]; simp only [evalPathAux]
        exact hmk_ar e
    exact fun z => congrArg (fun h : PathAlg k V →ₐ[k] PathAlg k V => h z) hcomp
  exact AlgEquiv.ofAlgHom fwd bwdAlg (AlgHom.ext hright) (AlgHom.ext hleft)

end PAlgRing


/-! ## Section 4: Idempotent projectives, Happel–Bar presentation, and concrete `BarTau` -/

section IdemProjectives

structure LeftIdem (R : Type) [Ring R] (ε : R) : Type where
  val : R
  prop : val * ε = val

lemma LeftIdem.ext {R : Type} [Ring R] {ε : R} {a b : LeftIdem R ε} (h : a.1 = b.1) : a = b := by
  cases a; cases b; cases h; rfl

instance (R : Type) [Ring R] (ε : R) : AddCommGroup (LeftIdem R ε) where
  add x y := ⟨x.1 + y.1, by rw [add_mul, x.2, y.2]⟩
  add_assoc a b c := LeftIdem.ext (add_assoc a.1 b.1 c.1)
  zero := ⟨0, zero_mul ε⟩
  zero_add a := LeftIdem.ext (zero_add a.1)
  add_zero a := LeftIdem.ext (add_zero a.1)
  nsmul n a := ⟨n • a.1, by rw [nsmul_eq_mul, mul_assoc, a.2, ← nsmul_eq_mul]⟩
  nsmul_zero a := LeftIdem.ext (zero_nsmul a.1)
  nsmul_succ n a := LeftIdem.ext (succ_nsmul a.1 n)
  neg a := ⟨-a.1, by rw [neg_mul, a.2]⟩
  zsmul z a := ⟨z • a.1, by rw [zsmul_eq_mul, mul_assoc, a.2, ← zsmul_eq_mul]⟩
  zsmul_zero' a := LeftIdem.ext (zero_zsmul a.1)
  zsmul_succ' n a := LeftIdem.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := LeftIdem.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := LeftIdem.ext (neg_add_cancel a.1)
  add_comm a b := LeftIdem.ext (add_comm a.1 b.1)

instance (R : Type) [Ring R] (ε : R) : Module R (LeftIdem R ε) where
  smul r x := ⟨r * x.1, by rw [mul_assoc, x.2]⟩
  one_smul x := LeftIdem.ext (one_mul x.1)
  mul_smul r s x := LeftIdem.ext (mul_assoc r s x.1)
  smul_zero r := LeftIdem.ext (mul_zero r)
  smul_add r x y := LeftIdem.ext (mul_add r x.1 y.1)
  add_smul r s x := LeftIdem.ext (add_mul r s x.1)
  zero_smul x := LeftIdem.ext (zero_mul x.1)

instance (k R : Type) [Field k] [Ring R] [Algebra k R] (ε : R) : Module k (LeftIdem R ε) :=
  Module.compHom (LeftIdem R ε) (algebraMap k R)

instance (k R : Type) [Field k] [Ring R] [Algebra k R] (ε : R) :
    IsScalarTower k R (LeftIdem R ε) :=
  ⟨fun c r x => LeftIdem.ext (by
    change (c • r) * x.1 = algebraMap k R c * (r * x.1)
    rw [Algebra.smul_def, mul_assoc])⟩

lemma leftIdem_finite {R : Type} [Ring R] {ε : R} (hε : ε * ε = ε) :
    Module.Finite R (LeftIdem R ε) := by
  let g : LeftIdem R ε := ⟨ε, hε⟩
  refine ⟨⟨{g}, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have : (⟨x, hx⟩ : LeftIdem R ε) = x • g := LeftIdem.ext hx.symm
  rw [this]
  exact Submodule.smul_mem _ x (Submodule.subset_span (by simp))

lemma pi_projective {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, Module.Projective R (M i)) : Module.Projective R (∀ i, M i) :=
  Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
    have lift_i : ∀ i : ι, ∃ s : M i →ₗ[R] E, f.comp s = g.comp (LinearMap.single R M i) :=
      fun i => by
        have := h i
        exact Module.projective_lifting_property f (g.comp (LinearMap.single R M i)) hf
    choose s hs using lift_i
    refine ⟨{ toFun := fun x => ∑ i : ι, s i (x i)
              map_add' := fun x y => by simp [← Finset.sum_add_distrib]
              map_smul' := fun r x => by simp [Finset.smul_sum] },
      LinearMap.ext fun x => ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    have hsi : ∀ i, f (s i (x i)) = g (Pi.single i (x i)) := fun i =>
      congrArg (fun l : M i →ₗ[R] F => l (x i)) (hs i)
    simp_rw [hsi, ← map_sum]
    congr 1; ext j; simp [Finset.sum_apply]

lemma leftIdem_projective {R : Type} [Ring R] {ε : R} (hε : ε * ε = ε) :
    Module.Projective R (LeftIdem R ε) := by
  let i : LeftIdem R ε →ₗ[R] R :=
    { toFun := LeftIdem.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p : R →ₗ[R] LeftIdem R ε :=
    { toFun := fun r => ⟨r * ε, by rw [mul_assoc, hε]⟩
      map_add' := fun a b => LeftIdem.ext (add_mul a b ε)
      map_smul' := fun s a => LeftIdem.ext (mul_assoc s a ε) }
  exact Module.Projective.of_split i p (LinearMap.ext fun x => LeftIdem.ext x.2)

structure RightIdem (R : Type) [Ring R] (ε : R) : Type where
  val : R
  prop : ε * val = val

lemma RightIdem.ext {R : Type} [Ring R] {ε : R} {a b : RightIdem R ε} (h : a.1 = b.1) : a = b := by
  cases a; cases b; cases h; rfl

instance (R : Type) [Ring R] (ε : R) : AddCommGroup (RightIdem R ε) where
  add x y := ⟨x.1 + y.1, by rw [mul_add, x.2, y.2]⟩
  add_assoc a b c := RightIdem.ext (add_assoc a.1 b.1 c.1)
  zero := ⟨0, mul_zero ε⟩
  zero_add a := RightIdem.ext (zero_add a.1)
  add_zero a := RightIdem.ext (add_zero a.1)
  nsmul n a := ⟨n • a.1, by rw [mul_smul_comm, a.2]⟩
  nsmul_zero a := RightIdem.ext (zero_nsmul a.1)
  nsmul_succ n a := RightIdem.ext (succ_nsmul a.1 n)
  neg a := ⟨-a.1, by rw [mul_neg, a.2]⟩
  zsmul z a := ⟨z • a.1, by rw [mul_smul_comm, a.2]⟩
  zsmul_zero' a := RightIdem.ext (zero_zsmul a.1)
  zsmul_succ' n a := RightIdem.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := RightIdem.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := RightIdem.ext (neg_add_cancel a.1)
  add_comm a b := RightIdem.ext (add_comm a.1 b.1)

instance (R : Type) [Ring R] (ε : R) : Module Rᵐᵒᵖ (RightIdem R ε) where
  smul r y := ⟨y.1 * r.unop, by rw [← mul_assoc, y.2]⟩
  one_smul y := RightIdem.ext (mul_one y.1)
  mul_smul r s y := RightIdem.ext (mul_assoc y.1 s.unop r.unop).symm
  smul_zero r := RightIdem.ext (zero_mul r.unop)
  smul_add r x y := RightIdem.ext (add_mul x.1 y.1 r.unop)
  add_smul r s y := RightIdem.ext (mul_add y.1 r.unop s.unop)
  zero_smul y := RightIdem.ext (mul_zero y.1)

@[simp] lemma LeftIdem.zero_val {R : Type} [Ring R] {ε : R} : (0 : LeftIdem R ε).val = 0 := rfl
@[simp] lemma LeftIdem.add_val {R : Type} [Ring R] {ε : R} (a b : LeftIdem R ε) :
    (a + b).val = a.val + b.val := rfl
@[simp] lemma LeftIdem.neg_val {R : Type} [Ring R] {ε : R} (a : LeftIdem R ε) :
    (-a).val = -a.val := rfl
@[simp] lemma LeftIdem.sub_val {R : Type} [Ring R] {ε : R} (a b : LeftIdem R ε) :
    (a - b).val = a.val - b.val := by
  change (a.val + -b.val) = a.val - b.val; rw [sub_eq_add_neg]
@[simp] lemma LeftIdem.smul_val {R : Type} [Ring R] {ε : R} (r : R) (a : LeftIdem R ε) :
    (r • a).val = r * a.val := rfl
@[simp] lemma LeftIdem.sum_val {R : Type} [Ring R] {ε : R} {ι : Type*}
    (s : Finset ι) (f : ι → LeftIdem R ε) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  exact Finset.induction_on s rfl fun a t ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LeftIdem.add_val, ih]

@[simp] lemma RightIdem.zero_val {R : Type} [Ring R] {ε : R} : (0 : RightIdem R ε).val = 0 := rfl
@[simp] lemma RightIdem.add_val {R : Type} [Ring R] {ε : R} (a b : RightIdem R ε) :
    (a + b).val = a.val + b.val := rfl


def piSingleLeftIdem {R ι : Type} [Ring R] [DecidableEq ι] (ε : ι → R) (i : ι) :
    LeftIdem R (ε i) →ₗ[R] (∀ j : ι, LeftIdem R (ε j)) where
  toFun x := Pi.single (M := fun j => LeftIdem R (ε j)) i x
  map_add' x y := funext fun j => by
    simp only [Pi.add_apply]
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, add_zero]
  map_smul' r x := funext fun j => by
    simp only [RingHom.id_apply, Pi.smul_apply]
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, smul_zero]

lemma piSingleLeftIdem_apply {R ι : Type} [Ring R] [DecidableEq ι]
    (ε : ι → R) (i : ι) (x : LeftIdem R (ε i)) :
    (piSingleLeftIdem ε i x : ∀ j : ι, LeftIdem R (ε j)) =
      Pi.single (M := fun j => LeftIdem R (ε j)) i x := rfl

@[simp] lemma piSingleLeftIdem_same {R ι : Type} [Ring R] [DecidableEq ι]
    (ε : ι → R) (i : ι) (x : LeftIdem R (ε i)) :
    piSingleLeftIdem ε i x i = x := Pi.single_eq_same (M := fun j => LeftIdem R (ε j)) i x

lemma piSingleLeftIdem_of_ne {R ι : Type} [Ring R] [DecidableEq ι]
    (ε : ι → R) {i j : ι} (x : LeftIdem R (ε i)) (h : j ≠ i) :
    piSingleLeftIdem ε i x j = 0 := Pi.single_eq_of_ne (M := fun j => LeftIdem R (ε j)) h x

def homPiLeftIdemEquiv {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]
    (ε : ι → R) (hε : ∀ i, ε i * ε i = ε i) :
    HomToRing R (∀ i : ι, LeftIdem R (ε i)) ≃ₗ[Rᵐᵒᵖ] (∀ i : ι, RightIdem R (ε i)) where
  toFun φ i := ⟨φ.hom (piSingleLeftIdem ε i ⟨ε i, hε i⟩), by
    have hsm := φ.hom.map_smul (ε i) (piSingleLeftIdem ε i ⟨ε i, hε i⟩)
    have heq : ε i • piSingleLeftIdem ε i ⟨ε i, hε i⟩ = piSingleLeftIdem ε i ⟨ε i, hε i⟩ := by
      ext j; simp only [Pi.smul_apply]
      by_cases h : j = i
      · subst h; rw [piSingleLeftIdem_same]; exact LeftIdem.ext (hε j)
      · rw [piSingleLeftIdem_of_ne _ _ h, smul_zero]
    rw [heq] at hsm
    exact hsm.symm⟩
  invFun y := ⟨{ toFun := fun x => ∑ i : ι, (x i).1 * (y i).1
                 map_add' := fun x₁ x₂ => by
                   simp only [Pi.add_apply, ← Finset.sum_add_distrib]
                   exact Finset.sum_congr rfl fun i _ => add_mul (x₁ i).1 (x₂ i).1 (y i).1
                 map_smul' := fun r x => by
                   simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                   exact Finset.sum_congr rfl fun i _ => mul_assoc r (x i).1 (y i).1 }⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := congrArg HomToRing.mk (LinearMap.ext fun x => by
    have hx : x = ∑ i : ι, (x i).1 • piSingleLeftIdem ε i ⟨ε i, hε i⟩ := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · rw [piSingleLeftIdem_same]; exact LeftIdem.ext (x j).2.symm
      · intro i _ hij; rw [piSingleLeftIdem_of_ne _ _ hij.symm, smul_zero]
      · simp
    conv_rhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ.hom.map_smul (x i).1 _).symm)
  right_inv y := funext fun i => RightIdem.ext (by
    change (∑ j : ι, (piSingleLeftIdem ε i ⟨ε i, hε i⟩ j).1 * (y j).1) = (y i).1
    rw [Finset.sum_eq_single i]
    · rw [piSingleLeftIdem_same]; exact (y i).2
    · intro j _ hji; rw [piSingleLeftIdem_of_ne _ _ hji, show (0 : LeftIdem R (ε j)).1 = 0 from rfl, zero_mul]
    · simp)

end IdemProjectives

section BarResolution

variable {k V : Type} [Field k] [Fintype V] [DecidableEq V] [Quiver.{0, 0} V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

instance qarrowFintype : Fintype (QArrow V) :=
  Fintype.ofEquiv (Σ u : V, Σ v : V, (u ⟶ v))
    { toFun := fun ⟨u, v, a⟩ => ⟨u, v, a⟩
      invFun := fun ⟨u, v, a⟩ => ⟨u, v, a⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance qarrowDecEq : DecidableEq (QArrow V) := fun a b =>
  match a, b with
  | ⟨u₁, v₁, e₁⟩, ⟨u₂, v₂, e₂⟩ =>
    if hu : u₁ = u₂ then
      by subst hu; exact if hv : v₁ = v₂ then
        by subst hv; exact if he : e₁ = e₂ then isTrue (by subst he; rfl)
          else isFalse (fun h => he (by cases h; rfl))
        else isFalse (fun h => hv (by cases h; rfl))
    else isFalse (fun h => hu (by cases h; rfl))

/-- Split a path at its first arrow: either `.nil` or `(.nil.cons a).comp p'`. -/
def pathUncons : ∀ {u w : V}, Quiver.Path u w →
    (PLift (u = w)) ⊕ (Σ j : V, (u ⟶ j) × Quiver.Path j w)
  | _, _, .nil => Sum.inl ⟨rfl⟩
  | _, _, .cons p' e =>
    match pathUncons p' with
    | Sum.inl ⟨h⟩ => by cases h; exact Sum.inr ⟨_, e, .nil⟩
    | Sum.inr ⟨j, a, q⟩ => Sum.inr ⟨j, a, q.cons e⟩

omit [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma pathUncons_nil (u : V) :
    pathUncons (Quiver.Path.nil : Quiver.Path u u) = Sum.inl ⟨rfl⟩ := by simp [pathUncons]

omit [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma pathUncons_cons_comp {u j w : V} (a : u ⟶ j) (q : Quiver.Path j w) :
    pathUncons ((Quiver.Path.nil.cons a).comp q) = Sum.inr ⟨j, a, q⟩ := by
  induction q with
  | nil => simp [pathUncons]
  | cons q' e ih => simp only [Quiver.Path.comp_cons, pathUncons, ih]

omit [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma pathUncons_spec {u w : V} (p : Quiver.Path u w) :
    match pathUncons p with
    | Sum.inl ⟨h⟩ => p = h ▸ Quiver.Path.nil
    | Sum.inr ⟨_, a, q⟩ => p = (Quiver.Path.nil.cons a).comp q := by
  induction p with
  | nil => simp [pathUncons]
  | cons p' e ih =>
    simp only [pathUncons]
    cases h : pathUncons p' with
    | inl heq =>
      rcases heq with ⟨rfl⟩
      rw [h] at ih; simp only at ih; rw [ih]; rfl
    | inr tr =>
      rcases tr with ⟨j, a, q⟩
      rw [h] at ih; simp only at ih; rw [ih]; rfl

def pathFirstEquiv (u w : V) :
    Quiver.Path u w ≃ PLift (u = w) ⊕ (Σ j : V, (u ⟶ j) × Quiver.Path j w) where
  toFun := pathUncons
  invFun
    | Sum.inl ⟨h⟩ => h ▸ Quiver.Path.nil
    | Sum.inr ⟨_, a, q⟩ => (Quiver.Path.nil.cons a).comp q
  left_inv p := by
    have hs := pathUncons_spec p
    cases h : pathUncons p with
    | inl heq => rcases heq with ⟨rfl⟩; rw [h] at hs; exact hs.symm
    | inr tr => rcases tr with ⟨j, a, q⟩; rw [h] at hs; exact hs.symm
  right_inv
    | Sum.inl ⟨rfl⟩ => pathUncons_nil _
    | Sum.inr ⟨j, a, q⟩ => pathUncons_cons_comp a q

def pathLastEquiv (u w : V) :
    Quiver.Path u w ≃ PLift (u = w) ⊕ (Σ j : V, Quiver.Path u j × (j ⟶ w)) where
  toFun
    | .nil => Sum.inl ⟨rfl⟩
    | .cons p e => Sum.inr ⟨_, p, e⟩
  invFun
    | Sum.inl ⟨h⟩ => h ▸ Quiver.Path.nil
    | Sum.inr ⟨_, p, e⟩ => p.cons e
  left_inv p := by cases p <;> rfl
  right_inv
    | Sum.inl ⟨rfl⟩ => rfl
    | Sum.inr ⟨_, _, _⟩ => rfl

omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma pSingle_comp {u v w : V} (q : Quiver.Path u v) (p : Quiver.Path v w) :
    (pSingle ⟨v, w, p⟩ 1 : PAlg k V) * pSingle ⟨u, v, q⟩ 1 = pSingle ⟨u, w, q.comp p⟩ 1 := by
  change palgMul _ _ = _
  rw [palgMul_single_single, mul_one, one_smul]; simp [qpathMul]

noncomputable def eps0 (i : V) : EnvAlg k (PAlg k V) :=
  pVert (k := k) i ⊗ₜ[k] MulOpposite.op (pVert (k := k) i)

noncomputable def eps1 (a : QArrow V) : EnvAlg k (PAlg k V) :=
  pVert (k := k) a.tgt ⊗ₜ[k] MulOpposite.op (pVert (k := k) a.src)

omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma eps0_idem (i : V) : eps0 (k := k) i * eps0 i = eps0 i := by
  simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, pVert_idem]

omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma eps1_idem (a : QArrow V) : eps1 (k := k) a * eps1 a = eps1 a := by
  simp [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, pVert_idem]

abbrev BarP0 (k V : Type) [Field k] [Fintype V] [Quiver.{0, 0} V] : Type :=
  ∀ i : V, LeftIdem (EnvAlg k (PAlg k V)) (eps0 (k := k) i)

abbrev BarP1 (k V : Type) [Field k] [Fintype V] [Quiver.{0, 0} V] : Type :=
  ∀ a : QArrow V, LeftIdem (EnvAlg k (PAlg k V)) (eps1 (k := k) a)

noncomputable def barG : BarP0 k V →ₗ[EnvAlg k (PAlg k V)] EnvRegular k (PAlg k V) where
  toFun x := ∑ i : V, (x i).1 • (⟨pVert i⟩ : EnvRegular k (PAlg k V))
  map_add' x y := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul (x i).1 (y i).1 _
  map_smul' r x := by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => mul_smul r (x i).1 (⟨pVert i⟩ : EnvRegular k (PAlg k V))

noncomputable def barFGen (a : QArrow V) : BarP0 k V :=
  piSingleLeftIdem (eps0 (k := k) (V := V)) a.tgt
    ⟨pVert a.tgt ⊗ₜ[k] MulOpposite.op (pArr a.arr), by
      rcases a with ⟨u, v, e⟩
      simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pVert_mul_pArr]⟩ -
  piSingleLeftIdem (eps0 (k := k) (V := V)) a.src
    ⟨pArr a.arr ⊗ₜ[k] MulOpposite.op (pVert a.src), by
      rcases a with ⟨u, v, e⟩
      simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pArr_mul_pVert]⟩

noncomputable def barF : BarP1 k V →ₗ[EnvAlg k (PAlg k V)] BarP0 k V where
  toFun y := ∑ a : QArrow V, (y a).1 • barFGen (k := k) a
  map_add' y₁ y₂ := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => add_smul (y₁ a).1 (y₂ a).1 _
  map_smul' r y := by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun a _ => mul_smul r (y a).1 (barFGen (k := k) a)

omit [Fintype V] [DecidableEq V] [Quiver.{0, 0} V] [∀ u v : V, Fintype (u ⟶ v)]
  [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma envReg_tmul_smul {A : Type} [Ring A] [Algebra k A] (a b x : A) :
    (((a ⊗ₜ[k] MulOpposite.op b : EnvAlg k A) • (⟨x⟩ : EnvRegular k A)).val) = a * x * b := rfl

omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barG_surjective : Function.Surjective (barG (k := k) (V := V)) := by
  classical
  rintro ⟨z⟩
  refine ⟨fun i => ⟨(z * pVert i) ⊗ₜ[k] MulOpposite.op (pVert i), by
    simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      mul_assoc, pVert_idem]⟩, ?_⟩
  apply congrArg EnvRegular.mk
  have hval : ∀ (s : Finset V) (F : V → EnvRegular k (PAlg k V)),
      (∑ i ∈ s, F i).val = ∑ i ∈ s, (F i).val := fun s F => by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, ← ih]; rfl
  change (∑ i : V, ((z * pVert i) ⊗ₜ[k] MulOpposite.op (pVert i)) •
    (⟨pVert i⟩ : EnvRegular k (PAlg k V))).val = z
  rw [hval]
  have hterm : ∀ i : V, (((z * pVert i) ⊗ₜ[k] MulOpposite.op (pVert i)) •
      (⟨pVert i⟩ : EnvRegular k (PAlg k V))).val = z * pVert i := fun i => by
    rw [envReg_tmul_smul (k := k) (A := PAlg k V), mul_assoc, pVert_idem, mul_assoc, pVert_idem]
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_one z


omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barG_piSingle (j : V) (z : LeftIdem (EnvAlg k (PAlg k V)) (eps0 (k := k) j)) :
    barG (piSingleLeftIdem (eps0 (k := k) (V := V)) j z) =
      z.1 • (⟨pVert j⟩ : EnvRegular k (PAlg k V)) := by
  simp only [barG, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · rw [piSingleLeftIdem_same]
  · intro i _ hij; rw [piSingleLeftIdem_of_ne _ _ hij, LeftIdem.zero_val]; exact zero_smul (A := EnvRegular k (PAlg k V)) (EnvAlg k (PAlg k V)) _
  · simp

lemma barF_piSingle (a : QArrow V) (z : LeftIdem (EnvAlg k (PAlg k V)) (eps1 (k := k) a)) :
    barF (piSingleLeftIdem (eps1 (k := k) (V := V)) a z) = z.1 • barFGen a := by
  simp only [barF, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · rw [piSingleLeftIdem_same]
  · intro b _ hba; rw [piSingleLeftIdem_of_ne _ _ hba, LeftIdem.zero_val]; exact zero_smul (A := BarP0 k V) (EnvAlg k (PAlg k V)) _
  · simp

omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barG_barFGen (a : QArrow V) : barG (barFGen (k := k) a) = 0 := by
  rw [barFGen, map_sub]
  rcases a with ⟨u, v, e⟩
  suffices barG (piSingleLeftIdem (eps0 (k := k) (V := V)) v
      ⟨pVert v ⊗ₜ[k] MulOpposite.op (pArr e), by
        simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          pVert_idem, pVert_mul_pArr]⟩) =
    barG (piSingleLeftIdem (eps0 (k := k) (V := V)) u
      ⟨pArr e ⊗ₜ[k] MulOpposite.op (pVert u), by
        simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          pVert_idem, pArr_mul_pVert]⟩) by
    rw [this, sub_self]
  rw [barG_piSingle (k := k), barG_piSingle (k := k)]
  have hL := envReg_tmul_smul (k := k) (A := PAlg k V) (pVert v) (pArr e) (pVert v)
  have hR := envReg_tmul_smul (k := k) (A := PAlg k V) (pArr e) (pVert u) (pVert u)
  apply congrArg EnvRegular.mk
  change ((pVert v ⊗ₜ[k] MulOpposite.op (pArr e) : EnvAlg k (PAlg k V)) •
      (⟨pVert v⟩ : EnvRegular k (PAlg k V))).val =
    ((pArr e ⊗ₜ[k] MulOpposite.op (pVert u) : EnvAlg k (PAlg k V)) •
      (⟨pVert u⟩ : EnvRegular k (PAlg k V))).val
  rw [hL, hR, pVert_idem, pVert_mul_pArr, mul_assoc, pVert_idem, pArr_mul_pVert]

omit [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barG_comp_barF : (barG (k := k) (V := V)).comp barF = 0 :=
  LinearMap.ext fun y => by
    have hf : barF y = ∑ a : QArrow V, (y a).1 • barFGen a := rfl
    rw [LinearMap.comp_apply, hf, map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [map_smul, barG_barFGen, smul_zero]

noncomputable def envIdemBasis (hAcyc : IsAcyclic V) (x y : V) :
    Module.Basis ({ p : QPath V // p.src = x } × { q : QPath V // q.tgt = y }) k
      (LeftIdem (EnvAlg k (PAlg k V))
        (pVert (k := k) x ⊗ₜ[k] MulOpposite.op (pVert (k := k) y))) := by
  let : Fintype (QPath V) := qpathFintype V hAcyc
  letI : DecidableEq (QPath V) := Classical.decEq _
  let bA : Module.Basis (QPath V) k (PAlg k V) := Finsupp.basisSingleOne
  let bOp : Module.Basis (QPath V) k (PAlg k V)ᵐᵒᵖ :=
    bA.map (MulOpposite.opLinearEquiv k)
  let bE : Module.Basis (QPath V × QPath V) k (EnvAlg k (PAlg k V)) := bA.tensorProduct bOp
  have hmul_eps : ∀ p q : QPath V,
      (bE (p, q)) * (pVert x ⊗ₜ[k] MulOpposite.op (pVert y)) =
        if p.src = x ∧ q.tgt = y then bE (p, q) else 0 := fun p q => by
    have hbE : bE (p, q) = (pSingle p 1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle q 1 : PAlg k V) := by
      rw [Module.Basis.tensorProduct_apply]; rfl
    rw [hbE]
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    change palgMul (pSingle p 1) (pVert x) ⊗ₜ[k]
      MulOpposite.op (palgMul (pVert y) (pSingle q 1)) = _
    rw [palgMul_pVert_right, palgMul_pVert_left]
    by_cases hp : p.src = x <;> by_cases hq : q.tgt = y
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, Ne.symm hp, hq]
    · simp [hp, Ne.symm hp, hq]
  let idx := { p : QPath V // p.src = x } × { q : QPath V // q.tgt = y }
  letI : Fintype idx := @instFintypeProd _ _ (Subtype.fintype _) (Subtype.fintype _)
  let toL : (idx →₀ k) →ₗ[k]
      LeftIdem (EnvAlg k (PAlg k V)) (pVert x ⊗ₜ[k] MulOpposite.op (pVert y)) :=
    Finsupp.linearCombination k fun pq =>
      ⟨bE (pq.1.1, pq.2.1), by rw [hmul_eps, if_pos ⟨pq.1.2, pq.2.2⟩]⟩
  let fromL : LeftIdem (EnvAlg k (PAlg k V)) (pVert x ⊗ₜ[k] MulOpposite.op (pVert y)) →ₗ[k]
      (idx →₀ k) :=
    { toFun := fun z =>
        Finsupp.equivFunOnFinite.symm fun pq => bE.repr z.1 (pq.1.1, pq.2.1)
      map_add' := fun z₁ z₂ => Finsupp.ext fun pq => by
        change bE.repr (z₁.1 + z₂.1) (pq.1.1, pq.2.1) =
          bE.repr z₁.1 (pq.1.1, pq.2.1) + bE.repr z₂.1 (pq.1.1, pq.2.1)
        rw [map_add, Finsupp.add_apply]
      map_smul' := fun c z => Finsupp.ext fun pq => by
        have hcz : (c • z).1 = c • z.1 := (Algebra.smul_def c z.1).symm
        change bE.repr (c • z).1 (pq.1.1, pq.2.1) = c * bE.repr z.1 (pq.1.1, pq.2.1)
        rw [hcz, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  refine Module.Basis.ofRepr
    { toFun := fromL
      invFun := toL
      map_add' := map_add fromL
      map_smul' := map_smul fromL
      left_inv := fun z => LeftIdem.ext (by
        have hz : z.1 = ∑ pq : QPath V × QPath V, bE.repr z.1 pq •
            (bE pq * (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))) := by
          conv_lhs => rw [← z.2, ← bE.sum_repr z.1]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun pq _ => smul_mul_assoc _ _ _
        change (toL (fromL z)).1 = z.1
        have hsub : ∀ (s : Finset idx) (F : idx →
            LeftIdem (EnvAlg k (PAlg k V)) (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))),
            (∑ a ∈ s, F a).1 = ∑ a ∈ s, (F a).1 := fun s F => by
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
        have hval : (toL (fromL z)).1 =
            ∑ pq : idx, bE.repr z.1 (pq.1.1, pq.2.1) • bE (pq.1.1, pq.2.1) := by
          have h1 : toL (fromL z) = ∑ pq : idx, (fromL z) pq •
              (⟨bE (pq.1.1, pq.2.1), by rw [hmul_eps, if_pos ⟨pq.1.2, pq.2.2⟩]⟩ :
                LeftIdem (EnvAlg k (PAlg k V)) (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))) := by
            dsimp only [toL]; rw [Finsupp.linearCombination_apply]
            exact Finsupp.sum_fintype _ _ (fun _ => zero_smul k _)
          have hsmk : ∀ (c : k) (w : LeftIdem (EnvAlg k (PAlg k V))
              (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))), (c • w).1 = c • w.1 :=
            fun c w => (Algebra.smul_def c w.1).symm
          have hfr : ∀ pq : idx, (fromL z) pq = bE.repr z.1 (pq.1.1, pq.2.1) := fun pq => by
            dsimp only [fromL, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.equivFunOnFinite]; rfl
          rw [h1, hsub]
          exact Finset.sum_congr rfl fun pq _ => by rw [hsmk, hfr]
        have hzv := hz
        simp_rw [hmul_eps, smul_ite, smul_zero, ← Finset.sum_filter] at hzv
        rw [hval]; refine Eq.trans ?_ hzv.symm
        refine Finset.sum_bij (fun (pq : idx) _ => (pq.1.1, pq.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro pq _; simp [pq.1.2, pq.2.2]
        · rintro ⟨⟨p₁, _⟩, ⟨q₁, _⟩⟩ _ ⟨⟨p₂, _⟩, ⟨q₂, _⟩⟩ _ h
          cases h; rfl
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
          exact ⟨(⟨p, hpq.1⟩, ⟨q, hpq.2⟩), Finset.mem_univ _, rfl⟩)
      right_inv := fun f => by
        ext pq
        change bE.repr (toL f).1 (pq.1.1, pq.2.1) = f pq
        have hsub : ∀ g : idx →₀ k, (toL g).1 =
            Finsupp.sum g fun ab c => c • bE (ab.1.1, ab.2.1) := fun g =>
          Finsupp.induction_linear g rfl (fun a b h₁ h₂ => by
            rw [map_add, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _),
              ← h₁, ← h₂]; rfl)
            (fun ab c => by
              have : toL (Finsupp.single ab c) = c •
                  (⟨bE (ab.1.1, ab.2.1), by rw [hmul_eps, if_pos ⟨ab.1.2, ab.2.2⟩]⟩ :
                    LeftIdem (EnvAlg k (PAlg k V)) (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))) := by
                dsimp only [toL]; rw [Finsupp.linearCombination_apply]
                exact @Finsupp.sum_single_index idx k (LeftIdem (EnvAlg k (PAlg k V))
                  (pVert x ⊗ₜ[k] MulOpposite.op (pVert y))) _ _ ab c _ (zero_smul k _)
              rw [this, @Finsupp.sum_single_index idx k (EnvAlg k (PAlg k V)) _ _ ab c _
                (zero_smul k _)]
              exact (Algebra.smul_def c _).symm)
        rw [hsub f, map_finsuppSum, Finsupp.sum_apply]
        rw [Finsupp.sum_eq_single pq]
        · simp
        · rintro ⟨⟨p', _⟩, ⟨q', _⟩⟩ _ hne
          simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne (fun h => hne (by cases h; rfl)), mul_zero]
        · simp }

lemma range_barF_eq_ker_barG :
    LinearMap.range (barF (k := k) (V := V)) = LinearMap.ker (barG (k := k) (V := V)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, barG_comp_barF, LinearMap.zero_apply]
  · intro x hx
    -- Note we only need this for acyclic V, wait: even for general V, every element of LeftIdem
    -- is a finite sum of basis tensors!
    let bA : Module.Basis (QPath V) k (PAlg k V) := Finsupp.basisSingleOne
    let bE : Module.Basis (QPath V × QPath V) k (EnvAlg k (PAlg k V)) :=
      bA.tensorProduct (bA.map (MulOpposite.opLinearEquiv k))
    have hstep : ∀ (n : ℕ) (i w qu : V) (p : Quiver.Path i w) (qp : Quiver.Path qu i),
        p.length = n →
        ∃ r ∈ LinearMap.range (barF (k := k) (V := V)),
          piSingleLeftIdem (eps0 (k := k)) i
            ⟨pSingle ⟨i, w, p⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨qu, i, qp⟩ 1), by
              simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
              change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
              simp [palgMul_pVert_right, palgMul_pVert_left]⟩ -
          piSingleLeftIdem (eps0 (k := k)) w
            ⟨pVert w ⊗ₜ[k] MulOpposite.op (pSingle ⟨qu, w, qp.comp p⟩ 1), by
              simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, pVert_idem]
              change _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
              simp [palgMul_pVert_left]⟩ = r := by
      intro n
      induction n with
      | zero =>
        intro i w qu p qp hlen
        cases p with
        | nil => exact ⟨0, zero_mem _, by simp [pVert]⟩
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro i w qu p qp hlen
        have hsp := pathUncons_spec p
        cases hu : pathUncons p with
        | inl heq =>
          rcases heq with ⟨rfl⟩; rw [hu] at hsp; dsimp at hsp; subst hsp; simp at hlen
        | inr tr =>
          rcases tr with ⟨j, a, p'⟩
          rw [hu] at hsp; dsimp at hsp; subst hsp
          simp only [Quiver.Path.length_comp, Quiver.Path.length_cons,
            Quiver.Path.length_nil] at hlen
          have hlen' : p'.length = n := by omega
          obtain ⟨r', hr', heq'⟩ := ih j w qu p' (qp.cons a) hlen'
          let ar : QArrow V := ⟨i, j, a⟩
          let coeff : EnvAlg k (PAlg k V) :=
            pSingle ⟨j, w, p'⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨qu, i, qp⟩ 1)
          let y : BarP1 k V := piSingleLeftIdem (eps1 (k := k)) ar
            ⟨coeff, by
              simp only [coeff, eps1, ar, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
              change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
              rw [palgMul_pVert_right, palgMul_pVert_left]; simp⟩
          have hbarFy : barF y =
              piSingleLeftIdem (eps0 (k := k)) j
                ⟨pSingle ⟨j, w, p'⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨qu, j, qp.cons a⟩ 1), by
                  simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
                  change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
                  rw [palgMul_pVert_right, palgMul_pVert_left]; simp⟩ -
              piSingleLeftIdem (eps0 (k := k)) i
                ⟨pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1 ⊗ₜ[k]
                  MulOpposite.op (pSingle ⟨qu, i, qp⟩ 1), by
                  simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
                  change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
                  rw [palgMul_pVert_right, palgMul_pVert_left]; simp⟩ := by
            rw [barF_piSingle (k := k)]
            simp only [barFGen, smul_sub, ar]
            congr 1
            · ext m; apply LeftIdem.ext
              by_cases hm : m = j
              · subst hm; simp only [Pi.smul_apply, piSingleLeftIdem_same]
                change coeff * (pVert m ⊗ₜ[k] MulOpposite.op (pArr a)) = _
                simp only [coeff, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
                congr 1
                · change palgMul _ _ = _; rw [palgMul_pVert_right]; simp
                · congr 1; exact pSingle_comp qp (Quiver.Path.nil.cons a)
              · simp only [Pi.smul_apply, piSingleLeftIdem_of_ne _ _ hm, smul_zero]
            · ext m; apply LeftIdem.ext
              by_cases hm : m = i
              · subst hm; simp only [Pi.smul_apply, piSingleLeftIdem_same]
                change coeff * (pArr a ⊗ₜ[k] MulOpposite.op (pVert m)) = _
                simp only [coeff, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
                congr 1
                · exact pSingle_comp (Quiver.Path.nil.cons a) p'
                · congr 1; change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
              · simp only [Pi.smul_apply, piSingleLeftIdem_of_ne _ _ hm, smul_zero]
          refine ⟨r' - barF y, sub_mem hr' ⟨y, rfl⟩, ?_⟩
          have hcomp_eq : (qp.cons a).comp p' = qp.comp ((Quiver.Path.nil.cons a).comp p') := by
            rw [← Quiver.Path.comp_assoc]; rfl
          simp only [← heq', hbarFy, hcomp_eq]
          abel
    -- Express x as ∑ i, piSingleLeftIdem i (x i), expand each (x i) in bE, and apply hstep!
    let redTerm : QPath V → BarP0 k V := fun q =>
      piSingleLeftIdem (eps0 (k := k)) q.tgt
        ⟨pVert q.tgt ⊗ₜ[k] MulOpposite.op (pSingle q 1), by
          simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, pVert_idem]
          change _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
          rw [palgMul_pVert_left]; simp⟩
    let red : PAlg k V → BarP0 k V := fun z =>
      (z : QPath V →₀ k).sum fun q c => (algebraMap k (EnvAlg k (PAlg k V)) c) • redTerm q
    have hred_t0 : ∀ q, (algebraMap k (EnvAlg k (PAlg k V)) (0 : k)) • redTerm q = 0 := fun q => by
      rw [map_zero]; exact zero_smul (EnvAlg k (PAlg k V)) (redTerm q)
    have hred_zero : red 0 = 0 := Finsupp.sum_zero_index
    have hred_add : ∀ z₁ z₂, red (z₁ + z₂) = red z₁ + red z₂ := fun z₁ z₂ =>
      Finsupp.sum_add_index' hred_t0 (fun q c₁ c₂ => by
        rw [map_add]; exact add_smul (M := BarP0 k V) _ _ (redTerm q))
    have hred_single : ∀ q c, red (pSingle q c) =
        (algebraMap k (EnvAlg k (PAlg k V)) c) • redTerm q := fun q c =>
      Finsupp.sum_single_index (hred_t0 q)
    have hred_barG : ∀ z, barG (red z) = ⟨z⟩ := fun z => by
      refine palg_ind (motive := fun z => barG (red z) = ⟨z⟩) (x := z) (by rw [hred_zero, map_zero]; rfl)
        (fun z₁ z₂ h₁ h₂ => by rw [hred_add, map_add, h₁, h₂]; rfl) fun q c => ?_
      rw [hred_single, map_smul, barG_piSingle]
      have h1 := envReg_tmul_smul (k := k) (A := PAlg k V) (pVert q.tgt) (pSingle q 1) (pVert q.tgt)
      have h1' : ((pVert (k := k) q.tgt ⊗ₜ[k] MulOpposite.op (pSingle q 1) : EnvAlg k (PAlg k V)) •
          (⟨pVert q.tgt⟩ : EnvRegular k (PAlg k V))) = ⟨pSingle q 1⟩ := by
        apply congrArg EnvRegular.mk
        exact h1.trans (by rw [pVert_idem]; change palgMul _ _ = _; rw [palgMul_pVert_left]; simp)
      change (algebraMap k (EnvAlg k (PAlg k V)) c) •
        ((pVert q.tgt ⊗ₜ[k] MulOpposite.op (pSingle q 1) : EnvAlg k (PAlg k V)) •
          (⟨pVert q.tgt⟩ : EnvRegular k (PAlg k V))) = ⟨pSingle q c⟩
      rw [h1']
      have halg : (algebraMap k (EnvAlg k (PAlg k V)) c) =
          (c • (1 : PAlg k V)) ⊗ₜ[k] MulOpposite.op (1 : PAlg k V) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (TensorProduct.smul_tmul' c (1 : PAlg k V) (MulOpposite.op (1 : PAlg k V))).symm
      rw [halg]
      have h2 := envReg_tmul_smul (k := k) (A := PAlg k V) (c • (1 : PAlg k V)) 1 (pSingle q 1)
      apply congrArg EnvRegular.mk
      exact h2.trans (by rw [mul_one, smul_mul_assoc, one_mul, smul_pSingle, mul_one])
    have hmod : ∀ i : V, ∀ u : LeftIdem (EnvAlg k (PAlg k V)) (eps0 (k := k) i),
        ∃ z : PAlg k V, piSingleLeftIdem (eps0 (k := k)) i u - red z ∈
          LinearMap.range (barF (k := k) (V := V)) := by
      intro i u
      have hu : u.1 = (bE.repr u.1).sum fun pq c =>
          c • (bE pq * eps0 i) := by
        conv_lhs => rw [← u.2, ← bE.linearCombination_repr u.1]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum_mul, smul_mul_assoc]
      suffices ∀ f : (QPath V × QPath V) →₀ k,
          ∃ (u' : LeftIdem (EnvAlg k (PAlg k V)) (eps0 (k := k) i)) (z : PAlg k V),
            u'.1 = f.sum (fun pq c => c • (bE pq * eps0 i)) ∧
            piSingleLeftIdem (eps0 (k := k)) i u' - red z ∈
              LinearMap.range (barF (k := k) (V := V)) by
        obtain ⟨u', z, hu', hmem⟩ := this (bE.repr u.1)
        have : u = u' := LeftIdem.ext (hu.trans hu'.symm)
        subst this; exact ⟨z, hmem⟩
      intro f
      refine Finsupp.induction_linear f ⟨0, 0, by rw [Finsupp.sum_zero_index]; rfl, by rw [map_zero, hred_zero, sub_zero]; exact zero_mem _⟩
        (fun f₁ f₂ ⟨u₁, z₁, hu₁, hm₁⟩ ⟨u₂, z₂, hu₂, hm₂⟩ =>
          ⟨u₁ + u₂, z₁ + z₂, by
            rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _), ← hu₁, ← hu₂]; rfl,
           by
            have : piSingleLeftIdem (eps0 (k := k)) i (u₁ + u₂) - red (z₁ + z₂) =
              (piSingleLeftIdem (eps0 (k := k)) i u₁ - red z₁) +
              (piSingleLeftIdem (eps0 (k := k)) i u₂ - red z₂) := by
              rw [map_add, hred_add]; abel
            rw [this]; exact add_mem hm₁ hm₂⟩)
        fun ⟨p, q⟩ c => ?_
      have hbe : bE (p, q) * eps0 i =
          if p.src = i ∧ q.tgt = i then
            pSingle p 1 ⊗ₜ[k] MulOpposite.op (pSingle q 1)
          else 0 := by
        have hbE : bE (p, q) = (pSingle p 1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle q 1 : PAlg k V) := by
          rw [Module.Basis.tensorProduct_apply]; rfl
        rw [hbE]
        rw [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
        rw [palgMul_pVert_right, palgMul_pVert_left]
        by_cases hp : p.src = i <;> by_cases hq : q.tgt = i
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hp, Ne.symm hp, hq]
        · simp [hp, Ne.symm hp, hq]
      by_cases hpq : p.src = i ∧ q.tgt = i
      · rcases p with ⟨pu, w, pp⟩; rcases q with ⟨qu, qv, qp⟩
        dsimp at hpq
        obtain ⟨hpu, hqv⟩ := hpq; cases hpu; cases hqv
        obtain ⟨r, hr, heq⟩ := hstep pp.length i w qu pp qp rfl
        let q' : QPath V := ⟨qu, w, qp.comp pp⟩
        refine ⟨(algebraMap k (EnvAlg k (PAlg k V)) c) •
            ⟨pSingle ⟨i, w, pp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨qu, i, qp⟩ 1), by
              simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
              change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
              rw [palgMul_pVert_right, palgMul_pVert_left]; simp⟩,
          Finsupp.single q' c, ?_, ?_⟩
        · change (algebraMap k (EnvAlg k (PAlg k V)) c * _) =
            (Finsupp.single ((⟨i, w, pp⟩, ⟨qu, i, qp⟩) : QPath V × QPath V) c).sum
              fun pq a => a • (bE pq * eps0 i)
          rw [@Finsupp.sum_single_index (QPath V × QPath V) k (EnvAlg k (PAlg k V)) _ _ _ c _
            (zero_smul k _), hbe.trans (if_pos ⟨rfl, rfl⟩)]
          exact (Algebra.smul_def c _).symm
        · have hred_s : red (Finsupp.single q' c) =
              (algebraMap k (EnvAlg k (PAlg k V)) c) •
                piSingleLeftIdem (eps0 (k := k)) w
                  ⟨pVert w ⊗ₜ[k] MulOpposite.op (pSingle q' 1), by
                    simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, pVert_idem]
                    change _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
                    rw [palgMul_pVert_left]; simp [q']⟩ :=
            hred_single q' c
          rw [(piSingleLeftIdem (eps0 (k := k)) i).map_smul, hred_s, ← smul_sub, heq]
          exact Submodule.smul_mem _ _ hr
      · refine ⟨0, 0, ?_, by rw [map_zero, hred_zero, sub_zero]; exact zero_mem _⟩
        change (0 : EnvAlg k (PAlg k V)) =
          (Finsupp.single ((p, q) : QPath V × QPath V) c).sum fun pq a => a • (bE pq * eps0 i)
        rw [@Finsupp.sum_single_index (QPath V × QPath V) k (EnvAlg k (PAlg k V)) _ _ _ c _
          (zero_smul k _), hbe, if_neg hpq, smul_zero]
    choose zf hzf using fun i => hmod i (x i)
    have hx_sum : x = ∑ i : V, piSingleLeftIdem (eps0 (k := k)) i (x i) := by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [piSingleLeftIdem_same]
      · intro i _ hij; exact piSingleLeftIdem_of_ne _ _ hij.symm
      · simp
    have hred_sum : red (∑ i : V, zf i) = ∑ i : V, red (zf i) := by
      induction (Finset.univ : Finset V) using Finset.induction_on with
      | empty => simpa using hred_zero
      | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, hred_add, ih]
    have hdiff : x - red (∑ i : V, zf i) ∈ LinearMap.range (barF (k := k) (V := V)) := by
      rw [hx_sum, hred_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun i _ => hzf i
    have hz0 : ∑ i : V, zf i = 0 := by
      have h1 : barG (x - red (∑ i : V, zf i)) = 0 := by
        obtain ⟨y, hy⟩ := hdiff
        rw [← hy, ← LinearMap.comp_apply, barG_comp_barF, LinearMap.zero_apply]
      rw [map_sub, LinearMap.mem_ker.mp hx, zero_sub, neg_eq_zero, hred_barG] at h1
      exact congrArg EnvRegular.val h1
    rwa [hz0, hred_zero, sub_zero] at hdiff

lemma barF_ker_eq_bot (hAcyc : IsAcyclic V) :
    LinearMap.ker (barF (k := k) (V := V)) = ⊥ := by
  let : Fintype (QPath V) := qpathFintype V hAcyc
  -- Exact k-dimension count using envIdemBasis:
  let fL : BarP1 k V →ₗ[k] BarP0 k V := barF.restrictScalars k
  let gL : BarP0 k V →ₗ[k] PAlg k V :=
    { toFun := fun x => (barG x).val
      map_add' := fun x y => congrArg EnvRegular.val (map_add barG x y)
      map_smul' := fun c x => by
        have := congrArg EnvRegular.val (barG.map_smul (algebraMap k _ c) x)
        refine this.trans ?_
        change algebraMap k (PAlg k V) c * (barG x).val * 1 = c • (barG x).val
        rw [mul_one, Algebra.smul_def] }
  have hfin0 : Module.Finite k (BarP0 k V) := by
    have : ∀ i : V, Module.Finite k (LeftIdem (EnvAlg k (PAlg k V)) (eps0 i)) := fun i =>
      Module.Finite.of_basis (envIdemBasis (k := k) hAcyc i i)
    infer_instance
  have hfin1 : Module.Finite k (BarP1 k V) := by
    have : ∀ a : QArrow V, Module.Finite k (LeftIdem (EnvAlg k (PAlg k V)) (eps1 a)) := fun a =>
      Module.Finite.of_basis (envIdemBasis (k := k) hAcyc a.tgt a.src)
    infer_instance
  have hfinA : Module.Finite k (PAlg k V) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis (QPath V) k (PAlg k V))
  let : ∀ x : V, Fintype { p : QPath V // p.src = x } := fun _ => Subtype.fintype _
  let : ∀ y : V, Fintype { q : QPath V // q.tgt = y } := fun _ => Subtype.fintype _
  have hrk0 : Module.finrank k (BarP0 k V) =
      Fintype.card (Σ i : V, { p : QPath V // p.src = i } × { q : QPath V // q.tgt = i }) := by
    have : ∀ i : V, Module.Finite k (LeftIdem (EnvAlg k (PAlg k V)) (eps0 i)) := fun i =>
      Module.Finite.of_basis (envIdemBasis (k := k) hAcyc i i)
    rw [Module.finrank_pi_fintype, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Module.finrank_eq_card_basis (envIdemBasis (k := k) hAcyc i i)
  have hrk1 : Module.finrank k (BarP1 k V) =
      Fintype.card (Σ a : QArrow V,
        { p : QPath V // p.src = a.tgt } × { q : QPath V // q.tgt = a.src }) := by
    have : ∀ a : QArrow V, Module.Finite k (LeftIdem (EnvAlg k (PAlg k V)) (eps1 a)) := fun a =>
      Module.Finite.of_basis (envIdemBasis (k := k) hAcyc a.tgt a.src)
    rw [Module.finrank_pi_fintype, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Module.finrank_eq_card_basis (envIdemBasis (k := k) hAcyc a.tgt a.src)
  have hrkA : Module.finrank k (PAlg k V) = Fintype.card (QPath V) :=
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis (QPath V) k (PAlg k V))
  -- Combinatorial bijection showing hrk0 = hrkA + hrk1:
  let bij : QPath V ⊕ (Σ a : QArrow V,
        { p : QPath V // p.src = a.tgt } × { q : QPath V // q.tgt = a.src }) ≃
      (Σ i : V, { p : QPath V // p.src = i } × { q : QPath V // q.tgt = i }) :=
    { toFun
        | Sum.inl q => ⟨q.tgt, (⟨⟨q.tgt, q.tgt, .nil⟩, rfl⟩, ⟨q, rfl⟩)⟩
        | Sum.inr ⟨⟨u, v, a⟩, (⟨⟨_, w, p⟩, hp⟩, ⟨q, hq⟩)⟩ =>
            ⟨u, (⟨⟨u, w, (Quiver.Path.nil.cons a).comp (by cases hp; exact p)⟩, rfl⟩,
              ⟨q, hq⟩)⟩
      invFun := fun ⟨i, (⟨⟨pu, w, p⟩, hp⟩, ⟨q, hq⟩)⟩ =>
        match pathUncons (by cases hp; exact p : Quiver.Path i w) with
        | Sum.inl _ => Sum.inl q
        | Sum.inr ⟨j, a, p'⟩ => Sum.inr ⟨⟨i, j, a⟩, (⟨⟨j, w, p'⟩, rfl⟩, ⟨q, hq⟩)⟩
      left_inv
        | Sum.inl ⟨qu, qv, qp⟩ => by simp [pathUncons]
        | Sum.inr ⟨⟨u, v, a⟩, (⟨⟨pv, w, p⟩, hp⟩, ⟨q, hq⟩)⟩ => by
            dsimp only at hp; cases hp; dsimp only; rw [pathUncons_cons_comp]
      right_inv := fun ⟨i, (⟨⟨pu, w, p⟩, hp⟩, ⟨q, hq⟩)⟩ => by
        dsimp at hp; subst hp
        dsimp only
        have hs := pathUncons_spec p
        cases hu : pathUncons p with
        | inl heq =>
          rcases heq with ⟨rfl⟩; rw [hu] at hs; dsimp at hs; subst hs
          rcases q with ⟨qu, qv, qp⟩; dsimp at hq; subst hq; rfl
        | inr tr =>
          rcases tr with ⟨j, a, p'⟩; rw [hu] at hs; dsimp at hs; subst hs; rfl }
  have hdim_eq : Module.finrank k (BarP0 k V) =
      Module.finrank k (PAlg k V) + Module.finrank k (BarP1 k V) := by
    rw [hrk0, hrkA, hrk1, ← Fintype.card_sum, Fintype.card_congr bij]
  have hg_rn := LinearMap.finrank_range_add_finrank_ker gL
  have hg_range : Module.finrank k (LinearMap.range gL) = Module.finrank k (PAlg k V) := by
    have : LinearMap.range gL = ⊤ := LinearMap.range_eq_top.mpr fun z => by
      obtain ⟨x, hx⟩ := barG_surjective (k := k) ⟨z⟩
      exact ⟨x, congrArg EnvRegular.val hx⟩
    rw [this, finrank_top]
  have hf_rn := LinearMap.finrank_range_add_finrank_ker fL
  have hrf_eq : Module.finrank k (LinearMap.range fL) = Module.finrank k (LinearMap.ker gL) := by
    have : LinearMap.range fL = LinearMap.ker gL := by
      ext x
      have := SetLike.ext_iff.mp (range_barF_eq_ker_barG (k := k) (V := V)) x
      simpa [fL, gL, LinearMap.mem_ker, show ∀ a : EnvRegular k (PAlg k V), a = 0 ↔ a.val = 0 from
        fun ⟨v⟩ => by simp [show (0 : EnvRegular k (PAlg k V)) = ⟨0⟩ from rfl]] using this
    rw [this]
  have hker0 : Module.finrank k (LinearMap.ker fL) = 0 := by omega
  have : Subsingleton (LinearMap.ker fL) := Module.finrank_zero_iff.mp hker0
  rw [eq_bot_iff]; intro y hy
  have hy' : y ∈ LinearMap.ker fL := hy
  have he0 : (⟨y, hy'⟩ : LinearMap.ker fL) = 0 := Subsingleton.elim _ _
  simpa using congrArg Subtype.val he0

omit [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma bar_isMinProjPresentation (hAcyc : IsAcyclic V) :
    IsMinProjPresentation (EnvAlg k (PAlg k V)) (EnvRegular k (PAlg k V))
      (barF (k := k) (V := V)) (barG (k := k) (V := V)) := by
  have : ∀ i : V, Module.Finite (EnvAlg k (PAlg k V))
      (LeftIdem (EnvAlg k (PAlg k V)) (eps0 i)) := fun i => leftIdem_finite (eps0_idem i)
  have : ∀ i : V, Module.Projective (EnvAlg k (PAlg k V))
      (LeftIdem (EnvAlg k (PAlg k V)) (eps0 i)) := fun i => leftIdem_projective (eps0_idem i)
  have : ∀ a : QArrow V, Module.Finite (EnvAlg k (PAlg k V))
      (LeftIdem (EnvAlg k (PAlg k V)) (eps1 a)) := fun a => leftIdem_finite (eps1_idem a)
  have : ∀ a : QArrow V, Module.Projective (EnvAlg k (PAlg k V))
      (LeftIdem (EnvAlg k (PAlg k V)) (eps1 a)) := fun a => leftIdem_projective (eps1_idem a)
  have : ∀ u v : V, DecidableEq (u ⟶ v) := fun _ _ => Classical.decEq _
  refine ⟨Module.Finite.pi, pi_projective _ (fun i => leftIdem_projective (eps0_idem i)),
    Module.Finite.pi, pi_projective _ (fun a => leftIdem_projective (eps1_idem a)),
    barG_surjective, range_barF_eq_ker_barG, ?_, ?_⟩
  · -- Nilpotent arrow ideal in EnvAlg k (PAlg k V):
    let S : ℕ → Set (EnvAlg k (PAlg k V)) := fun m =>
      { r | ∃ p q : QPath V, m ≤ p.path.length + q.path.length ∧
          r = pSingle p 1 ⊗ₜ[k] MulOpposite.op (pSingle q 1) }
    let K : ℕ → Submodule k (EnvAlg k (PAlg k V)) := fun m => Submodule.span k (S m)
    have hmul_mem : ∀ {m₁ m₂ : ℕ} {x y : EnvAlg k (PAlg k V)},
        x ∈ K m₁ → y ∈ K m₂ → x * y ∈ K (m₁ + m₂) := by
      intro m₁ m₂ x y hx hy
      refine Submodule.span_induction (fun x hx => ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c _ _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h) hx
      rcases hx with ⟨p₁, q₁, h₁, rfl⟩
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun _ _ _ _ h₁' h₂' => by rw [mul_add]; exact add_mem h₁' h₂')
        (fun c _ _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h) hy
      rcases hy with ⟨p₂, q₂, h₂, rfl⟩
      rcases p₁ with ⟨u₁, v₁, π₁⟩; rcases p₂ with ⟨u₂, v₂, π₂⟩
      rcases q₁ with ⟨w₁, z₁, ρ₁⟩; rcases q₂ with ⟨w₂, z₂, ρ₂⟩
      dsimp only at h₁ h₂
      have hm1 : (pSingle ⟨u₁, v₁, π₁⟩ 1 : PAlg k V) * pSingle ⟨u₂, v₂, π₂⟩ 1 =
          qpathMul (k := k) ⟨u₁, v₁, π₁⟩ ⟨u₂, v₂, π₂⟩ := by
        change palgMul _ _ = _; rw [palgMul_single_single, one_mul, one_smul]
      have hm2 : (pSingle ⟨w₂, z₂, ρ₂⟩ 1 : PAlg k V) * pSingle ⟨w₁, z₁, ρ₁⟩ 1 =
          qpathMul (k := k) ⟨w₂, z₂, ρ₂⟩ ⟨w₁, z₁, ρ₁⟩ := by
        change palgMul _ _ = _; rw [palgMul_single_single, one_mul, one_smul]
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, hm1, hm2]
      by_cases hp : v₂ = u₁ <;> by_cases hq : z₁ = w₂
      · subst hp; subst hq
        simp only [qpathMul, dite_true]
        refine Submodule.subset_span ⟨⟨u₂, v₁, π₂.comp π₁⟩, ⟨w₁, z₂, ρ₁.comp ρ₂⟩, ?_, rfl⟩
        simp only [Quiver.Path.length_comp]; omega
      · simp only [qpathMul, hq, dite_false, MulOpposite.op_zero, TensorProduct.tmul_zero]
        exact zero_mem _
      · simp only [qpathMul, hp, dite_false, TensorProduct.zero_tmul]; exact zero_mem _
      · simp only [qpathMul, hp, dite_false, TensorProduct.zero_tmul]; exact zero_mem _
    have hK0 : K 0 = ⊤ := by
      rw [eq_top_iff]
      suffices ∀ r : EnvAlg k (PAlg k V), r ∈ K 0 from fun r _ => this r
      intro r
      induction r using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add _ _ h₁ h₂ => exact add_mem h₁ h₂
      | tmul a b =>
        refine palg_ind (motive := fun a' => a' ⊗ₜ[k] b ∈ K 0)
          (by rw [TensorProduct.zero_tmul]; exact zero_mem _)
          (fun _ _ h₁ h₂ => by rw [TensorProduct.add_tmul]; exact add_mem h₁ h₂) (fun p ca => ?_) a
        have hb : ∃ b' : PAlg k V, b = MulOpposite.op b' := ⟨b.unop, rfl⟩
        rcases hb with ⟨b', rfl⟩
        refine palg_ind (motive := fun b'' => pSingle p ca ⊗ₜ[k] MulOpposite.op b'' ∈ K 0)
          (by rw [MulOpposite.op_zero, TensorProduct.tmul_zero]; exact zero_mem _)
          (fun _ _ h₁ h₂ => by rw [MulOpposite.op_add, TensorProduct.tmul_add]; exact add_mem h₁ h₂)
          (fun q cb => ?_) b'
        have : ((pSingle p ca : PAlg k V) ⊗ₜ[k]
            MulOpposite.op (pSingle q cb : PAlg k V) : EnvAlg k (PAlg k V)) =
            (ca * cb) • ((pSingle p 1 ⊗ₜ[k] MulOpposite.op (pSingle q 1)) :
              EnvAlg k (PAlg k V)) := by
          have h1 : (pSingle p ca : PAlg k V) = ca • pSingle p 1 := by rw [smul_pSingle, mul_one]
          have h2 : MulOpposite.op (pSingle q cb : PAlg k V) =
              cb • MulOpposite.op (pSingle q 1) := by
            rw [← MulOpposite.op_smul, smul_pSingle, mul_one]
          rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
          exact congrArg (fun d : k => d • ((pSingle p 1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle q 1 : PAlg k V) : EnvAlg k (PAlg k V))) (mul_comm cb ca)
        rw [this]
        exact Submodule.smul_mem (K 0) (ca * cb) (Submodule.subset_span ⟨p, q, Nat.zero_le _, rfl⟩)
    let I : Ideal (EnvAlg k (PAlg k V)) :=
      { carrier := K 1
        add_mem' := fun ha hb => (K 1).add_mem ha hb
        zero_mem' := (K 1).zero_mem
        smul_mem' := fun r x hx => by
          have hr : r ∈ K 0 := by rw [hK0]; trivial
          simpa using hmul_mem hr hx }
    have hIpow : ∀ m : ℕ, ∀ x ∈ (I ^ m : Ideal (EnvAlg k (PAlg k V))), x ∈ K m := by
      intro m
      induction m with
      | zero => intro x _; rw [hK0]; trivial
      | succ m ih =>
        intro x hx
        have hpow : (I ^ (m + 1) : Ideal (EnvAlg k (PAlg k V))) = (I ^ m) • I := by
          change npowRec (m + 1) I = _; rfl
        rw [hpow] at hx
        exact Submodule.smul_induction_on hx (fun a ha b hb => hmul_mem (ih a ha) hb)
          (fun _ _ h₁ h₂ => add_mem h₁ h₂)
    have hnil : I ^ (2 * Fintype.card V + 1) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxK := hIpow _ x hx
      have hSempty : S (2 * Fintype.card V + 1) = ∅ := by
        ext r; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨p, q, hlen, _⟩
        have h1 := path_length_lt_card hAcyc p.path
        have h2 := path_length_lt_card hAcyc q.path
        omega
      have hKb : K (2 * Fintype.card V + 1) = ⊥ := by
        change Submodule.span k (S _) = ⊥; rw [hSempty, Submodule.span_empty]
      rw [hKb] at hxK
      exact hxK
    refine isSuperfluous_of_nilpotent I hnil ?_
    rw [← range_barF_eq_ker_barG]
    rintro _ ⟨y, rfl⟩
    simp only [barF, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    rcases a with ⟨u, v, e⟩
    have h1 : (pVert (k := k) v ⊗ₜ[k] MulOpposite.op (pArr e)) ∈ I :=
      Submodule.subset_span ⟨⟨v, v, .nil⟩, ⟨u, v, Quiver.Path.nil.cons e⟩, by simp, rfl⟩
    have h2 : (pArr (k := k) e ⊗ₜ[k] MulOpposite.op (pVert u)) ∈ I :=
      Submodule.subset_span ⟨⟨u, v, Quiver.Path.nil.cons e⟩, ⟨u, u, .nil⟩, by simp, rfl⟩
    have ht1 : piSingleLeftIdem (eps0 (k := k)) v
        ⟨pVert v ⊗ₜ[k] MulOpposite.op (pArr e), by
          simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
            pVert_idem, pVert_mul_pArr]⟩ =
        ((pVert v ⊗ₜ[k] MulOpposite.op (pArr e) : EnvAlg k (PAlg k V))) •
          piSingleLeftIdem (eps0 (k := k)) v ⟨eps0 v, eps0_idem v⟩ := by
      rw [← map_smul]; congr 1; apply LeftIdem.ext; change _ = (pVert v ⊗ₜ[k] MulOpposite.op (pArr e)) * (pVert v ⊗ₜ[k] MulOpposite.op (pVert v))
      simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pVert_mul_pArr]
    have ht2 : piSingleLeftIdem (eps0 (k := k)) u
        ⟨pArr e ⊗ₜ[k] MulOpposite.op (pVert u), by
          simp [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
            pVert_idem, pArr_mul_pVert]⟩ =
        ((pArr e ⊗ₜ[k] MulOpposite.op (pVert u) : EnvAlg k (PAlg k V))) •
          piSingleLeftIdem (eps0 (k := k)) u ⟨eps0 u, eps0_idem u⟩ := by
      rw [← map_smul]; congr 1; apply LeftIdem.ext
      change _ = (pArr e ⊗ₜ[k] MulOpposite.op (pVert u)) * (pVert u ⊗ₜ[k] MulOpposite.op (pVert u))
      simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pArr_mul_pVert]
    change _ - _ ∈ I • ⊤
    rw [ht1, ht2]
    exact sub_mem (Submodule.smul_mem_smul h1 trivial) (Submodule.smul_mem_smul h2 trivial)
  · rw [barF_ker_eq_bot hAcyc]
    intro N hN; rwa [bot_sup_eq] at hN

/-! ### Concrete function-space model `BarTau k V` of `KDual k Λ (TransposeOfMap Λ barF)` -/

structure Idx0 (V : Type) [Quiver.{0, 0} V] where
  i : V
  r : V
  q : V
  p : Quiver.Path r i
  π : Quiver.Path i q

structure Idx1 (V : Type) [Quiver.{0, 0} V] where
  u : V
  v : V
  r : V
  q : V
  a : u ⟶ v
  p : Quiver.Path r v
  π : Quiver.Path u q

noncomputable abbrev idx0Fintype (hAcyc : IsAcyclic V) : Fintype (Idx0 V) := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hAcyc
  exact Fintype.ofEquiv
    (Σ i : V, Σ r : V, Σ q : V, Quiver.Path r i × Quiver.Path i q)
    { toFun := fun ⟨i, r, q, p, π⟩ => ⟨i, r, q, p, π⟩
      invFun := fun ⟨i, r, q, p, π⟩ => ⟨i, r, q, p, π⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

noncomputable abbrev idx1Fintype (hAcyc : IsAcyclic V) : Fintype (Idx1 V) := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hAcyc
  exact Fintype.ofEquiv
    (Σ u : V, Σ v : V, Σ r : V, Σ q : V, (u ⟶ v) × Quiver.Path r v × Quiver.Path u q)
    { toFun := fun ⟨u, v, r, q, a, p, π⟩ => ⟨u, v, r, q, a, p, π⟩
      invFun := fun ⟨u, v, r, q, a, p, π⟩ => ⟨u, v, r, q, a, p, π⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

noncomputable def barDualFunc : (Idx1 V → k) →ₗ[k] (Idx0 V → k) where
  toFun f s :=
    (∑ u : V, ∑ a : u ⟶ s.i,
      f ⟨u, s.i, s.r, s.q, a, s.p, (Quiver.Path.nil.cons a).comp s.π⟩) -
    (∑ v : V, ∑ a : s.i ⟶ v,
      f ⟨s.i, v, s.r, s.q, a, s.p.cons a, s.π⟩)
  map_add' f g := by ext s; simp [Finset.sum_add_distrib]; ring
  map_smul' c f := by ext s; simp [Finset.mul_sum, mul_sub]

abbrev BarTau (k V : Type) [Field k] [Fintype V] [Quiver.{0, 0} V]
    [∀ u v : V, Fintype (u ⟶ v)] : Type :=
  LinearMap.ker (barDualFunc (k := k) (V := V))

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
noncomputable def barTauLActPath {r₁ r₂ : V} (α : Quiver.Path r₁ r₂) (f : Idx1 V → k) :
    Idx1 V → k := fun t =>
  if h : t.r = r₂ then f ⟨t.u, t.v, r₁, t.q, t.a, α.comp (h ▸ t.p), t.π⟩ else 0

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
noncomputable def barTauRActPath {q₁ q₂ : V} (β : Quiver.Path q₁ q₂) (f : Idx1 V → k) :
    Idx1 V → k := fun t =>
  if h : t.q = q₁ then f ⟨t.u, t.v, t.r, q₂, t.a, t.p, (h ▸ t.π).comp β⟩ else 0

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
noncomputable def barTauLAct (x : PAlg k V) (f : Idx1 V → k) : Idx1 V → k :=
  (x : QPath V →₀ k).sum fun p c => c • barTauLActPath p.path f

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
noncomputable def barTauRAct (y : PAlg k V) (f : Idx1 V → k) : Idx1 V → k :=
  (y : QPath V →₀ k).sum fun q c => c • barTauRActPath q.path f

omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
@[simp] lemma barTauLAct_zero (f : Idx1 V → k) : barTauLAct (0 : PAlg k V) f = 0 :=
  Finsupp.sum_zero_index

omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barTauLAct_add (x₁ x₂ : PAlg k V) (f : Idx1 V → k) :
    barTauLAct (x₁ + x₂) f = barTauLAct x₁ f + barTauLAct x₂ f :=
  Finsupp.sum_add_index' (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
@[simp] lemma barTauLAct_single (p : QPath V) (c : k) (f : Idx1 V → k) :
    barTauLAct (pSingle p c) f = c • barTauLActPath p.path f :=
  Finsupp.sum_single_index (zero_smul k _)

omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
@[simp] lemma barTauRAct_zero (f : Idx1 V → k) : barTauRAct (0 : PAlg k V) f = 0 :=
  Finsupp.sum_zero_index

omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barTauRAct_add (y₁ y₂ : PAlg k V) (f : Idx1 V → k) :
    barTauRAct (y₁ + y₂) f = barTauRAct y₁ f + barTauRAct y₂ f :=
  Finsupp.sum_add_index' (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)

omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
@[simp] lemma barTauRAct_single (q : QPath V) (c : k) (f : Idx1 V → k) :
    barTauRAct (pSingle q c) f = c • barTauRActPath q.path f :=
  Finsupp.sum_single_index (zero_smul k _)

/-- Evaluate a `KDual k Λ (TransposeOfMap Λ barF)` functional on an `Idx1 V` basis vector. -/
noncomputable def idx1Elem (t : Idx1 V) : HomToRing (EnvAlg k (PAlg k V)) (BarP1 k V) :=
  (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem).symm
    (Pi.single (M := fun b => RightIdem (EnvAlg k (PAlg k V)) (eps1 b)) ⟨t.u, t.v, t.a⟩
      ⟨pSingle ⟨t.r, t.v, t.p⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨t.u, t.q, t.π⟩ 1), by
        simp only [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
        rw [palgMul_pVert_left, palgMul_pVert_right]; simp⟩)

noncomputable def idx0Elem (s : Idx0 V) : HomToRing (EnvAlg k (PAlg k V)) (BarP0 k V) :=
  (homPiLeftIdemEquiv (eps0 (k := k) (V := V)) eps0_idem).symm
    (Pi.single (M := fun j => RightIdem (EnvAlg k (PAlg k V)) (eps0 j)) s.i
      ⟨pSingle ⟨s.r, s.i, s.p⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨s.i, s.q, s.π⟩ 1), by
        simp only [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
        rw [palgMul_pVert_left, palgMul_pVert_right]; simp⟩)

lemma barF_piSingle_eps1 (b : QArrow V) :
    barF (piSingleLeftIdem (eps1 (k := k) (V := V)) b ⟨eps1 b, eps1_idem b⟩) = barFGen b := by
  rcases b with ⟨u₀, v₀, a₀⟩
  rw [barF_piSingle (k := k) (V := V)]
  simp only [barFGen, smul_sub]
  congr 1
  · ext m; apply LeftIdem.ext
    by_cases hm : m = v₀
    · subst hm; simp only [Pi.smul_apply, piSingleLeftIdem_same]
      change eps1 (k := k) ⟨u₀, m, a₀⟩ * (pVert m ⊗ₜ[k] MulOpposite.op (pArr a₀)) = _
      simp only [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pArr_mul_pVert]
    · simp only [Pi.smul_apply, piSingleLeftIdem_of_ne _ _ hm, smul_zero]
  · ext m; apply LeftIdem.ext
    by_cases hm : m = u₀
    · subst hm; simp only [Pi.smul_apply, piSingleLeftIdem_same]
      change eps1 (k := k) ⟨m, v₀, a₀⟩ * (pArr a₀ ⊗ₜ[k] MulOpposite.op (pVert m)) = _
      simp only [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        pVert_idem, pVert_mul_pArr]
    · simp only [Pi.smul_apply, piSingleLeftIdem_of_ne _ _ hm, smul_zero]

lemma idx1Elem_lsmul {r₁ r₂ : V} (α : Quiver.Path r₁ r₂) (c : k) (t : Idx1 V) :
    MulOpposite.op ((pSingle ⟨r₁, r₂, α⟩ c : PAlg k V) ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) •
        idx1Elem (k := k) t =
      if h : t.r = r₂ then
        algebraMap k (EnvAlg k (PAlg k V))ᵐᵒᵖ c •
          idx1Elem ⟨t.u, t.v, r₁, t.q, t.a, α.comp (h ▸ t.p), t.π⟩
      else 0 := by
  let Λ := EnvAlg k (PAlg k V)
  rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩; dsimp only
  apply (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem).injective
  rw [map_smul]; ext b; apply RightIdem.ext
  by_cases hb : b = ⟨tu, tv, ta⟩
  · subst hb
    by_cases h : tr = r₂
    · subst h
      rw [dif_pos rfl]
      simp only [map_smul, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
      change (pSingle ⟨tr, tv, tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, tq, tπ⟩ 1)) *
        (pSingle ⟨r₁, tr, α⟩ c ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) =
        (pSingle ⟨r₁, tv, α.comp tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, tq, tπ⟩ 1)) *
          algebraMap k Λ c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.commutes, ← Algebra.smul_def]
      have hc : (pSingle ⟨r₁, tr, α⟩ c : PAlg k V) = c • pSingle ⟨r₁, tr, α⟩ 1 := by
        rw [smul_pSingle, mul_one]
      rw [hc, mul_smul_comm, pSingle_comp, TensorProduct.smul_tmul']
    · rw [dif_neg h]
      simp only [map_zero, Pi.zero_apply, idx1Elem, LinearEquiv.apply_symm_apply, Pi.smul_apply,
        Pi.single_eq_same]
      change (pSingle ⟨tr, tv, tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, tq, tπ⟩ 1)) *
        (pSingle ⟨r₁, r₂, α⟩ c ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have : (pSingle ⟨tr, tv, tp⟩ 1 : PAlg k V) * pSingle ⟨r₁, r₂, α⟩ c = 0 := by
        change palgMul _ _ = _; rw [palgMul_single_single, one_mul]; simp [qpathMul, Ne.symm h]
      rw [this, TensorProduct.zero_tmul]
  · by_cases h : tr = r₂
    · subst h; rw [dif_pos rfl]
      simp only [map_smul, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply,
        Pi.single_eq_of_ne hb, smul_zero]
    · rw [dif_neg h]
      simp only [map_zero, Pi.zero_apply, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply,
        Pi.single_eq_of_ne hb, smul_zero]

lemma idx1Elem_rsmul {q₁ q₂ : V} (β : Quiver.Path q₁ q₂) (c : k) (t : Idx1 V) :
    MulOpposite.op ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle ⟨q₁, q₂, β⟩ c : PAlg k V)) •
        idx1Elem (k := k) t =
      if h : t.q = q₁ then
        algebraMap k (EnvAlg k (PAlg k V))ᵐᵒᵖ c •
          idx1Elem ⟨t.u, t.v, t.r, q₂, t.a, t.p, (h ▸ t.π).comp β⟩
      else 0 := by
  let Λ := EnvAlg k (PAlg k V)
  rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩; dsimp only
  apply (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem).injective
  rw [map_smul]; ext b; apply RightIdem.ext
  by_cases hb : b = ⟨tu, tv, ta⟩
  · subst hb
    by_cases h : tq = q₁
    · subst h; rw [dif_pos rfl]
      simp only [map_smul, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
      change (pSingle ⟨tr, tv, tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, tq, tπ⟩ 1)) *
        ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle ⟨tq, q₂, β⟩ c)) =
        (pSingle ⟨tr, tv, tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, q₂, tπ.comp β⟩ 1)) *
          algebraMap k Λ c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul,
        ← Algebra.commutes, ← Algebra.smul_def]
      have hc : (pSingle ⟨tq, q₂, β⟩ c : PAlg k V) = c • pSingle ⟨tq, q₂, β⟩ 1 := by
        rw [smul_pSingle, mul_one]
      rw [hc, smul_mul_assoc, pSingle_comp, MulOpposite.op_smul, TensorProduct.tmul_smul]
    · rw [dif_neg h]
      simp only [map_zero, Pi.zero_apply, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply,
        Pi.single_eq_same]
      change (pSingle ⟨tr, tv, tp⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨tu, tq, tπ⟩ 1)) *
        ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle ⟨q₁, q₂, β⟩ c)) = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]
      have : (pSingle ⟨q₁, q₂, β⟩ c : PAlg k V) * pSingle ⟨tu, tq, tπ⟩ 1 = 0 := by
        change palgMul _ _ = _; rw [palgMul_single_single, mul_one]; simp [qpathMul, h]
      rw [this, MulOpposite.op_zero, TensorProduct.tmul_zero]
  · by_cases h : tq = q₁
    · subst h; rw [dif_pos rfl]
      simp only [map_smul, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply,
        Pi.single_eq_of_ne hb, smul_zero]
    · rw [dif_neg h]
      simp only [map_zero, Pi.zero_apply, Pi.smul_apply, idx1Elem, LinearEquiv.apply_symm_apply,
        Pi.single_eq_of_ne hb, smul_zero]

lemma ringDualMap_barF_idx0 (s : Idx0 V) :
    ringDualMap (EnvAlg k (PAlg k V)) (barF (k := k) (V := V)) (idx0Elem s) =
      (∑ u : V, ∑ a : u ⟶ s.i,
        idx1Elem (k := k) ⟨u, s.i, s.r, s.q, a, s.p, (Quiver.Path.nil.cons a).comp s.π⟩) -
      (∑ v : V, ∑ a : s.i ⟶ v,
        idx1Elem (k := k) ⟨s.i, v, s.r, s.q, a, s.p.cons a, s.π⟩) := by
  apply (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem).injective
  ext ⟨u₀, v₀, a₀⟩
  apply RightIdem.ext
  -- Compute LHS:
  have hlhs : ((homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem
      (ringDualMap _ barF (idx0Elem s))) ⟨u₀, v₀, a₀⟩).1 =
      (if hv : v₀ = s.i then
        pSingle ⟨s.r, v₀, hv ▸ s.p⟩ 1 ⊗ₜ[k]
          MulOpposite.op (pSingle ⟨u₀, s.q, (Quiver.Path.nil.cons a₀).comp (hv ▸ s.π)⟩ 1)
       else 0) -
      (if hu : u₀ = s.i then
        pSingle ⟨s.r, v₀, (hu ▸ s.p).cons a₀⟩ 1 ⊗ₜ[k]
          MulOpposite.op (pSingle ⟨u₀, s.q, hu ▸ s.π⟩ 1)
       else 0) := by
    rcases s with ⟨si, sr, sq, sp, sπ⟩
    change (idx0Elem (k := k) ⟨si, sr, sq, sp, sπ⟩).hom
      (barF (piSingleLeftIdem (eps1 (k := k)) ⟨u₀, v₀, a₀⟩ ⟨eps1 ⟨u₀, v₀, a₀⟩, eps1_idem _⟩)) = _
    rw [barF_piSingle_eps1 (k := k) (V := V), barFGen, map_sub]
    congr 1
    · simp only [idx0Elem, homPiLeftIdemEquiv, LinearEquiv.coe_symm_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Finset.sum_eq_single si]
      · by_cases hv : v₀ = si
        · subst hv; simp only [piSingleLeftIdem_same, Pi.single_eq_same, dite_true,
            Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
          congr 1
          · change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
          · congr 1; exact pSingle_comp (Quiver.Path.nil.cons a₀) sπ
        · rw [piSingleLeftIdem_of_ne _ _ (Ne.symm hv), dif_neg hv,
            LeftIdem.zero_val]; exact zero_mul (_ : EnvAlg k (PAlg k V))
      · intro j _ hjs; rw [Pi.single_eq_of_ne hjs, RightIdem.zero_val]; exact mul_zero (_ : EnvAlg k (PAlg k V))
      · simp
    · simp only [idx0Elem, homPiLeftIdemEquiv, LinearEquiv.coe_symm_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Finset.sum_eq_single si]
      · by_cases hu : u₀ = si
        · subst hu; simp only [piSingleLeftIdem_same, Pi.single_eq_same, dite_true,
            Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
          congr 1
          · exact pSingle_comp sp (Quiver.Path.nil.cons a₀)
          · congr 1; change palgMul _ _ = _; rw [palgMul_pVert_right]; simp
        · rw [piSingleLeftIdem_of_ne _ _ (Ne.symm hu), dif_neg hu,
            LeftIdem.zero_val]; exact zero_mul (_ : EnvAlg k (PAlg k V))
      · intro j _ hjs; rw [Pi.single_eq_of_ne hjs, RightIdem.zero_val]; exact mul_zero (_ : EnvAlg k (PAlg k V))
      · simp
  rw [hlhs, map_sub]
  have hsub_val : ∀ x y : RightIdem (EnvAlg k (PAlg k V)) (eps1 ⟨u₀, v₀, a₀⟩),
      (x - y).1 = x.1 - y.1 := fun _ _ => rfl
  have hsum_val : ∀ {α : Type} (S : Finset α)
      (F : α → RightIdem (EnvAlg k (PAlg k V)) (eps1 ⟨u₀, v₀, a₀⟩)),
      (∑ x ∈ S, F x).1 = ∑ x ∈ S, (F x).1 := fun S F => by
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
  simp only [Pi.sub_apply, hsub_val, map_sum, Finset.sum_apply, hsum_val, idx1Elem,
    LinearEquiv.apply_symm_apply]
  rcases s with ⟨si, sr, sq, sp, sπ⟩; dsimp only
  congr 1
  · by_cases hv : v₀ = si
    · subst hv; simp only [dite_true]
      rw [Finset.sum_eq_single u₀, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        rw [Pi.single_eq_of_ne (fun h => ha (by cases h; rfl))]; rfl
      · simp
      · intro u _ hu
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Pi.single_eq_of_ne (fun h => hu (by cases h; rfl))]; rfl
      · simp
    · simp only [hv, dite_false]
      refine (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_).symm
      rw [Pi.single_eq_of_ne (fun h => hv (by cases h; rfl))]; rfl
  · by_cases hu : u₀ = si
    · subst hu; simp only [dite_true]
      rw [Finset.sum_eq_single v₀, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        rw [Pi.single_eq_of_ne (fun h => ha (by cases h; rfl))]; rfl
      · simp
      · intro v _ hv
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Pi.single_eq_of_ne (fun h => hv (by cases h; rfl))]; rfl
      · simp
    · simp only [hu, dite_false]
      refine (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => ?_).symm
      rw [Pi.single_eq_of_ne (fun h => hu (by cases h; rfl))]; rfl

/-- Canonical additive equivalence `KDual k Λ (TransposeOfMap Λ barF) ≃+ BarTau k V`
intertwining both left and right `PAlg k V` actions! -/
lemma barTauToFun_lsmul (x : PAlg k V)
    (ψ : KDual k (EnvAlg k (PAlg k V)) (TransposeOfMap (EnvAlg k (PAlg k V)) (barF (k := k) (V := V)))) :
    (fun t : Idx1 V =>
      (((x ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ) : EnvAlg k (PAlg k V)) • ψ).toFun
        (Submodule.Quotient.mk (idx1Elem t)))) =
    barTauLAct x (fun t => ψ.toFun (Submodule.Quotient.mk (idx1Elem t))) := by
  let Λ := EnvAlg k (PAlg k V)
  have hkd0 : ψ.toFun 0 = 0 := by simpa using ψ.map_ksmul' 0 0
  refine palg_ind (motive := fun x =>
      (fun t : Idx1 V => (((x ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ) : Λ) • ψ).toFun
        (Submodule.Quotient.mk (idx1Elem t)))) =
      barTauLAct x (fun t => ψ.toFun (Submodule.Quotient.mk (idx1Elem t))))
    (by
      rw [barTauLAct_zero]
      have h0 : ((0 : PAlg k V) ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ) : Λ) = 0 := TensorProduct.zero_tmul _ _
      rw [h0, zero_smul (EnvAlg k (PAlg k V)) ψ]; rfl)
    (fun x₁ x₂ h₁ h₂ => by
      rw [barTauLAct_add]
      have ha : ((x₁ + x₂) ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ) : Λ) = x₁ ⊗ₜ[k] 1 + x₂ ⊗ₜ[k] 1 :=
        TensorProduct.add_tmul _ _ _
      rw [ha, add_smul (M := KDual k Λ _) (x₁ ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ))
        (x₂ ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) ψ, ← h₁, ← h₂]; rfl)
    (fun ⟨r₁, r₂, α⟩ c => by
      funext ⟨tu, tv, tr, tq, ta, tp, tπ⟩
      rw [barTauLAct_single]
      simp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
      change ψ.toFun (Submodule.Quotient.mk
        (MulOpposite.op ((pSingle ⟨r₁, r₂, α⟩ c : PAlg k V) ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) •
          idx1Elem ⟨tu, tv, tr, tq, ta, tp, tπ⟩)) = _
      rw [idx1Elem_lsmul (k := k) α c ⟨tu, tv, tr, tq, ta, tp, tπ⟩]; dsimp only
      by_cases h : tr = r₂
      · subst h
        rw [dif_pos rfl, dif_pos rfl, Submodule.Quotient.mk_smul]; exact ψ.map_ksmul' c _
      · rw [dif_neg h, dif_neg h]; change ψ.toFun 0 = c * 0; rw [hkd0, mul_zero]) x

lemma barTauToFun_rsmul (y : PAlg k V)
    (ψ : KDual k (EnvAlg k (PAlg k V)) (TransposeOfMap (EnvAlg k (PAlg k V)) (barF (k := k) (V := V)))) :
    (fun t : Idx1 V =>
      ((((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y : EnvAlg k (PAlg k V)) • ψ).toFun
        (Submodule.Quotient.mk (idx1Elem t)))) =
    barTauRAct y (fun t => ψ.toFun (Submodule.Quotient.mk (idx1Elem t))) := by
  let Λ := EnvAlg k (PAlg k V)
  have hkd0 : ψ.toFun 0 = 0 := by simpa using ψ.map_ksmul' 0 0
  refine palg_ind (motive := fun y =>
      (fun t : Idx1 V => ((((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y : Λ) • ψ).toFun
        (Submodule.Quotient.mk (idx1Elem t)))) =
      barTauRAct y (fun t => ψ.toFun (Submodule.Quotient.mk (idx1Elem t))))
    (by
      rw [barTauRAct_zero]
      have h0 : ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (0 : PAlg k V) : Λ) = 0 := by
        rw [MulOpposite.op_zero, TensorProduct.tmul_zero]
      rw [h0, zero_smul (EnvAlg k (PAlg k V)) ψ]; rfl)
    (fun y₁ y₂ h₁ h₂ => by
      rw [barTauRAct_add]
      have ha : ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (y₁ + y₂) : Λ) =
          1 ⊗ₜ[k] MulOpposite.op y₁ + 1 ⊗ₜ[k] MulOpposite.op y₂ := by
        rw [MulOpposite.op_add, TensorProduct.tmul_add]
      rw [ha, add_smul (M := KDual k Λ _) ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y₁)
        ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y₂) ψ, ← h₁, ← h₂]; rfl)
    (fun ⟨q₁, q₂, β⟩ c => by
      funext ⟨tu, tv, tr, tq, ta, tp, tπ⟩
      rw [barTauRAct_single]
      simp only [Pi.smul_apply, smul_eq_mul, barTauRActPath]
      change ψ.toFun (Submodule.Quotient.mk
        (MulOpposite.op ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle ⟨q₁, q₂, β⟩ c : PAlg k V)) •
          idx1Elem ⟨tu, tv, tr, tq, ta, tp, tπ⟩)) = _
      rw [idx1Elem_rsmul (k := k) β c ⟨tu, tv, tr, tq, ta, tp, tπ⟩]; dsimp only
      by_cases h : tq = q₁
      · subst h
        rw [dif_pos rfl, dif_pos rfl, Submodule.Quotient.mk_smul]; exact ψ.map_ksmul' c _
      · rw [dif_neg h, dif_neg h]; change ψ.toFun 0 = c * 0; rw [hkd0, mul_zero]) y

omit [∀ u v : V, DecidableEq (u ⟶ v)] in
lemma barHom0_span (hAcyc : IsAcyclic V) [Fintype (Idx0 V)]
    (φ₀ : HomToRing (EnvAlg k (PAlg k V)) (BarP0 k V)) :
    ∃ c : Idx0 V → k,
      φ₀ = ∑ s : Idx0 V, algebraMap k (EnvAlg k (PAlg k V))ᵐᵒᵖ (c s) • idx0Elem s := by
  let _ : Fintype (QPath V) := qpathFintype V hAcyc
  let Λ := EnvAlg k (PAlg k V)
  let bA : Module.Basis (QPath V) k (PAlg k V) := Finsupp.basisSingleOne
  let bE : Module.Basis (QPath V × QPath V) k Λ :=
    bA.tensorProduct (bA.map (MulOpposite.opLinearEquiv k))
  refine ⟨fun s => bE.repr ((homPiLeftIdemEquiv (eps0 (k := k)) eps0_idem φ₀ s.i).1)
    (⟨s.r, s.i, s.p⟩, ⟨s.i, s.q, s.π⟩), ?_⟩
  apply (homPiLeftIdemEquiv (eps0 (k := k) (V := V)) eps0_idem).injective
  ext i₀; apply RightIdem.ext
  set z := homPiLeftIdemEquiv (R := EnvAlg k (PAlg k V)) (eps0 (k := k) (V := V)) eps0_idem φ₀ i₀
  have hsum_v : ∀ (S : Finset (Idx0 V)) (F : Idx0 V → RightIdem Λ (eps0 i₀)),
      (∑ s ∈ S, F s).1 = ∑ s ∈ S, (F s).1 := fun S F => by
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert s S hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, ← ih]; rfl
  have hsm_r : ∀ (c : k) (w : RightIdem Λ (eps0 i₀)),
      (algebraMap k Λᵐᵒᵖ c • w).1 = c • w.1 := fun c w => by
    change w.1 * algebraMap k Λ c = c • w.1
    rw [← Algebra.commutes, ← Algebra.smul_def]
  simp only [map_sum, map_smul, Finset.sum_apply, hsum_v]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => (hsm_r _
    (homPiLeftIdemEquiv (eps0 (k := k)) eps0_idem (idx0Elem s) i₀)).symm)
  have hz : z.1 = ∑ pq : QPath V × QPath V, bE.repr z.1 pq • (eps0 i₀ * bE pq) := by
    conv_lhs => rw [← z.2, ← bE.sum_repr z.1]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun pq _ => mul_smul_comm _ _ _
  have heps_bE : ∀ p q : QPath V,
      eps0 (k := k) i₀ * bE (p, q) =
        if p.tgt = i₀ ∧ q.src = i₀ then bE (p, q) else 0 := fun p q => by
    have hb : bE (p, q) = (pSingle p 1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle q 1 : PAlg k V) := by
      rw [Module.Basis.tensorProduct_apply]; rfl
    rw [hb]
    rw [eps0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
    rw [palgMul_pVert_left, palgMul_pVert_right]
    by_cases hp : p.tgt = i₀ <;> by_cases hq : q.src = i₀
    · simp [hp, hq]
    · simp [hp, hq, Ne.symm hq]
    · simp [hp, hq]
    · simp [hp, hq, Ne.symm hq]
  rw [hz]
  simp_rw [heps_bE, smul_ite, smul_zero, ← Finset.sum_filter]
  symm
  have hfilt0 : ∀ s : Idx0 V,
      bE.repr ((homPiLeftIdemEquiv (eps0 (k := k)) eps0_idem φ₀ s.i).1)
        (⟨s.r, s.i, s.p⟩, ⟨s.i, s.q, s.π⟩) •
        (homPiLeftIdemEquiv (eps0 (k := k)) eps0_idem (idx0Elem s) i₀).val =
      if s.i = i₀ then
        bE.repr ((homPiLeftIdemEquiv (eps0 (k := k)) eps0_idem φ₀ s.i).1)
          (⟨s.r, s.i, s.p⟩, ⟨s.i, s.q, s.π⟩) • bE (⟨s.r, s.i, s.p⟩, ⟨s.i, s.q, s.π⟩)
      else 0 := fun s => by
    simp only [idx0Elem, LinearEquiv.apply_symm_apply]
    rcases s with ⟨si, sr, sq, sp, sπ⟩; dsimp only
    by_cases h : si = i₀
    · subst h; rw [if_pos rfl, Pi.single_eq_same]; congr 1
      exact (Module.Basis.tensorProduct_apply bA
        (bA.map (MulOpposite.opLinearEquiv k)) _ _).symm
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), RightIdem.zero_val, smul_zero]
  simp_rw [hfilt0, ← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => ((⟨s.r, s.i, s.p⟩ : QPath V), (⟨s.i, s.q, s.π⟩ : QPath V)))
    (fun ⟨si, sr, sq, sp, sπ⟩ hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨hs, hs⟩)
    (fun ⟨i₁, r₁, q₁, p₁, π₁⟩ h₁ ⟨i₂, r₂, q₂, p₂, π₂⟩ h₂ heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      subst h₁; subst h₂; cases heq; rfl)
    (fun ⟨⟨pr, pi, pp⟩, ⟨qi, qq, qπ⟩⟩ hpq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      rcases hpq with ⟨rfl, rfl⟩
      exact ⟨⟨qi, pr, qq, pp, qπ⟩, by simp, rfl⟩)
    (fun ⟨si, sr, sq, sp, sπ⟩ hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; subst hs; rfl)
-- Helper: KDual map preserves sums and zero and sub:

noncomputable def barTauEquiv (hAcyc : IsAcyclic V) :
    { e : KDual k (EnvAlg k (PAlg k V))
        (TransposeOfMap (EnvAlg k (PAlg k V)) (barF (k := k) (V := V))) ≃+ BarTau k V //
      (∀ (x : PAlg k V) (ψ),
        (e ((x ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) • ψ)).1 = barTauLAct x (e ψ).1) ∧
      (∀ (y : PAlg k V) (ψ),
        (e (((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y) • ψ)).1 = barTauRAct y (e ψ).1) } := by
  let : Fintype (QPath V) := qpathFintype V hAcyc
  letI : Fintype (Idx1 V) := idx1Fintype hAcyc
  letI : Fintype (Idx0 V) := idx0Fintype hAcyc
  let Λ := EnvAlg k (PAlg k V)
  let mkQ : HomToRing Λ (BarP1 k V) → TransposeOfMap Λ (barF (k := k) (V := V)) :=
    Submodule.Quotient.mk
  have hksmul_hom : ∀ (c : k) (φ : HomToRing Λ (BarP1 k V)),
      algebraMap k Λᵐᵒᵖ c • φ =
        ⟨{ toFun := fun y => c • φ.hom y
           map_add' := fun a b => by rw [map_add, smul_add]
           map_smul' := fun r a => by rw [φ.hom.map_smul]; simp only [RingHom.id_apply, smul_eq_mul, mul_smul_comm] }⟩ := fun c φ =>
    congrArg HomToRing.mk (LinearMap.ext fun y => by
      change φ.hom y * (algebraMap k Λᵐᵒᵖ c).unop = c • φ.hom y
      have : (algebraMap k Λᵐᵒᵖ c).unop = algebraMap k Λ c := rfl
      rw [this, ← Algebra.commutes, ← Algebra.smul_def])
  -- Show every φ : HomToRing Λ (BarP1 k V) expands uniquely in idx1Elem:
  let bA : Module.Basis (QPath V) k (PAlg k V) := Finsupp.basisSingleOne
  let bE : Module.Basis (QPath V × QPath V) k Λ :=
    bA.tensorProduct (bA.map (MulOpposite.opLinearEquiv k))
  let coeff1 : HomToRing Λ (BarP1 k V) → Idx1 V → k := fun φ t =>
    bE.repr ((homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem φ ⟨t.u, t.v, t.a⟩).1)
      (⟨t.r, t.v, t.p⟩, ⟨t.u, t.q, t.π⟩)
  have hexp1 : ∀ φ : HomToRing Λ (BarP1 k V),
      φ = ∑ t : Idx1 V, algebraMap k Λᵐᵒᵖ (coeff1 φ t) • idx1Elem (k := k) t := fun φ => by
    apply (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem).injective
    ext ⟨u₀, v₀, a₀⟩
    apply RightIdem.ext
    set z := homPiLeftIdemEquiv (R := EnvAlg k (PAlg k V)) (eps1 (k := k) (V := V)) eps1_idem φ ⟨u₀, v₀, a₀⟩
    have hsum_v : ∀ (S : Finset (Idx1 V)) (F : Idx1 V → RightIdem Λ (eps1 ⟨u₀, v₀, a₀⟩)),
        (∑ t ∈ S, F t).1 = ∑ t ∈ S, (F t).1 := fun S F => by
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert t S ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, ← ih]; rfl
    have hsm_r : ∀ (c : k) (w : RightIdem Λ (eps1 ⟨u₀, v₀, a₀⟩)),
        (algebraMap k Λᵐᵒᵖ c • w).val = c • w.val := fun c w => by
      change w.1 * algebraMap k Λ c = c • w.1
      rw [← Algebra.commutes, ← Algebra.smul_def]
    simp only [map_sum, map_smul, Finset.sum_apply, hsum_v]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ => (hsm_r (coeff1 φ t)
      (homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem (idx1Elem t) ⟨u₀, v₀, a₀⟩)).symm)
    have hz : z.1 = ∑ pq : QPath V × QPath V, bE.repr z.1 pq • (eps1 ⟨u₀, v₀, a₀⟩ * bE pq) := by
      conv_lhs => rw [← z.2, ← bE.sum_repr z.1]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun pq _ => mul_smul_comm _ _ _
    have heps_bE : ∀ p q : QPath V,
        eps1 (k := k) ⟨u₀, v₀, a₀⟩ * bE (p, q) =
          if p.tgt = v₀ ∧ q.src = u₀ then bE (p, q) else 0 := fun p q => by
      have hb : bE (p, q) = (pSingle p 1 : PAlg k V) ⊗ₜ[k] MulOpposite.op (pSingle q 1 : PAlg k V) := by
        rw [Module.Basis.tensorProduct_apply]; rfl
      rw [hb]
      rw [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
      change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
      rw [palgMul_pVert_left, palgMul_pVert_right]
      by_cases hp : p.tgt = v₀ <;> by_cases hq : q.src = u₀
      · simp [hp, hq]
      · simp [hp, hq, Ne.symm hq]
      · simp [hp, hq]
      · simp [hp, hq, Ne.symm hq]
    rw [hz]
    simp_rw [heps_bE, smul_ite, smul_zero, ← Finset.sum_filter]
    symm
    have hfilt1 : ∀ t : Idx1 V,
        coeff1 φ t • (homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem (idx1Elem t) ⟨u₀, v₀, a₀⟩).val =
        if (⟨t.u, t.v, t.a⟩ : QArrow V) = ⟨u₀, v₀, a₀⟩ then
          coeff1 φ t • bE (⟨t.r, t.v, t.p⟩, ⟨t.u, t.q, t.π⟩)
        else 0 := fun t => by
      simp only [idx1Elem, LinearEquiv.apply_symm_apply]
      rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩; dsimp only
      by_cases h : (⟨tu, tv, ta⟩ : QArrow V) = ⟨u₀, v₀, a₀⟩
      · cases h; rw [if_pos rfl, Pi.single_eq_same]; congr 1
        exact (Module.Basis.tensorProduct_apply bA
          (bA.map (MulOpposite.opLinearEquiv k)) _ _).symm
      · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), RightIdem.zero_val, smul_zero]
    simp_rw [hfilt1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => ((⟨t.r, t.v, t.p⟩ : QPath V), (⟨t.u, t.q, t.π⟩ : QPath V)))
      ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      cases ht; simp
    · rintro ⟨u₁, v₁, r₁, q₁, a₁, p₁, π₁⟩ h₁ ⟨u₂, v₂, r₂, q₂, a₂, p₂, π₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      cases h₁; cases h₂; cases heq; rfl
    · rintro ⟨⟨pr, pv, pp⟩, ⟨qu, qq, qπ⟩⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      rcases hpq with ⟨rfl, rfl⟩
      exact ⟨⟨qu, pv, pr, qq, a₀, pp, qπ⟩, by simp, rfl⟩
    · rintro ⟨tu, tv, tr, tq, ta, tp, tπ⟩ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      cases ht; rfl
  -- Similarly every φ₀ : HomToRing Λ (BarP0 k V) is a k-linear combination of idx0Elem:
  have hspan0 := barHom0_span (k := k) hAcyc
  have hkd_zero : ∀ ψ : KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V))),
      ψ.toFun 0 = 0 := fun ψ => by
    have := ψ.map_ksmul' 0 0; simpa using this
  have hkd_sum : ∀ {α : Type} (ψ : KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V))))
      (S : Finset α) (F : α → TransposeOfMap Λ (barF (k := k) (V := V))),
      ψ.toFun (∑ x ∈ S, F x) = ∑ x ∈ S, ψ.toFun (F x) := fun ψ S F => by
    classical
    induction S using Finset.induction_on with
    | empty => exact hkd_zero ψ
    | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ψ.map_add', ih]
  have hkd_sub : ∀ (ψ : KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V)))) a b,
      ψ.toFun (a - b) = ψ.toFun a - ψ.toFun b := fun ψ a b => by
    exact eq_sub_of_add_eq (by rw [← ψ.map_add', sub_add_cancel])
  have hcoeff1_add : ∀ φ₁ φ₂ t, coeff1 (φ₁ + φ₂) t = coeff1 φ₁ t + coeff1 φ₂ t :=
    fun φ₁ φ₂ t => by
      dsimp only [coeff1]; rw [map_add]
      change bE.repr (_ + _) _ = _; rw [map_add, Finsupp.add_apply]
  have hcoeff1_ksmul : ∀ (c : k) φ t,
      coeff1 (algebraMap k Λᵐᵒᵖ c • φ) t = c * coeff1 φ t := fun c φ t => by
    have : (homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem (algebraMap k Λᵐᵒᵖ c • φ)
        ⟨t.u, t.v, t.a⟩).1 =
        c • (homPiLeftIdemEquiv (eps1 (k := k)) eps1_idem φ ⟨t.u, t.v, t.a⟩).1 := by
      rw [map_smul]; change _ * algebraMap k Λ c = _
      rw [← Algebra.commutes, ← Algebra.smul_def]
    dsimp only [coeff1]; rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
  let toBT : KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V))) → BarTau k V := fun ψ =>
    ⟨fun t => ψ.toFun (mkQ (idx1Elem t)), by
      rw [LinearMap.mem_ker]; ext s
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have h0 : ψ.toFun (mkQ (ringDualMap Λ barF (idx0Elem s))) = 0 := by
        have : mkQ (ringDualMap Λ barF (idx0Elem s)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨idx0Elem s, rfl⟩
        rw [this, hkd_zero]
      rw [ringDualMap_barF_idx0] at h0
      have hmk_sum : ∀ {α : Type} (S : Finset α) (F : α → HomToRing Λ (BarP1 k V)),
          mkQ (∑ x ∈ S, F x) = ∑ x ∈ S, mkQ (F x) := fun S F => map_sum (Submodule.mkQ _) F S
      change ψ.toFun (mkQ (_ - _)) = 0 at h0
      rw [show mkQ _ = mkQ _ - mkQ _ from map_sub (Submodule.mkQ _) _ _, hkd_sub] at h0
      simp_rw [hmk_sum, hkd_sum] at h0
      exact h0⟩
  have hcoeff1_idx1 : ∀ t₀ t : Idx1 V,
      coeff1 (idx1Elem (k := k) t₀) t = @ite _ (t = t₀) (Classical.propDecidable _) 1 0 :=
    fun t₀ t => by
      have happ := congrFun (LinearEquiv.apply_symm_apply
        (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem)
        (Pi.single ⟨t₀.u, t₀.v, t₀.a⟩
          ⟨pSingle ⟨t₀.r, t₀.v, t₀.p⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨t₀.u, t₀.q, t₀.π⟩ 1),
           by simp only [eps1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
              change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
              rw [palgMul_pVert_left, palgMul_pVert_right]; simp⟩)) ⟨t.u, t.v, t.a⟩
      have happ' : (homPiLeftIdemEquiv (eps1 (k := k) (V := V)) eps1_idem (idx1Elem t₀)
          ⟨t.u, t.v, t.a⟩).1 =
          (Pi.single (M := fun a : QArrow V => RightIdem Λ (eps1 a)) ⟨t₀.u, t₀.v, t₀.a⟩
            ⟨pSingle ⟨t₀.r, t₀.v, t₀.p⟩ 1 ⊗ₜ[k] MulOpposite.op (pSingle ⟨t₀.u, t₀.q, t₀.π⟩ 1),
             by dsimp only [eps1]; rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
                change palgMul _ _ ⊗ₜ[k] MulOpposite.op (palgMul _ _) = _
                rw [palgMul_pVert_left, palgMul_pVert_right]; simp⟩ ⟨t.u, t.v, t.a⟩).1 :=
        congrArg RightIdem.val happ
      dsimp only [coeff1]; rw [happ']
      by_cases ha : (⟨t.u, t.v, t.a⟩ : QArrow V) = ⟨t₀.u, t₀.v, t₀.a⟩
      · rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        rcases t₀ with ⟨u₀, v₀, r₀, q₀, a₀, p₀, π₀⟩
        cases ha; rw [Pi.single_eq_same]
        have hb : (pSingle ⟨r₀, tv, p₀⟩ 1 : PAlg k V) ⊗ₜ[k]
            MulOpposite.op (pSingle ⟨tu, q₀, π₀⟩ 1 : PAlg k V) =
            bE (⟨r₀, tv, p₀⟩, ⟨tu, q₀, π₀⟩) := (Module.Basis.tensorProduct_apply bA
              (bA.map (MulOpposite.opLinearEquiv k)) _ _).symm
        change bE.repr (pSingle _ 1 ⊗ₜ[k] MulOpposite.op (pSingle _ 1)) _ = _
        rw [hb, Module.Basis.repr_self]
        by_cases heq : ((⟨tr, tv, tp⟩, ⟨tu, tq, tπ⟩) : QPath V × QPath V) =
            (⟨r₀, tv, p₀⟩, ⟨tu, q₀, π₀⟩)
        · cases heq; simp
        · classical
          dsimp only; rw [Finsupp.single_eq_of_ne heq, if_neg (fun h2 => heq (by cases h2; rfl))]
      · rw [Pi.single_eq_of_ne ha, if_neg (fun h => ha (by subst h; rfl)),
            RightIdem.zero_val, map_zero, Finsupp.zero_apply]
  let fromBT : BarTau k V → KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V))) := fun f =>
    let raw : HomToRing Λ (BarP1 k V) → k := fun φ => ∑ t : Idx1 V, coeff1 φ t * f.1 t
    have hraw_add : ∀ φ₁ φ₂, raw (φ₁ + φ₂) = raw φ₁ + raw φ₂ := fun φ₁ φ₂ => by
      simp only [raw, hcoeff1_add, add_mul, Finset.sum_add_distrib]
    have hraw_ksmul : ∀ c φ, raw (algebraMap k Λᵐᵒᵖ c • φ) = c * raw φ := fun c φ => by
      simp only [raw, hcoeff1_ksmul, mul_assoc, Finset.mul_sum]
    have hraw_idx1 : ∀ t₀ : Idx1 V, raw (idx1Elem t₀) = f.1 t₀ := fun t₀ => by
      simp only [raw, hcoeff1_idx1 t₀, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single t₀]; · simp
      · intro t _ hne; exact if_neg hne
      · simp
    have hraw_zero : raw 0 = 0 := by simpa using hraw_ksmul 0 0
    have hraw_sum : ∀ {α : Type} (S : Finset α) (F : α → HomToRing Λ (BarP1 k V)),
        raw (∑ x ∈ S, F x) = ∑ x ∈ S, raw (F x) := fun S F => by
      classical
      induction S using Finset.induction_on with
      | empty => exact hraw_zero
      | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hraw_add, ih]
    have hraw_sub : ∀ a b, raw (a - b) = raw a - raw b := fun a b =>
      eq_sub_of_add_eq (by rw [← hraw_add, sub_add_cancel])
    have hraw_van : ∀ φ ∈ LinearMap.range (ringDualMap Λ (barF (k := k) (V := V))),
        raw φ = 0 := by
      rintro _ ⟨φ₀, rfl⟩
      obtain ⟨c, rfl⟩ := hspan0 φ₀
      simp only [map_sum, map_smul, hraw_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hraw_ksmul, ringDualMap_barF_idx0, hraw_sub, hraw_sum, hraw_sum]
      simp_rw [hraw_sum, hraw_idx1]
      have hf0 := congrFun (LinearMap.mem_ker.mp f.2) s
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hf0
      rw [hf0, mul_zero]
    { toFun := fun z => Quotient.liftOn' z raw fun φ₁ φ₂ hrel => by
        have h1 : raw (-φ₁ + φ₂) = 0 := hraw_van _ (QuotientAddGroup.leftRel_apply.mp hrel)
        rw [hraw_add] at h1
        have h3 : raw φ₁ + raw (-φ₁) = 0 := by rw [← hraw_add, add_neg_cancel, hraw_zero]
        rw [eq_neg_of_add_eq_zero_right h3] at h1
        exact neg_add_eq_zero.mp h1
      map_add' := fun z₁ z₂ => Quotient.inductionOn₂' z₁ z₂ hraw_add
      map_ksmul' := fun c z => Quotient.inductionOn' z (hraw_ksmul c) }
  let e : KDual k Λ (TransposeOfMap Λ (barF (k := k) (V := V))) ≃+ BarTau k V :=
    { toFun := toBT
      invFun := fromBT
      map_add' := fun _ _ => rfl
      left_inv := fun ψ => KDual.ext fun z => Quotient.inductionOn' z fun φ => by
        change ∑ t : Idx1 V, coeff1 φ t * ψ.toFun (mkQ (idx1Elem t)) = ψ.toFun (mkQ φ)
        conv_rhs => rw [hexp1 φ]
        change _ = ψ.toFun ((Submodule.mkQ (LinearMap.range (ringDualMap Λ barF))) (∑ t : Idx1 V, _))
        rw [map_sum, hkd_sum]
        exact Finset.sum_congr rfl fun t _ => (ψ.map_ksmul' _ _).symm
      right_inv := fun f => Subtype.ext (funext fun t₀ => by
        change ∑ t : Idx1 V, coeff1 (idx1Elem t₀) t * f.1 t = f.1 t₀
        simp only [hcoeff1_idx1 t₀, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single t₀]; · simp
        · intro t _ hne; exact if_neg hne
        · simp) }
  exact ⟨e, barTauToFun_lsmul, barTauToFun_rsmul⟩

end BarResolution

/-! ## Section 5: Necessity (`→`) — Projective decomposition, hereditary resolution, & Coxeter square -/

section Necessity

variable {k W : Type} [Field k] [Fintype W] [DecidableEq W] [Quiver.{0, 0} W]
  [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)]

/-- The arrow-action subspace `J • M` of a left `PAlg k W`-module `M`. -/
noncomputable def radSub (k W M : Type) [Field k] [Fintype W] [Quiver.{0, 0} W]
    [AddCommGroup M] [Module k M] [Module (PAlg k W) M] : Submodule k M :=
  Submodule.span k { z : M | ∃ (a : QArrow W) (m : M), z = pArr (k := k) a.arr • m }

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma radSub_eq_top_imp_subsingleton (hAcyc : IsAcyclic W)
    {M : Type} [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] (htop : radSub k W M = ⊤) :
    Subsingleton M := by
  let K : ℕ → Submodule k M := fun n =>
    Submodule.span k { z : M | ∃ (p : QPath W) (m : M),
      n ≤ p.path.length ∧ z = (pSingle p 1 : PAlg k W) • m }
  have h1 : (⊤ : Submodule k M) ≤ K 1 := by
    rw [← htop]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u, v, e⟩, m, rfl⟩
    exact Submodule.subset_span ⟨⟨u, v, Quiver.Path.nil.cons e⟩, m, by simp, rfl⟩
  have hind : ∀ n : ℕ, (⊤ : Submodule k M) ≤ K n := fun n => by
    induction n with
    | zero =>
      intro m _
      have hm : m = ∑ v : W, (pVert (k := k) v) • m := by
        rw [← Finset.sum_smul]; exact (one_smul (PAlg k W) m).symm
      rw [hm]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.subset_span ⟨⟨v, v, .nil⟩, m, Nat.zero_le _, rfl⟩
    | succ n ih =>
      refine le_trans ih (Submodule.span_le.mpr ?_)
      rintro _ ⟨⟨u, v, p⟩, m, hlen, rfl⟩
      refine Submodule.span_induction (fun z hz => ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact add_mem h₁ h₂)
        (fun c _ _ h => by rw [smul_comm]; exact Submodule.smul_mem _ c h) (h1 trivial : m ∈ K 1)
      rcases hz with ⟨⟨u', v', q⟩, m', hqlen, rfl⟩
      rw [← mul_smul]
      by_cases huv : v' = u
      · subst huv; rw [pSingle_comp]
        exact Submodule.subset_span ⟨⟨u', v, q.comp p⟩, m',
          by dsimp only at *; rw [Quiver.Path.length_comp]; omega, rfl⟩
      · have h0 : (pSingle ⟨u, v, p⟩ 1 : PAlg k W) * pSingle ⟨u', v', q⟩ 1 = 0 := by
          change palgMul _ _ = _; simp [palgMul_single_single, qpathMul, huv]
        rw [h0, zero_smul]; exact zero_mem _
  refine Subsingleton.intro fun a b => sub_eq_zero.mp ?_
  have hmem : a - b ∈ K (Fintype.card W) := hind (Fintype.card W) trivial
  have hempty : { z : M | ∃ (p : QPath W) (m : M),
      Fintype.card W ≤ p.path.length ∧ z = (pSingle p 1 : PAlg k W) • m } = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨p, m, hlen, _⟩; exact absurd (path_length_lt_card hAcyc p.path) (by omega)
  change a - b ∈ Submodule.span k _ at hmem
  rw [hempty, Submodule.span_empty] at hmem
  exact hmem

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma pVert_smul_radSub {M : Type} [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] (i : W) {z : M} (hz : z ∈ radSub k W M) :
    (pVert (k := k) i) • z ∈ radSub k W M := by
  refine Submodule.span_induction (fun z hz => ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact add_mem h₁ h₂)
    (fun c _ _ h => by rw [smul_comm]; exact Submodule.smul_mem _ c h) hz
  rcases hz with ⟨⟨u, v, e⟩, m, rfl⟩
  rw [← mul_smul]
  by_cases hvi : v = i
  · subst hvi; rw [pVert_mul_pArr]; exact Submodule.subset_span ⟨⟨u, v, e⟩, m, rfl⟩
  · have : pVert (k := k) i * pArr e = 0 := by
      change palgMul _ _ = _; simp [pArr, palgMul_pVert_left, hvi]
    rw [this, zero_smul]; exact zero_mem _

noncomputable def topVertexEndo (M : Type) [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] (i : W) :
    (M ⧸ radSub k W M) →ₗ[k] (M ⧸ radSub k W M) :=
  Submodule.mapQ (radSub k W M) (radSub k W M)
    { toFun := fun m => pVert (k := k) i • m
      map_add' := fun a b => smul_add _ a b
      map_smul' := fun c a => smul_comm _ c a }
    (fun _ hz => pVert_smul_radSub i hz)

noncomputable def topL (M : Type) [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] (i : W) : ℕ :=
  Module.finrank k (LinearMap.range (topVertexEndo (k := k) (W := W) M i))

noncomputable def vertEndo (M : Type) [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] (r : W) : M →ₗ[k] M where
  toFun m := pVert (k := k) r • m
  map_add' a b := smul_add _ a b
  map_smul' c a := smul_comm _ c a

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma topL_congr {M N : Type} [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] [AddCommGroup N] [Module k N] [Module (PAlg k W) N]
    [IsScalarTower k (PAlg k W) N] (e : M ≃ₗ[PAlg k W] N) (i : W) :
    topL (k := k) (W := W) M i = topL (k := k) (W := W) N i := by
  let eK : M ≃ₗ[k] N :=
    { e.toAddEquiv with
      map_smul' := fun c m => by
        change e (c • m) = c • e m
        rw [← algebraMap_smul (PAlg k W) c m, e.map_smul, algebraMap_smul] }
  have hrad : Submodule.map eK.toLinearMap (radSub k W M) = radSub k W N := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, radSub, Submodule.span_le]
      rintro _ ⟨a, m, rfl⟩
      change e (pArr a.arr • m) ∈ radSub k W N
      rw [e.map_smul]; exact Submodule.subset_span ⟨a, e m, rfl⟩
    · rw [radSub, Submodule.span_le]
      rintro _ ⟨a, n, rfl⟩
      refine ⟨pArr a.arr • e.symm n, Submodule.subset_span ⟨a, e.symm n, rfl⟩, ?_⟩
      change e (pArr a.arr • e.symm n) = _
      rw [e.map_smul, e.apply_symm_apply]
  let eQ : (M ⧸ radSub k W M) ≃ₗ[k] (N ⧸ radSub k W N) :=
    Submodule.Quotient.equiv _ _ eK hrad
  exact LinearEquiv.finrank_eq <| LinearEquiv.ofBijective
    (f := ({ toFun := fun x => ⟨eQ x.1, by
               obtain ⟨q, hq⟩ := x.2
               induction q using Quotient.inductionOn' with
               | h m =>
                 refine ⟨eQ (Submodule.Quotient.mk m), ?_⟩
                 rw [← hq]; exact congrArg Submodule.Quotient.mk (e.map_smul (pVert i) m).symm⟩
             map_add' := fun a b => Subtype.ext (map_add eQ a.1 b.1)
             map_smul' := fun c a => Subtype.ext (map_smul eQ c a.1) } :
      LinearMap.range (topVertexEndo (k := k) M i) →ₗ[k]
        LinearMap.range (topVertexEndo (k := k) N i)))
    ⟨fun a b h => Subtype.ext (eQ.injective (congrArg Subtype.val h)),
     fun y => by
      obtain ⟨q, hq⟩ := y.2
      obtain ⟨q₀, rfl⟩ := eQ.surjective q
      induction q₀ using Quotient.inductionOn' with
      | h m =>
        refine ⟨⟨topVertexEndo M i (Submodule.Quotient.mk m), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
        rw [← hq]; exact congrArg Submodule.Quotient.mk (e.map_smul (pVert i) m)⟩

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma topL_pi {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → Type)
    [∀ j, AddCommGroup (M j)] [∀ j, Module k (M j)] [∀ j, Module (PAlg k W) (M j)]
    [∀ j, IsScalarTower k (PAlg k W) (M j)] [∀ j, Module.Finite k (M j)] (i : W) :
    topL (k := k) (W := W) (∀ j, M j) i = ∑ j : ι, topL (k := k) (W := W) (M j) i := by
  let toP : ((∀ j, M j) ⧸ radSub k W (∀ j, M j)) →ₗ[k] (∀ j, M j ⧸ radSub k W (M j)) :=
    Submodule.liftQ _
      { toFun := fun f j => Submodule.Quotient.mk (f j)
        map_add' := fun _ _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => rfl }
      (by
        rw [radSub, Submodule.span_le]
        rintro _ ⟨a, f, rfl⟩
        change (fun j : ι => Submodule.Quotient.mk (p := radSub k W (M j)) (pArr (k := k) a.arr • f j)) = 0
        ext j
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨a, f j, rfl⟩))
  let hbij : LinearMap.range (topVertexEndo (k := k) (∀ j, M j) i) ≃ₗ[k]
      (∀ j, LinearMap.range (topVertexEndo (k := k) (M j) i)) :=
    { toFun := fun x j => ⟨toP x.1 j, by
        obtain ⟨q, hq⟩ := x.2; rw [← hq]
        induction q using Quotient.inductionOn' with
        | h f => exact ⟨Submodule.Quotient.mk (f j), rfl⟩⟩
      invFun := fun g =>
        ⟨Submodule.Quotient.mk (fun j => pVert (k := k) i • Quotient.out (g j).1),
         ⟨Submodule.Quotient.mk (fun j => Quotient.out (g j).1), rfl⟩⟩
      map_add' := fun a b => funext fun j => Subtype.ext (by
        change (toP (a.1 + b.1)) j = _; rw [map_add]; rfl)
      map_smul' := fun c a => funext fun j => Subtype.ext (by
        change (toP (c • a.1)) j = _; rw [map_smul]; rfl)
      left_inv := fun ⟨_, q, hq⟩ => Subtype.ext (by
        subst hq; dsimp only
        induction q using Quotient.inductionOn' with
        | h f =>
          apply (Submodule.Quotient.eq _).mpr
          have hsum : (fun j : ι => pVert (k := k) i • Quotient.out
                (Submodule.Quotient.mk (p := radSub k W (M j)) (pVert (k := k) i • f j))) -
                (fun j : ι => pVert (k := k) i • f j) =
                ∑ j : ι, Pi.single j (pVert (k := k) i •
                  (Quotient.out (Submodule.Quotient.mk (p := radSub k W (M j))
                    (pVert (k := k) i • f j)) - f j)) := by
            funext j₀
            simp only [Pi.sub_apply, Finset.sum_apply, smul_sub]
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hne; exact Pi.single_eq_of_ne (M := M) (Ne.symm hne) _
            · intro h; exact absurd (Finset.mem_univ j₀) h
          change (fun j : ι => pVert (k := k) i • Quotient.out
              (Submodule.Quotient.mk (p := radSub k W (M j)) (pVert (k := k) i • f j))) -
              (fun j : ι => pVert (k := k) i • f j) ∈ _
          rw [hsum]
          refine Submodule.sum_mem _ fun j _ => ?_
          have hmem : Quotient.out (Submodule.Quotient.mk (p := radSub k W (M j))
              (pVert (k := k) i • f j)) - pVert (k := k) i • f j ∈ radSub k W (M j) :=
            (Submodule.Quotient.eq _).mp (Quotient.out_eq _)
          have hmem2 : pVert (k := k) i •
              (Quotient.out (Submodule.Quotient.mk (p := radSub k W (M j)) (pVert (k := k) i • f j)) -
                f j) ∈ radSub k W (M j) := by
            have := pVert_smul_radSub i hmem
            rwa [smul_sub, ← mul_smul, pVert_idem, ← smul_sub] at this
          refine Submodule.span_induction (fun z hz => ?_)
            (by rw [Pi.single_zero]; exact zero_mem _)
            (fun _ _ _ _ h₁ h₂ => by rw [Pi.single_add]; exact add_mem h₁ h₂)
            (fun c _ _ h => by rw [Pi.single_smul]; exact Submodule.smul_mem _ c h) hmem2
          rcases hz with ⟨a, m, rfl⟩
          have : Pi.single j (pArr (k := k) a.arr • m) = pArr (k := k) a.arr • Pi.single j m := by
            ext j₁; by_cases hj : j₁ = j
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
          rw [this]; exact Submodule.subset_span ⟨a, Pi.single j m, rfl⟩)
      right_inv := fun g => funext fun j => Subtype.ext (by
        obtain ⟨qj, hqj⟩ := (g j).2
        induction qj using Quotient.inductionOn' with
        | h mj =>
          have h1 : Submodule.Quotient.mk (p := radSub k W (M j)) (Quotient.out (g j).1) =
              (g j).1 := Quotient.out_eq _
          have h2 : topVertexEndo (M j) i (Submodule.Quotient.mk (Quotient.out (g j).1)) =
              topVertexEndo (M j) i (g j).1 := congrArg _ h1
          show Submodule.Quotient.mk (pVert (k := k) i • Quotient.out (g j).1) = (g j).1
          exact h2.trans (by rw [← hqj]; exact congrArg (Submodule.Quotient.mk (p := radSub k W (M j))) (show pVert (k := k) i • (pVert (k := k) i • mj) = pVert (k := k) i • mj by rw [← mul_smul, pVert_idem]))) }
  rw [topL, LinearEquiv.finrank_eq hbij, Module.finrank_pi_fintype]
  rfl

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma topL_prod {M N : Type} [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module (PAlg k W) N]
    [IsScalarTower k (PAlg k W) N] [Module.Finite k N] (i : W) :
    topL (k := k) (W := W) (M × N) i = topL (k := k) M i + topL (k := k) N i := by
  let fam : Bool → Type := fun b => cond b M N
  let : ∀ b, AddCommGroup (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  let : ∀ b, Module k (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  let : ∀ b, Module (PAlg k W) (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  let : ∀ b, IsScalarTower k (PAlg k W) (fam b) :=
    fun b => by cases b <;> dsimp [fam] <;> infer_instance
  let : ∀ b, Module.Finite k (fam b) := fun b => by cases b <;> dsimp [fam] <;> infer_instance
  let e : (M × N) ≃ₗ[PAlg k W] (∀ b : Bool, fam b) :=
    { toFun := fun x b => match b with | true => x.1 | false => x.2
      invFun := fun f => (f true, f false)
      map_add' := fun _ _ => funext fun b => by cases b <;> rfl
      map_smul' := fun _ _ => funext fun b => by cases b <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun b => by cases b <;> rfl }
  rw [topL_congr e, topL_pi]
  simp [fam]

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma topL_leftIdem (j i : W) :
    topL (k := k) (W := W) (LeftIdem (PAlg k W) (pVert j)) i = if i = j then 1 else 0 := by
  let M := LeftIdem (PAlg k W) (pVert (k := k) j)
  have hrad_iff : ∀ (x : PAlg k W) (hx : x * pVert j = x),
      (⟨x, hx⟩ : M) ∈ radSub k W M ↔ x ⟨j, j, .nil⟩ = 0 := by
    intro x hx
    constructor
    · intro hmem
      change (⟨x, hx⟩ : M).1 ⟨j, j, .nil⟩ = 0
      refine Submodule.span_induction (fun z hz => ?_) rfl
        (fun a b _ _ h₁ h₂ => by
          rw [LeftIdem.add_val, palg_add_apply, h₁, h₂, add_zero])
        (fun c a _ h => by
          have hca : (c • a).1 = c • a.1 := (Algebra.smul_def c a.1).symm
          show ((c • a).1 : QPath W →₀ k) ⟨j, j, .nil⟩ = 0
          rw [hca]; change c * a.1 ⟨j, j, .nil⟩ = 0; rw [h, mul_zero]) hmem
      rcases hz with ⟨⟨u, v, e⟩, m, rfl⟩
      show (palgMul (pArr (k := k) e) m.1) ⟨j, j, .nil⟩ = 0
      refine palg_ind (motive := fun y : PAlg k W => (palgMul (pArr (k := k) e) y) ⟨j, j, .nil⟩ = 0)
        (by rw [palgMul_zero_right]; rfl)
        (fun a b h₁ h₂ => by
          rw [palgMul_add_right]
          change (palgMul (pArr (k := k) e) a) ⟨j, j, .nil⟩ + (palgMul (pArr (k := k) e) b) ⟨j, j, .nil⟩ = 0
          rw [h₁, h₂, add_zero])
        (fun ⟨pu, pv, pp⟩ c => by
          dsimp only [pArr]; rw [palgMul_single_single, one_mul]
          by_cases h : pv = u
          · subst h; simp only [qpathMul, dite_true, smul_pSingle, mul_one]
            refine Finsupp.single_eq_of_ne (a := (⟨pu, v, pp.cons e⟩ : QPath W)) (a' := (⟨j, j, .nil⟩ : QPath W)) fun heq => ?_
            have hlen := congrArg (fun q : QPath W => q.path.length) heq
            simp at hlen
          · simp [qpathMul, h]) m.1
    · intro h0
      have hdecomp : x = (x : QPath W →₀ k).sum fun p c => c • (pSingle p 1 * pVert j) := by
        conv_lhs => rw [← hx]
        clear hx h0
        exact palg_ind (motive := fun z : PAlg k W =>
            z * pVert j = (z : QPath W →₀ k).sum fun p c => c • (pSingle p 1 * pVert j))
          (by rw [zero_mul]; exact Finsupp.sum_zero_index.symm)
          (fun a b h₁ h₂ => by
            rw [add_mul, h₁, h₂]
            exact (@Finsupp.sum_add_index' (QPath W) k (PAlg k W) _ _ (a : QPath W →₀ k) (b : QPath W →₀ k) _
              (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)).symm)
          (fun p c => by
            change _ = (Finsupp.single p c).sum fun p' c' => c' • (pSingle p' 1 * pVert j)
            rw [@Finsupp.sum_single_index (QPath W) k (PAlg k W) _ _ p c _ (zero_smul k _)]
            have hc : (pSingle p c : PAlg k W) = c • pSingle p 1 := by rw [smul_pSingle, mul_one]
            conv_lhs => rw [hc]
            exact smul_mul_assoc c (pSingle p 1) (pVert j)) x
      have hsub : (⟨x, hx⟩ : M) = (x : QPath W →₀ k).sum fun p c =>
          c • (⟨pSingle p 1 * pVert j, by rw [mul_assoc, pVert_idem]⟩ : M) := by
        apply LeftIdem.ext
        have hval : ∀ f : QPath W →₀ k,
            (Finsupp.sum f fun p c =>
              c • (⟨pSingle p 1 * pVert j, by rw [mul_assoc, pVert_idem]⟩ : M)).1 =
            Finsupp.sum f fun p c => c • (pSingle p 1 * pVert j) := fun f =>
          Finsupp.induction_linear f rfl (fun a b h₁ h₂ => by
            rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _),
              Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _), ← h₁, ← h₂]; rfl)
            (fun p c => by
              rw [@Finsupp.sum_single_index (QPath W) k M _ _ p c _ (zero_smul k _),
                @Finsupp.sum_single_index (QPath W) k (PAlg k W) _ _ p c _ (zero_smul k _)]
              exact (Algebra.smul_def c _).symm)
        exact hdecomp.trans (hval (x : QPath W →₀ k)).symm
      rw [hsub]
      refine Submodule.sum_mem _ fun ⟨pu, pv, pp⟩ hp => ?_
      by_cases hpu : j = pu
      · subst hpu
        cases pp with
        | nil =>
          change (x ⟨j, j, .nil⟩) • _ ∈ _
          rw [h0, zero_smul]; exact zero_mem _
        | @cons w _ pp' e =>
          refine Submodule.smul_mem _ _ ?_
          have hmul : pArr (k := k) e * (pSingle ⟨j, w, pp'⟩ 1 * pVert j) =
              (pSingle ⟨j, pv, pp'.cons e⟩ 1 : PAlg k W) * pVert j := by
            have hpe : (pArr (k := k) e) * pSingle ⟨j, w, pp'⟩ 1 = pSingle ⟨j, pv, pp'.cons e⟩ 1 :=
              pSingle_comp (k := k) pp' (Quiver.Path.nil.cons e)
            rw [← mul_assoc, hpe]
          exact Submodule.subset_span ⟨⟨w, pv, e⟩,
            ⟨pSingle ⟨j, w, pp'⟩ 1 * pVert j, by rw [mul_assoc, pVert_idem]⟩,
            LeftIdem.ext hmul.symm⟩
      · have h0' : (pSingle ⟨pu, pv, pp⟩ 1 : PAlg k W) * pVert j = 0 := by
          change palgMul _ _ = _; simp [palgMul_pVert_right, hpu]
        have : (⟨pSingle ⟨pu, pv, pp⟩ 1 * pVert j, by rw [mul_assoc, pVert_idem]⟩ : M) = 0 :=
          LeftIdem.ext h0'
        change (x : QPath W →₀ k) ⟨pu, pv, pp⟩ • (⟨pSingle ⟨pu, pv, pp⟩ 1 * pVert j, _⟩ : M) ∈ _
        rw [this, smul_zero]; exact zero_mem _
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    let φ : LinearMap.range (topVertexEndo (k := k) M i) →ₗ[k] k :=
      { toFun := fun z =>
          (Submodule.liftQ (radSub k W M)
            ({ toFun := fun m : M => m.1 ⟨i, i, .nil⟩
               map_add' := fun a b => Finsupp.add_apply (a.1 : QPath W →₀ k) (b.1 : QPath W →₀ k) _
               map_smul' := fun c a => by
                 have hca : (c • a).1 = c • a.1 := (Algebra.smul_def c a.1).symm
                 show ((c • a).1 : QPath W →₀ k) ⟨i, i, .nil⟩ = c • (a.1 : QPath W →₀ k) ⟨i, i, .nil⟩
                 rw [hca]; exact Finsupp.smul_apply c (a.1 : QPath W →₀ k) _ } : M →ₗ[k] k)
            (fun m hm => (hrad_iff m.1 m.2).mp hm)) z.1
        map_add' := fun a b => map_add _ a.1 b.1
        map_smul' := fun c a => map_smul _ c a.1 }
    have hbij : Function.Bijective φ := by
      refine ⟨fun a b hab => Subtype.ext ?_, fun c => ?_⟩
      · rcases a with ⟨_, qa, rfl⟩; rcases b with ⟨_, qb, rfl⟩; dsimp only at hab ⊢
        induction qa using Quotient.inductionOn' with | h ma =>
        induction qb using Quotient.inductionOn' with | h mb =>
        apply (Submodule.Quotient.eq _).mpr
        apply (hrad_iff _ _).mpr
        have hab' : (pVert (k := k) i • ma).1 ⟨i, i, .nil⟩ = (pVert (k := k) i • mb).1 ⟨i, i, .nil⟩ := hab
        rw [palg_add_apply, LeftIdem.neg_val, palg_neg_apply]; change (pVert (k := k) i • ma).1 _ + -(pVert (k := k) i • mb).1 _ = 0; rw [hab', add_neg_cancel]
      · let m₀ : M := ⟨c • pVert i, by rw [smul_mul_assoc, pVert_idem]⟩
        refine ⟨⟨topVertexEndo M i (Submodule.Quotient.mk m₀), ⟨_, rfl⟩⟩, ?_⟩
        change ((pVert i * (c • pVert i) : PAlg k W) : QPath W →₀ k) ⟨i, i, .nil⟩ = c
        rw [mul_smul_comm, pVert_idem]
        change (c • Finsupp.single (⟨i, i, .nil⟩ : QPath W) (1 : k)) ⟨i, i, .nil⟩ = c
        simp
    rw [topL, LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij), Module.finrank_self]
  · rw [if_neg hij]
    have hsub : Subsingleton (LinearMap.range (topVertexEndo (k := k) M i)) := by
      refine Subsingleton.intro fun a b => ?_
      have h0 : ∀ x : LinearMap.range (topVertexEndo (k := k) M i), x = 0 := fun x => by
        apply Subtype.ext; obtain ⟨q, hqx⟩ := x.2; change x.1 = 0; rw [← hqx]
        induction q using Quotient.inductionOn' with | h m =>
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        apply (hrad_iff _ _).mpr
        show (palgMul (pVert (k := k) i) m.1) ⟨j, j, .nil⟩ = 0
        exact palg_ind (motive := fun y : PAlg k W => (palgMul (pVert (k := k) i) y) ⟨j, j, .nil⟩ = 0)
          (by rw [palgMul_zero_right]; rfl)
          (fun a b h₁ h₂ => by
            rw [palgMul_add_right]
            change (palgMul (pVert (k := k) i) a) ⟨j, j, .nil⟩ + (palgMul (pVert (k := k) i) b) ⟨j, j, .nil⟩ = 0
            rw [h₁, h₂, add_zero])
          (fun p c => by
            rw [palgMul_pVert_left]
            by_cases hp : p.tgt = i
            · rw [if_pos hp]
              exact Finsupp.single_eq_of_ne (fun heq => hij (by rw [← hp, ← heq]))
            · rw [if_neg hp]; rfl) m.1
      rw [h0 a, h0 b]
    exact Module.finrank_zero_of_subsingleton

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma leftIdem_finrank_vert (hAcyc : IsAcyclic W) (j r : W) :
    let : Fintype (Quiver.Path j r) := pathFintype hAcyc j r
    Module.finrank k (LinearMap.range (vertEndo (k := k)
      (LeftIdem (PAlg k W) (pVert j)) r)) = Fintype.card (Quiver.Path j r) := by
  let : Fintype (Quiver.Path j r) := pathFintype hAcyc j r
  let : DecidableEq (Quiver.Path j r) := Classical.decEq _
  let M := LeftIdem (PAlg k W) (pVert (k := k) j)
  let R := LinearMap.range (vertEndo (k := k) M r)
  let toFun : R → (Quiver.Path j r → k) := fun z p => z.1.1 ⟨j, r, p⟩
  let invFun : (Quiver.Path j r → k) → R := fun f =>
    let m : M := ⟨∑ p : Quiver.Path j r, pSingle ⟨j, r, p⟩ (f p), by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      change palgMul _ _ = _; simp [palgMul_pVert_right]⟩
    ⟨vertEndo M r m, ⟨m, rfl⟩⟩
  let e : R ≃ₗ[k] (Quiver.Path j r → k) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun a b => funext fun p => Finsupp.add_apply a.1.1 b.1.1 _
      map_smul' := fun c a => funext fun p => by dsimp only [toFun, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; rw [Submodule.coe_smul_of_tower, show (c • a.1).1 = c • a.1.1 from (Algebra.smul_def c a.1.1).symm]; exact palg_smul_apply c a.1.1 ⟨j, r, p⟩
      left_inv := fun ⟨_, m, hm⟩ => Subtype.ext (LeftIdem.ext (by
        subst hm; dsimp only [toFun, invFun]
        have hmr : pVert (k := k) r * m.1 = ∑ p : Quiver.Path j r,
            pSingle ⟨j, r, p⟩ ((pVert (k := k) r * m.1 : PAlg k W) ⟨j, r, p⟩) := by
          have h1 : pVert (k := k) r * m.1 = pVert r * (m.1 * pVert j) := by rw [m.2]
          rw [h1]
          have hgen : ∀ x : PAlg k W, pVert (k := k) r * (x * pVert j) =
              ∑ p : Quiver.Path j r,
                pSingle ⟨j, r, p⟩ ((pVert (k := k) r * (x * pVert j) : PAlg k W) ⟨j, r, p⟩) :=
            fun x => palg_ind (motive := fun x : PAlg k W =>
                pVert (k := k) r * (x * pVert j) = ∑ p : Quiver.Path j r,
                  pSingle ⟨j, r, p⟩ ((pVert (k := k) r * (x * pVert j) : PAlg k W) ⟨j, r, p⟩))
              (by simp only [zero_mul, mul_zero]; exact (Finset.sum_eq_zero fun _ _ => pSingle_zero _).symm)
              (fun a b h₁ h₂ => by
                simp only [add_mul, mul_add]
                conv_lhs => rw [h₁, h₂]
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun p _ => by rw [palg_add_apply, pSingle_add])
              (fun ⟨pu, pv, pp⟩ c => by
                have hval : pVert (k := k) r * (pSingle ⟨pu, pv, pp⟩ c * pVert j) =
                    if j = pu ∧ pv = r then pSingle ⟨pu, pv, pp⟩ c else 0 := by
                  change palgMul (pVert r) (palgMul (pSingle ⟨pu, pv, pp⟩ c) (pVert j)) = _
                  rw [palgMul_pVert_right]
                  by_cases h1 : j = pu
                  · rw [if_pos h1, palgMul_pVert_left]
                    by_cases h2 : pv = r <;> simp [h1, h2]
                  · rw [if_neg h1, palgMul_zero_right]; simp [h1]
                rw [hval]
                by_cases h : j = pu ∧ pv = r
                · rcases h with ⟨hju, hvr⟩; subst hju; subst hvr
                  rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single pp]
                  · have h11 : (pSingle (k := k) ⟨j, pv, pp⟩ c) ⟨j, pv, pp⟩ = c := Finsupp.single_eq_same
                    rw [h11]
                  · intro p _ hne
                    have h00 : (pSingle (k := k) ⟨j, pv, pp⟩ c) ⟨j, pv, p⟩ = 0 :=
                      Finsupp.single_eq_of_ne (fun heq => hne (by cases heq; rfl))
                    rw [h00, pSingle_zero]
                  · intro h; exact absurd (Finset.mem_univ pp) h
                · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun _ _ => pSingle_zero _) x
          exact hgen m.1
        have hmul : pVert (k := k) r * (pVert (k := k) r * m.1) = pVert (k := k) r * m.1 := by rw [← mul_assoc, pVert_idem]
        exact (congrArg (pVert (k := k) r * ·) hmr.symm).trans hmul))
      right_inv := fun f => funext fun p₀ => by
        have h1 : pVert (k := k) r * (∑ p : Quiver.Path j r, pSingle (k := k) ⟨j, r, p⟩ (f p)) =
            ∑ p : Quiver.Path j r, pSingle ⟨j, r, p⟩ (f p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          change palgMul _ _ = _; simp [palgMul_pVert_left]
        show ((pVert (k := k) r * ∑ p : Quiver.Path j r, pSingle ⟨j, r, p⟩ (f p) : PAlg k W))
          ⟨j, r, p₀⟩ = f p₀
        rw [h1]
        rw [palg_sum_apply, Finset.sum_eq_single p₀]
        · exact Finsupp.single_eq_same
        · intro p _ hne; exact Finsupp.single_eq_of_ne (fun heq => hne (by cases heq; rfl))
        · simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]

omit [DecidableEq W] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma leftIdem_finite_k (hAcyc : IsAcyclic W) (j : W) :
    Module.Finite k (LeftIdem (PAlg k W) (pVert j)) := by
  let : Fintype (QPath W) := qpathFintype W hAcyc
  have : Module.Finite k (PAlg k W) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis (QPath W) k (QPath W →₀ k))
  let sub : Submodule k (PAlg k W) :=
    { carrier := { x | x * pVert j = x }
      add_mem' := fun ha hb => by change _ = _; rw [add_mul, ha, hb]
      zero_mem' := zero_mul _
      smul_mem' := fun c x hx => by change _ = _; rw [smul_mul_assoc, hx] }
  let e : sub ≃ₗ[k] LeftIdem (PAlg k W) (pVert j) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => LeftIdem.ext (Algebra.smul_def c x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma topL_palg (hAcyc : IsAcyclic W) (i : W) :
    topL (k := k) (W := W) (PAlg k W) i = 1 := by
  let e : PAlg k W ≃ₗ[PAlg k W] (∀ j : W, LeftIdem (PAlg k W) (pVert j)) :=
    { toFun := fun x j => ⟨x * pVert j, by rw [mul_assoc, pVert_idem]⟩
      invFun := fun f => ∑ j : W, (f j).1
      map_add' := fun a b => funext fun j => LeftIdem.ext (add_mul a b _)
      map_smul' := fun r a => funext fun j => LeftIdem.ext (mul_assoc r a _)
      left_inv := fun x => by
        change ∑ j : W, x * pVert j = x
        rw [← Finset.mul_sum]; exact mul_one x
      right_inv := fun f => funext fun j => LeftIdem.ext (by
        change (∑ j' : W, (f j').1) * pVert j = (f j).1
        rw [Finset.sum_mul, Finset.sum_eq_single j]
        · exact (f j).2
        · intro j' _ hne; rw [← (f j').2, mul_assoc, pVert_orth hne, mul_zero]
        · simp) }
  have : ∀ j : W, Module.Finite k (LeftIdem (PAlg k W) (pVert j)) := leftIdem_finite_k hAcyc
  rw [topL_congr e, topL_pi]
  simp [topL_leftIdem]

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
/-- Structure theorem for finite-dimensional projective left `PAlg k W`-modules (`W` acyclic). -/
lemma proj_decomp_equiv (hAcyc : IsAcyclic W)
    (M : Type) [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] [Module.Finite k M] [Module.Projective (PAlg k W) M] :
    Nonempty ((∀ s : Σ i : W, Fin (topL (k := k) (W := W) M i),
      LeftIdem (PAlg k W) (pVert (k := k) s.1)) ≃ₗ[PAlg k W] M) := by
  have : ∀ j : W, Module.Finite k (LeftIdem (PAlg k W) (pVert j)) := leftIdem_finite_k hAcyc
  -- Choose basis lifts in each topVertexEndo range:
  let bTop : ∀ i : W, Module.Basis (Fin (topL (k := k) M i)) k
      (LinearMap.range (topVertexEndo (k := k) M i)) :=
    fun i => Module.finBasis k _
  let liftVec : ∀ (i : W), Fin (topL (k := k) M i) → M := fun i l =>
    pVert (k := k) i • Quotient.out (bTop i l).1
  have hlift_mk : ∀ (i : W) (l : Fin (topL (k := k) M i)),
      Submodule.Quotient.mk (p := radSub k W M) (liftVec i l) = (bTop i l).1 := fun i l => by
    obtain ⟨q, hq⟩ := (bTop i l).2
    induction q using Quotient.inductionOn' with | h m =>
    change topVertexEndo M i (Submodule.Quotient.mk (Quotient.out (bTop i l).1)) = (bTop i l).1
    have hout : Submodule.Quotient.mk (p := radSub k W M) (Quotient.out (bTop i l).1) = (bTop i l).1 :=
      Quotient.out_eq _
    rw [hout, ← hq]
    exact congrArg (Submodule.Quotient.mk (p := radSub k W M)) (show pVert (k := k) i • (pVert (k := k) i • m) = pVert (k := k) i • m by rw [← mul_smul, pVert_idem])
  let Idx := Σ i : W, Fin (topL (k := k) M i)
  let P := ∀ s : Idx, LeftIdem (PAlg k W) (pVert (k := k) s.1)
  let F : P →ₗ[PAlg k W] M :=
    { toFun := fun u => ∑ s : Idx, (u s).1 • liftVec s.1 s.2
      map_add' := fun u₁ u₂ => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => add_smul (u₁ s).1 (u₂ s).1 _
      map_smul' := fun a u => by
        simp only [Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun s _ => mul_smul a (u s).1 _ }
  have hF_surj : Function.Surjective F := by
    let Q := M ⧸ LinearMap.range F
    have hradQ : radSub k W Q = ⊤ := by
      rw [eq_top_iff]
      intro q _
      induction q using Quotient.inductionOn' with | h m =>
      have hm : m = ∑ i : W, pVert (k := k) i • m := by
        rw [← Finset.sum_smul]; exact (one_smul (PAlg k W) m).symm
      rw [hm]
      change Submodule.mkQ (LinearMap.range F) (∑ i : W, pVert (k := k) i • m) ∈ radSub k W Q
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      let zi : LinearMap.range (topVertexEndo (k := k) M i) :=
        ⟨topVertexEndo M i (Submodule.Quotient.mk m), ⟨_, rfl⟩⟩
      let u : P := fun s =>
        if h : s.1 = i then
          ⟨((bTop i).repr zi (h ▸ s.2)) • pVert s.1, by rw [smul_mul_assoc, pVert_idem]⟩
        else 0
      have hFu : Submodule.Quotient.mk (p := radSub k W M) (pVert (k := k) i • m - F u) = 0 := by
        rw [Submodule.Quotient.mk_sub]
        have h1 : Submodule.Quotient.mk (p := radSub k W M) (F u) = zi.1 := by
          change (Submodule.mkQ (radSub k W M)) (∑ s : Idx, (u s).1 • liftVec s.1 s.2) = zi.1
          rw [map_sum]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · conv_rhs => rw [← (bTop i).sum_repr zi]
            have hsub : (∑ l, (bTop i).repr zi l • bTop i l).1 =
                ∑ l, (bTop i).repr zi l • (bTop i l).1 := by
              induction (Finset.univ : Finset (Fin (topL (k := k) M i))) using Finset.induction_on with
              | empty => rfl
              | @insert l S hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih]; rfl
            rw [hsub]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [u, dite_true]
            change Submodule.Quotient.mk ((_ • pVert i) • liftVec i l) = _
            rw [smul_assoc, Submodule.Quotient.mk_smul]
            congr 1
            have : pVert (k := k) i • liftVec i l = liftVec i l := by
              simp only [liftVec, ← mul_smul, pVert_idem]
            rw [this, hlift_mk]
          · intro j _ hji
            refine Finset.sum_eq_zero fun l _ => ?_
            simp only [u, hji, dite_false, LeftIdem.zero_val, zero_smul, map_zero]
          · simp
        rw [h1]; exact sub_self zi.1
      have hmem : pVert (k := k) i • m - F u ∈ radSub k W M :=
        (Submodule.Quotient.mk_eq_zero _).mp hFu
      have hqeq : Submodule.Quotient.mk (p := LinearMap.range F) (pVert (k := k) i • m) =
          Submodule.Quotient.mk (pVert (k := k) i • m - F u) := by
        symm; rw [Submodule.Quotient.eq]; simp
      change Submodule.Quotient.mk (p := LinearMap.range F) (pVert (k := k) i • m) ∈ radSub k W Q
      rw [hqeq]
      refine Submodule.span_induction (fun z hz => ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [Submodule.Quotient.mk_add]; exact add_mem h₁ h₂)
        (fun c _ _ h => by rw [Submodule.Quotient.mk_smul]; exact Submodule.smul_mem _ c h) hmem
      rcases hz with ⟨a, m', rfl⟩
      exact Submodule.subset_span ⟨a, Submodule.Quotient.mk m', rfl⟩
    have : Subsingleton Q := radSub_eq_top_imp_subsingleton hAcyc hradQ
    intro m
    have : Submodule.Quotient.mk (p := LinearMap.range F) m = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  obtain ⟨S, hS⟩ := Module.projective_lifting_property F LinearMap.id hF_surj
  have hFS : ∀ m, F (S m) = m := fun m => congrArg (fun h : M →ₗ[PAlg k W] M => h m) hS
  let splitE : P ≃ₗ[PAlg k W] M × LinearMap.ker F :=
    { toFun := fun u => (F u, ⟨u - S (F u), by rw [LinearMap.mem_ker, map_sub, hFS, sub_self]⟩)
      invFun := fun x => S x.1 + x.2.1
      map_add' := fun u₁ u₂ => Prod.ext (map_add F u₁ u₂) (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun a u => Prod.ext (map_smul F a u) (Subtype.ext (by simp [map_smul, smul_sub]))
      left_inv := fun u => by simp
      right_inv := fun ⟨m, ⟨v, hv⟩⟩ => Prod.ext
        (by dsimp only; rw [map_add, hFS, LinearMap.mem_ker.mp hv, add_zero])
        (Subtype.ext (by simp [map_add, hFS, LinearMap.mem_ker.mp hv])) }
  have hfinP : Module.Finite k P := inferInstance
  have hfinK : Module.Finite k (LinearMap.ker F) := by
    let kSub : Submodule k P := (LinearMap.ker F).restrictScalars k
    exact Module.Finite.equiv (LinearEquiv.refl k kSub)
  have htopK : ∀ i : W, topL (k := k) (W := W) (LinearMap.ker F) i = 0 := fun i => by
    have h1 := topL_congr splitE i
    rw [topL_prod, topL_pi] at h1
    have hP : (∑ s : Idx, topL (k := k) (LeftIdem (PAlg k W) (pVert s.1)) i) = topL (k := k) M i := by
      simp_rw [topL_leftIdem]
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    rw [hP] at h1; omega
  have hker_sub : Subsingleton (LinearMap.ker F) := by
    refine radSub_eq_top_imp_subsingleton (k := k) hAcyc ?_
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ i : W, pVert (k := k) i • x := by
      rw [← Finset.sum_smul]; exact (one_smul (PAlg k W) x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h0 : Subsingleton (LinearMap.range (topVertexEndo (k := k) (LinearMap.ker F) i)) :=
      Module.finrank_zero_iff.mp (htopK i)
    have : (⟨topVertexEndo (LinearMap.ker F) i (Submodule.Quotient.mk x), ⟨_, rfl⟩⟩ :
        LinearMap.range (topVertexEndo (k := k) (LinearMap.ker F) i)) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val this)
  have hF_inj : Function.Injective F := fun u₁ u₂ hu => by
    have : (⟨u₁ - u₂, by rw [LinearMap.mem_ker, map_sub, hu, sub_self]⟩ : LinearMap.ker F) = 0 :=
      Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg Subtype.val this)
  exact ⟨LinearEquiv.ofBijective F ⟨hF_inj, hF_surj⟩⟩

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma proj_decomp_finrank (hAcyc : IsAcyclic W)
    (M : Type) [AddCommGroup M] [Module k M] [Module (PAlg k W) M]
    [IsScalarTower k (PAlg k W) M] [Module.Finite k M] [Module.Projective (PAlg k W) M] (r : W) :
    let : ∀ i : W, Fintype (Quiver.Path i r) := fun i => pathFintype hAcyc i r
    Module.finrank k (LinearMap.range (vertEndo (k := k) M r)) =
      ∑ i : W, Fintype.card (Quiver.Path i r) * topL (k := k) (W := W) M i := by
  let : ∀ i : W, Fintype (Quiver.Path i r) := fun i => pathFintype hAcyc i r
  have : ∀ j : W, Module.Finite k (LeftIdem (PAlg k W) (pVert j)) := leftIdem_finite_k hAcyc
  let Idx := Σ i : W, Fin (topL (k := k) (W := W) M i)
  obtain ⟨ePM⟩ := proj_decomp_equiv (k := k) hAcyc M
  -- Compare finrank of vertEndo r:
  let eVert : (∀ s : Idx, LinearMap.range (vertEndo (k := k)
        (LeftIdem (PAlg k W) (pVert s.1)) r)) ≃ₗ[k]
      LinearMap.range (vertEndo (k := k) M r) :=
    { toFun := fun g => ⟨ePM (fun s => (g s).1), by
        refine ⟨ePM (fun s => (g s).1), ?_⟩
        show pVert (k := k) r • ePM (fun s => (g s).1) = ePM (fun s => (g s).1)
        rw [← ePM.map_smul]; congr 1; ext s
        obtain ⟨u, hu⟩ := (g s).2
        have hg : pVert (k := k) r • (g s).1 = (g s).1 := by
          have hu' : pVert (k := k) r • u = (g s).1 := hu
          rw [← hu', ← mul_smul, pVert_idem]
        exact hg⟩
      invFun := fun z s => ⟨pVert r • (ePM.symm z.1 s), ⟨ePM.symm z.1 s, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (by
        change ePM ((fun s => (a s).1) + (fun s => (b s).1)) = _
        rw [map_add]; rfl)
      map_smul' := fun c a => Subtype.ext (by
        have : (fun s => (c • a s).1) = algebraMap k (PAlg k W) c • (fun s => (a s).1) := by
          ext s; exact (algebraMap_smul (PAlg k W) c (a s).1).symm
        show ePM (fun s => (c • a s).1) = c • ePM (fun s => (a s).1)
        rw [this, ePM.map_smul, algebraMap_smul])
      left_inv := fun g => funext fun s => Subtype.ext (by
        dsimp only; rw [ePM.symm_apply_apply]
        obtain ⟨u, hu⟩ := (g s).2; change pVert (k := k) r • (g s).1 = (g s).1; have hu' : pVert (k := k) r • u = (g s).1 := hu; rw [← hu', ← mul_smul, pVert_idem])
      right_inv := fun z => Subtype.ext (by
        obtain ⟨m, hm⟩ := z.2; dsimp only; rw [← hm]
        change ePM (pVert (k := k) r • ePM.symm (pVert (k := k) r • m)) = pVert (k := k) r • m
        rw [ePM.map_smul, ePM.apply_symm_apply, ← mul_smul, pVert_idem]) }
  rw [← LinearEquiv.finrank_eq eVert, Module.finrank_pi_fintype]
  simp_rw [leftIdem_finrank_vert hAcyc]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (@Finset.sum_const (Fin (topL M i)) ℕ Finset.univ _ (Fintype.card (Quiver.Path i r))).trans
    (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])

/-! ### Hereditary property of `PAlg k W` and injectivity of `dSlice` -/

/-- Canonical projective resolution of a finite-dimensional left `PAlg k W`-module `M`, proving
that every submodule of a projective finite-dimensional left `PAlg k W`-module is projective! -/
lemma palg_submodule_projective (hAcyc : IsAcyclic W)
    {P : Type} [AddCommGroup P] [Module k P] [Module (PAlg k W) P]
    [IsScalarTower k (PAlg k W) P] [Module.Finite k P] [Module.Projective (PAlg k W) P]
    (N : Submodule (PAlg k W) P) : Module.Projective (PAlg k W) N := by
  let : Fintype (QPath W) := qpathFintype W hAcyc
  let X := P ⧸ N
  let : Module k X :=
    { (Submodule.Quotient.module' N : Module k X) with }
  have : Module.Finite k X := Module.Finite.of_surjective
    ({ toFun := Submodule.Quotient.mk, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : P →ₗ[k] X)
    (Submodule.Quotient.mk_surjective N)
  -- Build standard resolution 0 → Q1 →[∂] Q0 →[ε] X → 0:
  let Xi : W → Submodule k X := fun i => LinearMap.range (vertEndo (k := k) X i)
  let bX : ∀ i : W, Module.Basis (Fin (Module.finrank k (Xi i))) k (Xi i) :=
    fun i => Module.finBasis k (Xi i)
  have hbX_vert : ∀ i l, pVert (k := k) i • (bX i l).1 = (bX i l).1 := fun i l => by
    obtain ⟨x, hx⟩ := (bX i l).2; rw [← hx]
    show pVert (k := k) i • (pVert (k := k) i • x) = pVert (k := k) i • x; rw [← mul_smul, pVert_idem]
  let S0 := Σ i : W, Fin (Module.finrank k (Xi i))
  let S1 := Σ a : QArrow W, Fin (Module.finrank k (Xi a.src))
  let Q0 := ∀ s : S0, LeftIdem (PAlg k W) (pVert (k := k) s.1)
  let Q1 := ∀ t : S1, LeftIdem (PAlg k W) (pVert (k := k) t.1.tgt)
  have : ∀ s : S0, Module.Projective (PAlg k W) (LeftIdem (PAlg k W) (pVert s.1)) :=
    fun s => leftIdem_projective (pVert_idem s.1)
  have : ∀ t : S1, Module.Projective (PAlg k W) (LeftIdem (PAlg k W) (pVert t.1.tgt)) :=
    fun t => leftIdem_projective (pVert_idem t.1.tgt)
  have : Module.Projective (PAlg k W) Q0 := pi_projective _ fun s => leftIdem_projective (pVert_idem s.1)
  have : Module.Projective (PAlg k W) Q1 := pi_projective _ fun t => leftIdem_projective (pVert_idem t.1.tgt)
  let epsX : Q0 →ₗ[PAlg k W] X :=
    { toFun := fun u => ∑ s : S0, (u s).1 • (bX s.1 s.2).1
      map_add' := fun u₁ u₂ => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => add_smul (u₁ s).1 (u₂ s).1 _
      map_smul' := fun r u => by
        simp only [Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun s _ => mul_smul r (u s).1 _ }
  let arrAct : ∀ (a : QArrow W), Fin (Module.finrank k (Xi a.src)) → Xi a.tgt := fun a l =>
    ⟨pArr (k := k) a.arr • (bX a.src l).1,
     ⟨pArr a.arr • (bX a.src l).1, by
       show pVert (k := k) a.tgt • (pArr (k := k) a.arr • (bX a.src l).1) = pArr (k := k) a.arr • (bX a.src l).1
       rw [← mul_smul, pVert_mul_pArr]⟩⟩
  let delGen : S1 → Q0 := fun ⟨a, l⟩ =>
    (∑ l' : Fin (Module.finrank k (Xi a.tgt)),
      piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨a.tgt, l'⟩
        ⟨((bX a.tgt).repr (arrAct a l) l') • pVert a.tgt, by rw [smul_mul_assoc, pVert_idem]⟩) -
    piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨a.src, l⟩
      ⟨pArr a.arr, pArr_mul_pVert a.arr⟩
  let delX : Q1 →ₗ[PAlg k W] Q0 :=
    { toFun := fun y => ∑ t : S1, (y t).1 • delGen t
      map_add' := fun y₁ y₂ => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => add_smul (y₁ t).1 (y₂ t).1 _
      map_smul' := fun r y => by
        simp only [Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun t _ => mul_smul r (y t).1 (delGen t) }
  have heps_surj : Function.Surjective epsX := fun x => by
    let u : Q0 := fun ⟨i, l⟩ =>
      ⟨((bX i).repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ l) • pVert i, by rw [smul_mul_assoc, pVert_idem]⟩
    refine ⟨u, ?_⟩
    simp only [epsX, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (∑ s : S0, (u s).1 • (bX s.1 s.2).1) = ∑ i : W, ∑ l : Fin (Module.finrank k (Xi i)), (u ⟨i, l⟩).1 • (bX i l).1 from Fintype.sum_sigma _]
    have hx : x = ∑ i : W, pVert (k := k) i • x := by
      rw [← Finset.sum_smul]; exact (one_smul (PAlg k W) x).symm
    conv_rhs => rw [hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrep := congrArg Subtype.val ((bX i).sum_repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩)
    have hsub : ∀ (S : Finset (Fin (Module.finrank k (Xi i)))) (F : _ → Xi i),
        (∑ l ∈ S, F l).1 = ∑ l ∈ S, (F l).1 := fun S F => by
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert l S hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih]; rfl
    have hrep' : ∑ l : Fin (Module.finrank k (Xi i)), ((bX i).repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ l) • (bX i l).1 = pVert (k := k) i • x := (hsub _ _).symm.trans hrep
    conv_rhs => rw [← hrep']
    refine Finset.sum_congr rfl fun l _ => ?_
    change (((bX i).repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ l) • pVert (k := k) i) • (bX i l).1 = _
    rw [smul_assoc, hbX_vert]
  have hcomp0 : epsX.comp delX = 0 := LinearMap.ext fun y => by
    have hdy : delX y = ∑ t : S1, (y t).1 • delGen t := rfl
    rw [LinearMap.comp_apply, hdy, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun (t : S1) _ => ?_
    rcases t with ⟨a, l⟩
    rw [map_smul]
    have hdg : epsX (delGen ⟨a, l⟩) = 0 := by
      simp only [delGen, map_sub, map_sum]
      have hsingle : ∀ (s : S0) (z : LeftIdem (PAlg k W) (pVert s.1)),
          epsX (piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) s z) =
            z.1 • (bX s.1 s.2).1 := fun s z => by
        simp only [epsX, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single s]
        · rw [piSingleLeftIdem_same]
        · intro s' _ hne
          rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, zero_smul]
        · simp
      simp_rw [hsingle]
      have hsum1 : (∑ l' : Fin (Module.finrank k (Xi a.tgt)), (((bX a.tgt).repr (arrAct a l) l') • pVert (k := k) a.tgt) •
          (bX a.tgt l').1) = (arrAct a l).1 := by
        have hrep := congrArg Subtype.val ((bX a.tgt).sum_repr (arrAct a l))
        have hsub : ∀ (S : Finset (Fin (Module.finrank k (Xi a.tgt)))) (F : _ → Xi a.tgt),
            (∑ l' ∈ S, F l').1 = ∑ l' ∈ S, (F l').1 := fun S F => by
          induction S using Finset.induction_on with
          | empty => rfl
          | @insert l' S hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih]; rfl
        rw [hsub] at hrep
        simp_rw [smul_assoc, hbX_vert]; exact hrep
      rw [hsum1]; exact sub_self _
    rw [hdg, smul_zero]
  have hrange_eq : LinearMap.range delX = LinearMap.ker epsX := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hcomp0, LinearMap.zero_apply]
    · intro u hu
      let red : X → Q0 := fun x ⟨i, l⟩ =>
        ⟨((bX i).repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ l) • pVert i, by rw [smul_mul_assoc, pVert_idem]⟩
      have hred_add : ∀ x₁ x₂, red (x₁ + x₂) = red x₁ + red x₂ := fun x₁ x₂ => by
        ext ⟨i, l⟩; apply LeftIdem.ext
        have : (⟨pVert (k := k) i • (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ : Xi i) =
            ⟨pVert i • x₁, ⟨x₁, rfl⟩⟩ + ⟨pVert i • x₂, ⟨x₂, rfl⟩⟩ :=
          Subtype.ext (smul_add _ x₁ x₂)
        change ((bX i).repr _ l) • pVert i = _ + _
        rw [this, map_add, Finsupp.add_apply, add_smul]
      have hred_smul : ∀ (c : k) x, red (c • x) = algebraMap k (PAlg k W) c • red x :=
        fun c x => by
          ext ⟨i, l⟩; apply LeftIdem.ext
          have : (⟨pVert (k := k) i • (c • x), ⟨c • x, rfl⟩⟩ : Xi i) =
              c • ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ := Subtype.ext (smul_comm _ c x)
          change ((bX i).repr _ l) • pVert (k := k) i = algebraMap k (PAlg k W) c * (((bX i).repr ⟨pVert (k := k) i • x, ⟨x, rfl⟩⟩ l) • pVert (k := k) i)
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def, smul_smul]
      have hstep : ∀ (n : ℕ) (i w : W) (p : Quiver.Path i w) (l : Fin (Module.finrank k (Xi i))),
          p.length = n →
          piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨i, l⟩
            ⟨pSingle ⟨i, w, p⟩ 1, by change palgMul _ _ = _; simp [palgMul_pVert_right]⟩ -
          red ((pSingle ⟨i, w, p⟩ 1 : PAlg k W) • (bX i l).1) ∈ LinearMap.range delX := by
        intro n
        induction n with
        | zero =>
          intro i w p l hlen
          cases p with
          | nil =>
            suffices piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨i, l⟩
                ⟨pVert i, pVert_idem i⟩ = red (pVert i • (bX i l).1) by
              change piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨i, l⟩ ⟨pVert (k := k) i, pVert_idem i⟩ - red (pVert (k := k) i • (bX i l).1) ∈ _
              rw [this, sub_self]
              exact zero_mem _
            rw [hbX_vert]
            ext ⟨j, l'⟩; apply LeftIdem.ext
            dsimp only [red]
            by_cases hij : j = i
            · subst hij
              have : (⟨pVert (k := k) j • (bX j l).1, ⟨(bX j l).1, rfl⟩⟩ : Xi j) = bX j l :=
                Subtype.ext (hbX_vert j l)
              rw [this, Module.Basis.repr_self]
              by_cases hll : l' = l
              · subst hll; rw [piSingleLeftIdem_same]; simp
              · have hne : (⟨j, l'⟩ : S0) ≠ ⟨j, l⟩ := fun h => hll (by cases h; rfl)
                rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, Finsupp.single_eq_of_ne hll, zero_smul]
            · have hne : (⟨j, l'⟩ : S0) ≠ ⟨i, l⟩ := fun h => hij (by cases h; rfl)
              have h0 : (⟨pVert (k := k) j • (bX i l).1, ⟨(bX i l).1, rfl⟩⟩ : Xi j) = 0 :=
                Subtype.ext (show pVert (k := k) j • (bX i l).1 = 0 by rw [← hbX_vert i l, ← mul_smul, pVert_orth hij, zero_smul])
              rw [piSingleLeftIdem_of_ne _ _ hne, h0, map_zero, Finsupp.zero_apply, zero_smul]; rfl
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro i w p l hlen
          have hsp := pathUncons_spec p
          cases hu' : pathUncons p with
          | inl heq => rcases heq with ⟨rfl⟩; rw [hu'] at hsp; dsimp at hsp; subst hsp; simp at hlen
          | inr tr =>
            rcases tr with ⟨j, a, p'⟩
            rw [hu'] at hsp; dsimp at hsp; subst hsp
            simp only [Quiver.Path.length_comp, Quiver.Path.length_cons,
              Quiver.Path.length_nil] at hlen
            let ar : QArrow W := ⟨i, j, a⟩
            let y : Q1 := piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt) ⟨ar, l⟩
              ⟨pSingle ⟨j, w, p'⟩ 1, by dsimp only [ar]; change palgMul _ _ = _; simp [palgMul_pVert_right]⟩
            have hdy : delX y =
                (∑ l' : Fin (Module.finrank k (Xi j)),
                  algebraMap k (PAlg k W) ((bX j).repr (arrAct ar l) l') •
                    piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨j, l'⟩
                      ⟨pSingle ⟨j, w, p'⟩ 1, by change palgMul _ _ = _; simp [palgMul_pVert_right]⟩) -
                piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨i, l⟩
                  ⟨pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1, by
                    change palgMul _ _ = _; simp [palgMul_pVert_right]⟩ := by
              have hdy0 : delX y = (pSingle (k := k) ⟨j, w, p'⟩ 1) • delGen ⟨ar, l⟩ := by
                simp only [delX, LinearMap.coe_mk, AddHom.coe_mk, y]
                rw [Finset.sum_eq_single ⟨ar, l⟩]
                · rw [piSingleLeftIdem_same]
                · intro t _ ht; rw [piSingleLeftIdem_of_ne _ _ ht, LeftIdem.zero_val, zero_smul]
                · simp
              rw [hdy0]; dsimp only [delGen, ar]; rw [smul_sub, Finset.smul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun l' _ => ?_
                rw [← (piSingleLeftIdem _ _).map_smul, ← (piSingleLeftIdem _ _).map_smul]
                congr 1; apply LeftIdem.ext
                change pSingle ⟨j, w, p'⟩ 1 * (((bX j).repr (arrAct ar l) l') • pVert j) =
                  algebraMap k (PAlg k W) ((bX j).repr (arrAct ar l) l') * pSingle ⟨j, w, p'⟩ 1
                rw [mul_smul_comm, ← Algebra.smul_def]
                congr 1; change palgMul _ _ = _; simp [palgMul_pVert_right]
              · rw [← (piSingleLeftIdem _ _).map_smul]; congr 1; apply LeftIdem.ext
                exact pSingle_comp (Quiver.Path.nil.cons a) p'
            have hsum_mem : (∑ l' : Fin (Module.finrank k (Xi j)),
                algebraMap k (PAlg k W) ((bX j).repr (arrAct ar l) l') •
                  (piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨j, l'⟩
                    ⟨pSingle ⟨j, w, p'⟩ 1, by
                      change palgMul _ _ = _; simp [palgMul_pVert_right]⟩ -
                   red ((pSingle ⟨j, w, p'⟩ 1 : PAlg k W) • (bX j l').1))) - delX y ∈
                LinearMap.range delX :=
              sub_mem (Submodule.sum_mem _ fun l' _ =>
                Submodule.smul_mem _ _ (ih j w p' l' (by omega))) ⟨y, rfl⟩
            have hred_eq : (∑ l' : Fin (Module.finrank k (Xi j)),
                algebraMap k (PAlg k W) ((bX j).repr (arrAct ar l) l') •
                  red ((pSingle ⟨j, w, p'⟩ 1 : PAlg k W) • (bX j l').1)) =
                red ((pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1 : PAlg k W) •
                  (bX i l).1) := by
              have hred_sum : ∀ {α : Type} (S : Finset α) (F : α → X),
                  red (∑ x ∈ S, F x) = ∑ x ∈ S, red (F x) := fun S F => by
                classical
                induction S using Finset.induction_on with
                | empty =>
                  ext ⟨i', l'⟩; apply LeftIdem.ext
                  change ((bX i').repr ⟨pVert (k := k) i' • (0 : X), ⟨0, rfl⟩⟩ l') • pVert (k := k) i' = 0
                  have h0x : (⟨pVert (k := k) i' • (0 : X), ⟨0, rfl⟩⟩ : Xi i') = 0 := Subtype.ext (smul_zero _)
                  rw [h0x, map_zero, Finsupp.zero_apply, zero_smul]
                | @insert x S hx ih' =>
                  rw [Finset.sum_insert hx, Finset.sum_insert hx, hred_add, ih']
              simp_rw [← hred_smul, ← smul_comm (pSingle ⟨j, w, p'⟩ 1 : PAlg k W)]
              rw [← hred_sum, ← Finset.smul_sum]
              have hrep := congrArg Subtype.val ((bX j).sum_repr (arrAct ar l))
              have hsub : ∀ (S : Finset (Fin (Module.finrank k (Xi j)))) (F : _ → Xi j),
                  (∑ l' ∈ S, F l').1 = ∑ l' ∈ S, (F l').1 := fun S F => by
                induction S using Finset.induction_on with
                | empty => rfl
                | @insert l' S hl ih' =>
                  rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih']; rfl
              have hrep' : ∑ l' : Fin (Module.finrank k (Xi j)), ((bX j).repr (arrAct ar l) l') • (bX j l').1 = pArr a • (bX i l).1 := (hsub _ _).symm.trans hrep
              rw [hrep']
              have hpa : pSingle (k := k) ⟨j, w, p'⟩ 1 * pArr a = pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1 := pSingle_comp (Quiver.Path.nil.cons a) p'
              change red (pSingle (k := k) ⟨j, w, p'⟩ 1 • (pArr (k := k) a • (bX i l).1)) = _
              rw [← mul_smul, hpa]
            simp only [smul_sub, Finset.sum_sub_distrib, hred_eq, hdy] at hsum_mem
            convert hsum_mem using 1; abel
      have hmod_s : ∀ (s : S0) (z : LeftIdem (PAlg k W) (pVert s.1)),
          piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) s z -
            red (z.1 • (bX s.1 s.2).1) ∈ LinearMap.range delX := by
        rintro ⟨i, l⟩ z
        suffices ∀ x : PAlg k W,
            piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨i, l⟩
              ⟨x * pVert i, by rw [mul_assoc, pVert_idem]⟩ -
            red ((x * pVert i) • (bX i l).1) ∈ LinearMap.range delX by
          have hz := this z.1
          simp only [z.2] at hz; exact hz
        refine palg_ind (by
          simp only [zero_mul, zero_smul]
          have h0 : red 0 = 0 := by
            ext ⟨j, l'⟩; apply LeftIdem.ext; exact (show ((bX j).repr ⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ l') • pVert (k := k) j = 0 by rw [show (⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ : Xi j) = 0 from Subtype.ext (smul_zero _), map_zero, Finsupp.zero_apply, zero_smul])
          have h1 : (⟨0, zero_mul _⟩ : LeftIdem (PAlg k W) (pVert i)) = 0 := rfl
          rw [h0, h1, map_zero, sub_self]; exact zero_mem _)
          (fun a b h₁ h₂ => by
            have hadd : (⟨(a + b) * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
                LeftIdem (PAlg k W) (pVert i)) =
                ⟨a * pVert i, by rw [mul_assoc, pVert_idem]⟩ +
                ⟨b * pVert i, by rw [mul_assoc, pVert_idem]⟩ := LeftIdem.ext (add_mul a b _)
            rw [hadd, map_add, add_mul, add_smul, hred_add]
            have : ∀ p₁ p₂ q₁ q₂ : Q0, (p₁ + p₂) - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) :=
              fun _ _ _ _ => by abel
            rw [this]; exact add_mem h₁ h₂)
          fun ⟨pu, w, pp⟩ c => by
            by_cases hpu : i = pu
            · subst hpu
              have hm : pSingle (k := k) ⟨i, w, pp⟩ c * pVert i =
                  algebraMap k (PAlg k W) c * pSingle ⟨i, w, pp⟩ 1 := by
                rw [← Algebra.smul_def, smul_pSingle, mul_one]
                change palgMul _ _ = _; simp [palgMul_pVert_right]
              have hle : (⟨pSingle ⟨i, w, pp⟩ c * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
                  LeftIdem (PAlg k W) (pVert i)) =
                  algebraMap k (PAlg k W) c •
                    ⟨pSingle ⟨i, w, pp⟩ 1, by
                      change palgMul _ _ = _; simp [palgMul_pVert_right]⟩ := LeftIdem.ext hm
              rw [hle, (piSingleLeftIdem _ _).map_smul, hm, mul_smul]
              have halg : algebraMap k (PAlg k W) c • (pSingle (k := k) ⟨i, w, pp⟩ 1 • (bX i l).1) = c • (pSingle (k := k) ⟨i, w, pp⟩ 1 • (bX i l).1) := algebraMap_smul (PAlg k W) c _
              rw [halg, hred_smul, ← smul_sub]
              exact Submodule.smul_mem _ _ (hstep pp.length i w pp l rfl)
            · have hm : pSingle (k := k) ⟨pu, w, pp⟩ c * pVert i = 0 := by
                change palgMul _ _ = _; simp [palgMul_pVert_right, hpu]
              have hle : (⟨pSingle ⟨pu, w, pp⟩ c * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
                  LeftIdem (PAlg k W) (pVert i)) = 0 := LeftIdem.ext hm
              have h0 : red 0 = 0 := by
                ext ⟨j, l'⟩; apply LeftIdem.ext; exact (show ((bX j).repr ⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ l') • pVert (k := k) j = 0 by rw [show (⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ : Xi j) = 0 from Subtype.ext (smul_zero _), map_zero, Finsupp.zero_apply, zero_smul])
              rw [hle, hm, map_zero, zero_smul, h0, sub_self]; exact zero_mem _
      have hu_sum : u = ∑ s : S0,
          piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) s (u s) := by
        ext s₀; rw [Finset.sum_apply, Finset.sum_eq_single s₀]; · simp
        · intro s _ h; exact piSingleLeftIdem_of_ne _ _ h.symm
        · simp
      have hred_sum : ∀ (S : Finset S0) (F : S0 → X),
          red (∑ s ∈ S, F s) = ∑ s ∈ S, red (F s) := fun S F => by
        induction S using Finset.induction_on with
        | empty =>
          ext ⟨j, l'⟩; apply LeftIdem.ext; exact (show ((bX j).repr ⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ l') • pVert (k := k) j = 0 by rw [show (⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ : Xi j) = 0 from Subtype.ext (smul_zero _), map_zero, Finsupp.zero_apply, zero_smul])
        | @insert s S hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, hred_add, ih]
      have hmem : u - red (epsX u) ∈ LinearMap.range delX := by
        change u - red (∑ s : S0, (u s).1 • (bX s.1 s.2).1) ∈ _
        have hsplit : u - red (∑ s : S0, (u s).1 • (bX s.1 s.2).1) = ∑ s : S0, (piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) s (u s) - red ((u s).1 • (bX s.1 s.2).1)) := by rw [Finset.sum_sub_distrib, ← hu_sum, ← hred_sum]
        rw [hsplit]
        exact Submodule.sum_mem _ fun s _ => hmod_s s (u s)
      rw [LinearMap.mem_ker.mp hu] at hmem
      have h0 : red 0 = 0 := by
        ext ⟨j, l'⟩; apply LeftIdem.ext; exact (show ((bX j).repr ⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ l') • pVert (k := k) j = 0 by rw [show (⟨pVert (k := k) j • (0 : X), ⟨0, rfl⟩⟩ : Xi j) = 0 from Subtype.ext (smul_zero _), map_zero, Finsupp.zero_apply, zero_smul])
      rwa [h0, sub_zero] at hmem
  have hdel_inj : Function.Injective delX := by
    intro y₁ y₂ hy
    suffices ∀ y : Q1, delX y = 0 → y = 0 by
      exact sub_eq_zero.mp (this (y₁ - y₂) (by rw [map_sub, hy, sub_self]))
    intro y hy0
    by_contra hne
    -- Pick a nonzero path coefficient of maximum path length in y!
    have hex : ∃ (n : ℕ) (t : S1) (p : QPath W),
        p.path.length = n ∧ ((y t).1 : QPath W →₀ k) p ≠ 0 := by
      have ⟨t, ht⟩ : ∃ t, y t ≠ 0 := Function.ne_iff.mp hne
      have ⟨p, hp⟩ : ∃ p, ((y t).1 : QPath W →₀ k) p ≠ 0 := by
        by_contra hall; push Not at hall
        exact ht (LeftIdem.ext (palg_ext hall))
      exact ⟨p.path.length, t, p, rfl, hp⟩
    -- Bounded by Fintype.card W: take max!
    let hasLen : ℕ → Prop := fun n =>
      ∃ (t : S1) (p : QPath W), p.path.length = n ∧ ((y t).1 : QPath W →₀ k) p ≠ 0
    have hbdd : ∀ n, hasLen n → n < Fintype.card W := by
      rintro n ⟨_, p, rfl, _⟩; exact path_length_lt_card hAcyc p.path
    classical
    obtain ⟨n₀, hn₀, hmax⟩ : ∃ n₀, hasLen n₀ ∧ ∀ m, hasLen m → m ≤ n₀ := by
      let S := (Finset.range (Fintype.card W)).filter hasLen
      obtain ⟨n, hn⟩ := hex
      have hS : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd n hn), hn⟩⟩
      refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun m hm =>
        Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd m hm), hm⟩)⟩
    obtain ⟨⟨⟨u₀, v₀, a₀⟩, l₀⟩, ⟨pu, w, pp⟩, rfl, hcoeff⟩ := hn₀
    have hpu : pu = v₀ := by
      by_contra hne'
      apply hcoeff
      rw [← (y ⟨⟨u₀, v₀, a₀⟩, l₀⟩).2]
      have : ∀ x : PAlg k W, ((x * pVert v₀ : PAlg k W) : QPath W →₀ k) ⟨pu, w, pp⟩ = 0 :=
        palg_ind (by rw [zero_mul]; rfl)
          (fun a b h₁ h₂ => by rw [add_mul, palg_add_apply, h₁, h₂, add_zero])
          (fun q c => by
            change (palgMul (pSingle q c) (pVert v₀) : QPath W →₀ k) ⟨pu, w, pp⟩ = 0
            rw [palgMul_pVert_right]
            by_cases hq : v₀ = q.src
            · rw [if_pos hq]
              change Finsupp.single q c _ = 0
              rw [Finsupp.single_eq_of_ne (fun heq => hne' (by subst heq; exact hq.symm))]
            · rw [if_neg hq]; rfl)
      exact this _
    subst hpu
    -- Evaluate ((delX y ⟨u₀, l₀⟩).1) at path q₀ = ⟨u₀, w, (nil.cons a₀).comp pp⟩ (length pp.length + 1)!
    let q₀ : QPath W := ⟨u₀, w, (Quiver.Path.nil.cons a₀).comp pp⟩
    have hq0_len : q₀.path.length = pp.length + 1 := by
      simp only [q₀, Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]; omega
    have heval0 : ((delX y ⟨u₀, l₀⟩).1 : QPath W →₀ k) q₀ = 0 := by rw [hy0]; rfl
    have hsum_v : ∀ (S : Finset S1) (F : S1 → LeftIdem (PAlg k W) (pVert u₀)),
        (∑ t ∈ S, F t).1 = ∑ t ∈ S, (F t).1 := fun S F => by
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert t S ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, ← ih]; rfl
    have hdelv : (delX y ⟨u₀, l₀⟩).1 = ∑ t : S1, ((y t).1 • delGen t ⟨u₀, l₀⟩).1 := by
      dsimp only [delX, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_apply, hsum_v]; rfl
    rw [hdelv] at heval0
    change (∑ t : S1, (((y t).1 • delGen t ⟨u₀, l₀⟩).1 : QPath W →₀ k)) q₀ = 0 at heval0
    rw [palg_sum_apply] at heval0
    -- Compute each term t = ⟨a, l⟩: the positive sum contributes 0 (length > pp.length), and
    -- the negative term contributes -((y t).1 ⟨v₀, w, pp⟩) iff t = ⟨⟨u₀, v₀, a₀⟩, l₀⟩!
    have hmul_pVert_coeff : ∀ (t : S1) (c : k),
        (((y t).1 * (c • pVert t.1.tgt) : PAlg k W) : QPath W →₀ k) q₀ = 0 := fun t c => by
      rw [mul_smul_comm, (y t).2, palg_smul_apply]
      have : ((y t).1 : QPath W →₀ k) q₀ = 0 := by
        by_contra hnz
        have := hmax q₀.path.length ⟨t, q₀, rfl, hnz⟩
        dsimp only at *; omega
      rw [this, mul_zero]
    have hmul_pArr_coeff : ∀ (v : W) (a : u₀ ⟶ v) (x : PAlg k W),
        ((x * pArr a : PAlg k W)) q₀ =
          if hv : v = pu ∧ HEq a a₀ then
            (x) ⟨v, w, hv.1.symm ▸ pp⟩
          else 0 := fun v a =>
      palg_ind (motive := fun x : PAlg k W => ((x * pArr (k := k) a : PAlg k W)) q₀ = if hv : v = pu ∧ HEq a a₀ then x ⟨v, w, hv.1.symm ▸ pp⟩ else 0) (by rw [zero_mul]; split_ifs <;> rfl)
        (fun x₁ x₂ h₁ h₂ => by
          rw [add_mul, palg_add_apply, h₁, h₂]
          split_ifs <;> simp [palg_add_apply])
        (fun ⟨ru, rw', rp⟩ c => by
          change (palgMul (pSingle ⟨ru, rw', rp⟩ c) (pArr a)) q₀ = _
          rw [pArr, palgMul_single_single, mul_one]
          by_cases hvr : v = ru
          · subst hvr
            simp only [qpathMul, dite_true, smul_pSingle, mul_one]
            change Finsupp.single (⟨u₀, rw', (Quiver.Path.nil.cons a).comp rp⟩ : QPath W) c q₀ = _
            by_cases heq : (⟨u₀, rw', (Quiver.Path.nil.cons a).comp rp⟩ : QPath W) = q₀
            · rw [← heq, Finsupp.single_eq_same]
              have hw' : rw' = w := congrArg QPath.tgt heq
              subst hw'
              have hp_eq : (Quiver.Path.nil.cons a).comp rp =
                  (Quiver.Path.nil.cons a₀).comp pp := by injection heq with _ _ hh
              have hun := congrArg pathUncons hp_eq
              rw [pathUncons_cons_comp, pathUncons_cons_comp] at hun
              have hvv : v = pu := by injection hun with h1; injection h1 with h2
              subst hvv
              have haa : a = a₀ := by injection hun with h1; injection h1 with _ h3; injection h3 with h4
              have hpp : rp = pp := by injection hun with h1; injection h1 with _ h3; injection h3 with _ h5
              subst haa; subst hpp
              rw [dif_pos ⟨rfl, HEq.rfl⟩]; exact Finsupp.single_eq_same.symm
            · rw [Finsupp.single_eq_of_ne (Ne.symm heq)]
              by_cases hv : v = pu ∧ HEq a a₀
              · rcases hv with ⟨rfl, haa⟩
                cases eq_of_heq haa
                simp only [and_self, heq_eq_eq, dite_true]
                exact (Finsupp.single_eq_of_ne (a := (⟨v, rw', rp⟩ : QPath W)) (a' := (⟨v, w, pp⟩ : QPath W)) fun h2 => heq (by cases h2; rfl)).symm
              · simp [hv]
          · simp only [qpathMul, hvr, dite_false, smul_zero]
            change (0 : k) = _
            by_cases hv : v = pu ∧ HEq a a₀
            · rcases hv with ⟨rfl, haa⟩
              cases eq_of_heq haa; simp only [and_self, heq_eq_eq, dite_true]
              change (0 : k) = Finsupp.single (⟨ru, rw', rp⟩ : QPath W) c ⟨v, w, pp⟩
              rw [Finsupp.single_eq_of_ne (fun h2 => hvr (by cases h2; rfl))]
            · simp [hv])
    rw [Finset.sum_eq_single ⟨⟨u₀, pu, a₀⟩, l₀⟩] at heval0
    · simp only [delGen, Pi.sub_apply, Finset.sum_apply, smul_sub] at heval0
      rw [LeftIdem.sub_val, palg_sub_apply] at heval0
      have hfirst : (((y ⟨⟨u₀, pu, a₀⟩, l₀⟩).1 *
          (∑ l', piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨pu, l'⟩
            (⟨((bX pu).repr (arrAct ⟨u₀, pu, a₀⟩ l₀) l') • pVert pu,
              by rw [smul_mul_assoc, pVert_idem]⟩ :
              LeftIdem (PAlg k W) (pVert pu)) ⟨u₀, l₀⟩).1 : PAlg k W)) q₀ = 0 := by
        rw [LeftIdem.sum_val, Finset.mul_sum, palg_sum_apply]
        refine Finset.sum_eq_zero fun l' _ => ?_
        by_cases hs : (⟨u₀, l₀⟩ : S0) = ⟨pu, l'⟩
        · cases hs; rw [piSingleLeftIdem_same]; exact hmul_pVert_coeff ⟨⟨u₀, u₀, a₀⟩, l₀⟩ _
        · rw [piSingleLeftIdem_of_ne _ _ hs, LeftIdem.zero_val, mul_zero, palg_zero_apply]
      rw [LeftIdem.smul_val, hfirst, zero_sub, neg_eq_zero, piSingleLeftIdem_same] at heval0
      change (((y ⟨⟨u₀, pu, a₀⟩, l₀⟩).1 * pArr a₀ : PAlg k W)) q₀ = 0 at heval0
      rw [hmul_pArr_coeff, dif_pos ⟨rfl, HEq.rfl⟩] at heval0
      exact hcoeff heval0
    · rintro ⟨⟨u, v, a⟩, l⟩ _ hne
      simp only [delGen, Pi.sub_apply, Finset.sum_apply, smul_sub]
      rw [LeftIdem.sub_val, palg_sub_apply, sub_eq_zero]
      have hfirst : (((y ⟨⟨u, v, a⟩, l⟩).1 *
          (∑ l', piSingleLeftIdem (fun s : S0 => pVert (k := k) s.1) ⟨v, l'⟩
            (⟨((bX v).repr (arrAct ⟨u, v, a⟩ l) l') • pVert v,
              by rw [smul_mul_assoc, pVert_idem]⟩ :
              LeftIdem (PAlg k W) (pVert v)) ⟨u₀, l₀⟩).1 : PAlg k W)) q₀ = 0 := by
        rw [LeftIdem.sum_val, Finset.mul_sum, palg_sum_apply]
        refine Finset.sum_eq_zero fun l' _ => ?_
        by_cases hs : (⟨u₀, l₀⟩ : S0) = ⟨v, l'⟩
        · cases hs; rw [piSingleLeftIdem_same]; exact hmul_pVert_coeff ⟨⟨u, u₀, a⟩, l⟩ _
        · rw [piSingleLeftIdem_of_ne _ _ hs, LeftIdem.zero_val, mul_zero, palg_zero_apply]
      rw [LeftIdem.smul_val, hfirst]; symm
      by_cases hs : (⟨u₀, l₀⟩ : S0) = ⟨u, l⟩
      · cases hs; rw [piSingleLeftIdem_same]
        change (((y ⟨⟨u₀, v, a⟩, l₀⟩).1 * pArr a : PAlg k W)) q₀ = 0
        rw [hmul_pArr_coeff, dif_neg]
        rintro ⟨rfl, haa⟩; cases eq_of_heq haa; exact hne rfl
      · rw [piSingleLeftIdem_of_ne _ _ hs, smul_zero, LeftIdem.zero_val, palg_zero_apply]
    · simp
  -- Schanuel splitting: for x : N, epsX (α x.1) = mkN x.1 = 0, so α x.1 ∈ range delX!
  let mkN : P →ₗ[PAlg k W] X := Submodule.mkQ N
  obtain ⟨α, hα⟩ := Module.projective_lifting_property epsX mkN heps_surj
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property mkN epsX (Submodule.Quotient.mk_surjective N)
  have hαx : ∀ p, epsX (α p) = mkN p := fun p => congrArg (fun h : P →ₗ[PAlg k W] X => h p) hα
  have hβu : ∀ u, mkN (β u) = epsX u := fun u => congrArg (fun h : Q0 →ₗ[PAlg k W] X => h u) hβ
  have hmemN : ∀ x : N, α x.1 ∈ LinearMap.range delX := fun x => by
    rw [hrange_eq, LinearMap.mem_ker, hαx]
    exact (Submodule.Quotient.mk_eq_zero N).mpr x.2
  let liftN : N →ₗ[PAlg k W] Q1 :=
    { toFun := fun x => (hmemN x).choose
      map_add' := fun a b => hdel_inj (by
        rw [map_add, (hmemN a).choose_spec, (hmemN b).choose_spec, (hmemN (a + b)).choose_spec]
        exact map_add α a.1 b.1)
      map_smul' := fun r a => hdel_inj (by
        rw [map_smul, (hmemN a).choose_spec, (hmemN (r • a)).choose_spec]
        exact map_smul α r a.1) }
  let inc : N →ₗ[PAlg k W] P × Q1 :=
    { toFun := fun x => (x.1, liftN x)
      map_add' := fun a b => Prod.ext rfl (map_add liftN a b)
      map_smul' := fun r a => Prod.ext rfl (map_smul liftN r a) }
  let ret : P × Q1 →ₗ[PAlg k W] N :=
    { toFun := fun pq => ⟨pq.1 - β (α pq.1 - delX pq.2), by
        rw [← Submodule.Quotient.mk_eq_zero]
        change mkN _ = 0
        rw [map_sub, hβu, map_sub, hαx]
        have : epsX (delX pq.2) = 0 := congrArg (fun h : Q1 →ₗ[PAlg k W] X => h pq.2) hcomp0
        rw [this, sub_zero, sub_self]⟩
      map_add' := fun a b => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun r a => Subtype.ext (by simp [map_smul, smul_sub]) }
  refine Module.Projective.of_split inc ret (LinearMap.ext fun x => Subtype.ext ?_)
  change x.1 - β (α x.1 - delX (liftN x)) = x.1
  have hch : delX (liftN x) = α x.1 := (hmemN x).choose_spec
  rw [hch, sub_self, map_zero, sub_zero]

end Necessity

/-! ### Slice decomposition of `BarTau`, injective modules `InjQ`, and surjectivity -/

section NecessityTail

variable {k W : Type} [Field k] [Fintype W] [DecidableEq W] [Quiver.{0, 0} W]
  [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)]

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_mem (hAcyc : IsAcyclic W) (x : PAlg k W) (f : BarTau k W) :
    barTauLAct x f.1 ∈ LinearMap.ker (barDualFunc (k := k) (V := W)) := by
  let : ∀ u v : W, DecidableEq (u ⟶ v) := fun _ _ => Classical.decEq _
  obtain ⟨e, hL, _⟩ := barTauEquiv (k := k) (V := W) hAcyc
  have heq : barTauLAct x f.1 = (e ((x ⊗ₜ[k] (1 : (PAlg k W)ᵐᵒᵖ)) • e.symm f)).1 := by
    rw [hL, e.apply_symm_apply]
  rw [heq]; exact (e _).2

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauRAct_mem (hAcyc : IsAcyclic W) (y : PAlg k W) (f : BarTau k W) :
    barTauRAct y f.1 ∈ LinearMap.ker (barDualFunc (k := k) (V := W)) := by
  let : ∀ u v : W, DecidableEq (u ⟶ v) := fun _ _ => Classical.decEq _
  obtain ⟨e, _, hR⟩ := barTauEquiv (k := k) (V := W) hAcyc
  have heq : barTauRAct y f.1 = (e (((1 : PAlg k W) ⊗ₜ[k] MulOpposite.op y) • e.symm f)).1 := by
    rw [hR, e.apply_symm_apply]
  rw [heq]; exact (e _).2

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_one (f : Idx1 W → k) : barTauLAct (1 : PAlg k W) f = f := by
  change barTauLAct (∑ v : W, pVert (k := k) v) f = f
  have hS : ∀ S : Finset W, ∀ t : Idx1 W,
      barTauLAct (∑ v ∈ S, pVert (k := k) v) f t = if t.r ∈ S then f t else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => intro t; rw [Finset.sum_empty, barTauLAct_zero, if_neg (Finset.notMem_empty _)]; rfl
    | @insert v S hvs ih =>
      rintro ⟨tu, tv, tr, tq, ta, tp, tπ⟩
      rw [Finset.sum_insert hvs, barTauLAct_add, Pi.add_apply, ih, pVert, barTauLAct_single,
        one_smul]
      dsimp only [barTauLActPath]
      by_cases h : tr = v
      · subst h; rw [dif_pos rfl, Quiver.Path.nil_comp, if_neg hvs, add_zero,
          if_pos (Finset.mem_insert_self _ _)]
      · rw [dif_neg h, zero_add]; by_cases hm : tr ∈ S <;> simp [h, hm]
  funext t; simpa using hS Finset.univ t

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_zero_right (x : PAlg k W) : barTauLAct x (0 : Idx1 W → k) = 0 :=
  palg_ind (motive := fun x => barTauLAct x (0 : Idx1 W → k) = 0)
    (barTauLAct_zero 0)
    (fun a b h₁ h₂ => by rw [barTauLAct_add, h₁, h₂, add_zero])
    (fun _ c => funext fun t => by
      rw [barTauLAct_single]; dsimp only [Pi.smul_apply, smul_eq_mul, barTauLActPath, Pi.zero_apply]
      split_ifs <;> exact mul_zero c) x

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_add_right (x : PAlg k W) (f₁ f₂ : Idx1 W → k) :
    barTauLAct x (f₁ + f₂) = barTauLAct x f₁ + barTauLAct x f₂ :=
  palg_ind (motive := fun x => barTauLAct x (f₁ + f₂) = barTauLAct x f₁ + barTauLAct x f₂)
    (by simp only [barTauLAct_zero, add_zero])
    (fun a b h₁ h₂ => by simp only [barTauLAct_add, h₁, h₂]; abel)
    (fun _ c => funext fun t => by
      rw [barTauLAct_single, barTauLAct_single, barTauLAct_single]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, barTauLActPath]
      split_ifs <;> simp [mul_add]) x

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_mul (x y : PAlg k W) (f : Idx1 W → k) :
    barTauLAct (x * y) f = barTauLAct x (barTauLAct y f) :=
  palg_ind (motive := fun x => barTauLAct (x * y) f = barTauLAct x (barTauLAct y f))
    (by rw [zero_mul, barTauLAct_zero, barTauLAct_zero])
    (fun a b h₁ h₂ => by rw [add_mul, barTauLAct_add, barTauLAct_add, h₁, h₂])
    (fun ⟨r₁, r₂, α⟩ c₁ =>
      palg_ind (motive := fun y => barTauLAct (pSingle ⟨r₁, r₂, α⟩ c₁ * y) f =
          barTauLAct (pSingle ⟨r₁, r₂, α⟩ c₁) (barTauLAct y f))
        (by rw [mul_zero, barTauLAct_zero, barTauLAct_zero_right])
        (fun a b h₁ h₂ => by
          rw [mul_add, barTauLAct_add, barTauLAct_add, barTauLAct_add_right, h₁, h₂])
        (fun ⟨r₃, r₄, β⟩ c₂ => funext fun ⟨tu, tv, tr, tq, ta, tp, tπ⟩ => by
          change barTauLAct (palgMul _ _) f _ = _
          rw [palgMul_single_single, barTauLAct_single]; dsimp only [qpathMul, Pi.smul_apply, smul_eq_mul, barTauLActPath]
          by_cases h₁ : r₄ = r₁
          · subst h₁; rw [dif_pos rfl, smul_pSingle, mul_one, barTauLAct_single]
            dsimp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
            by_cases h₂ : tr = r₂
            · subst h₂; rw [dif_pos rfl, barTauLAct_single]; dsimp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
              rw [dif_pos rfl, dif_pos rfl, Quiver.Path.comp_assoc, mul_assoc]
            · rw [dif_neg h₂, mul_zero]; symm; rw [dif_neg h₂, mul_zero]
          · rw [dif_neg h₁, smul_zero, barTauLAct_zero, Pi.zero_apply]
            by_cases h₂ : tr = r₂
            · subst h₂; rw [dif_pos rfl, barTauLAct_single]; dsimp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
              rw [dif_neg (Ne.symm h₁), mul_zero, mul_zero]
            · rw [dif_neg h₂, mul_zero]) y) x

noncomputable abbrev barTauLeftModule (hAcyc : IsAcyclic W) : Module (PAlg k W) (BarTau k W) where
  smul x f := ⟨barTauLAct x f.1, barTauLAct_mem hAcyc x f⟩
  one_smul f := Subtype.ext (barTauLAct_one f.1)
  mul_smul x y f := Subtype.ext (barTauLAct_mul x y f.1)
  smul_zero x := Subtype.ext (barTauLAct_zero_right x)
  smul_add x f₁ f₂ := Subtype.ext (barTauLAct_add_right x f₁.1 f₂.1)
  add_smul x y f := Subtype.ext (barTauLAct_add x y f.1)
  zero_smul f := Subtype.ext (barTauLAct_zero f.1)

/-- `(q, r)`-graded indices and map of `BarTau k W`. -/
structure Idx0qr (W : Type) [Quiver.{0, 0} W] (q r : W) where
  i : W
  p : Quiver.Path r i
  π : Quiver.Path i q

structure Idx1qr (W : Type) [Quiver.{0, 0} W] (q r : W) where
  u : W
  v : W
  a : u ⟶ v
  p : Quiver.Path r v
  π : Quiver.Path u q

noncomputable abbrev idx0qrFintype (hAcyc : IsAcyclic W) (q r : W) : Fintype (Idx0qr W q r) := by
  letI : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  exact Fintype.ofEquiv (Σ i : W, Quiver.Path r i × Quiver.Path i q)
    { toFun := fun ⟨i, p, π⟩ => ⟨i, p, π⟩
      invFun := fun ⟨i, p, π⟩ => ⟨i, p, π⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

noncomputable abbrev idx1qrFintype (hAcyc : IsAcyclic W) (q r : W) : Fintype (Idx1qr W q r) := by
  letI : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  exact Fintype.ofEquiv (Σ u : W, Σ v : W, (u ⟶ v) × Quiver.Path r v × Quiver.Path u q)
    { toFun := fun ⟨u, v, a, p, π⟩ => ⟨u, v, a, p, π⟩
      invFun := fun ⟨u, v, a, p, π⟩ => ⟨u, v, a, p, π⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

noncomputable def barDualQR (q r : W) : (Idx1qr W q r → k) →ₗ[k] (Idx0qr W q r → k) where
  toFun f s :=
    (∑ u : W, ∑ a : u ⟶ s.i,
      f ⟨u, s.i, a, s.p, (Quiver.Path.nil.cons a).comp s.π⟩) -
    (∑ v : W, ∑ a : s.i ⟶ v,
      f ⟨s.i, v, a, s.p.cons a, s.π⟩)
  map_add' f g := by ext s; simp [Finset.sum_add_distrib]; ring
  map_smul' c f := by ext s; simp [Finset.mul_sum, mul_sub]

/-- The fixed-`q` slice `BarTau k W · e_q`, a left `PAlg k W`-module summand of `BarTau k W`. -/
def BTSlice (k W : Type) [Field k] [Fintype W] [Quiver.{0, 0} W]
    [∀ u v : W, Fintype (u ⟶ v)] (q : W) : Type :=
  { f : BarTau k W // ∀ t : Idx1 W, t.q ≠ q → f.1 t = 0 }

noncomputable instance btSliceAddCommGroup (q : W) : AddCommGroup (BTSlice k W q) where
  add a b := ⟨a.1 + b.1, fun t ht => by change a.1.1 t + b.1.1 t = 0; rw [a.2 t ht, b.2 t ht, add_zero]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero := ⟨0, fun _ _ => rfl⟩
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul n a := ⟨n • a.1, fun t ht => by change n • a.1.1 t = 0; rw [a.2 t ht, smul_zero]⟩
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  neg a := ⟨-a.1, fun t ht => by change -a.1.1 t = 0; rw [a.2 t ht, neg_zero]⟩
  zsmul z a := ⟨z • a.1, fun t ht => by change z • a.1.1 t = 0; rw [a.2 t ht, smul_zero]⟩
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

noncomputable instance btSliceModuleK (q : W) : Module k (BTSlice k W q) where
  smul c a := ⟨c • a.1, fun t ht => by change c * a.1.1 t = 0; rw [a.2 t ht, mul_zero]⟩
  one_smul a := Subtype.ext (one_smul k a.1)
  mul_smul c d a := Subtype.ext (mul_smul c d a.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c a b := Subtype.ext (smul_add c a.1 b.1)
  add_smul c d a := Subtype.ext (add_smul c d a.1)
  zero_smul a := Subtype.ext (zero_smul k a.1)

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma barTauLAct_supp {q : W} (x : PAlg k W) {f : Idx1 W → k}
    (hf : ∀ t : Idx1 W, t.q ≠ q → f t = 0) (t : Idx1 W) (ht : t.q ≠ q) :
    barTauLAct x f t = 0 :=
  palg_ind (motive := fun x => barTauLAct x f t = 0)
    (by rw [barTauLAct_zero]; rfl)
    (fun a b h₁ h₂ => by rw [barTauLAct_add, Pi.add_apply, h₁, h₂, add_zero])
    (fun ⟨r₁, r₂, α⟩ c => by
      rw [barTauLAct_single]; simp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
      by_cases hr : t.r = r₂
      · rw [dif_pos hr, hf ⟨t.u, t.v, r₁, t.q, t.a, α.comp (hr ▸ t.p), t.π⟩ ht, mul_zero]
      · rw [dif_neg hr, mul_zero]) x

noncomputable abbrev btSliceLeftMod (hAcyc : IsAcyclic W) (q : W) :
    Module (PAlg k W) (BTSlice k W q) :=
  letI : Module (PAlg k W) (BarTau k W) := barTauLeftModule hAcyc
  { smul := fun x a => ⟨x • a.1, barTauLAct_supp x a.2⟩
    one_smul := fun a => Subtype.ext (one_smul (PAlg k W) a.1)
    mul_smul := fun x y a => Subtype.ext (mul_smul x y a.1)
    smul_zero := fun x => Subtype.ext (smul_zero x)
    smul_add := fun x a b => Subtype.ext (smul_add x a.1 b.1)
    add_smul := fun x y a => Subtype.ext (add_smul x y a.1)
    zero_smul := fun a => Subtype.ext (zero_smul (PAlg k W) a.1) }

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma btSliceScalarTower (hAcyc : IsAcyclic W) (q : W) :
    letI := btSliceLeftMod (k := k) hAcyc q
    IsScalarTower k (PAlg k W) (BTSlice k W q) := by
  let := btSliceLeftMod (k := k) hAcyc q
  refine ⟨fun c x a => Subtype.ext (Subtype.ext (funext fun t => ?_))⟩
  show barTauLAct (c • x) a.1.1 t = c * barTauLAct x a.1.1 t
  exact palg_ind (motive := fun x => barTauLAct (c • x) a.1.1 t = c * barTauLAct x a.1.1 t)
    (by rw [smul_zero, barTauLAct_zero]; simp)
    (fun x₁ x₂ h₁ h₂ => by
      rw [smul_add, barTauLAct_add, barTauLAct_add]; change barTauLAct _ _ t + barTauLAct _ _ t = c * (barTauLAct _ _ t + barTauLAct _ _ t); rw [h₁, h₂, mul_add])
    (fun p d => by
      rw [smul_pSingle, barTauLAct_single, barTauLAct_single]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]) x

omit [DecidableEq W] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma btSliceFiniteK (hAcyc : IsAcyclic W) (q : W) :
    Module.Finite k (BTSlice k W q) := by
  let : Fintype (Idx1 W) := idx1Fintype hAcyc
  let sub : Submodule k (Idx1 W → k) :=
    { carrier := { f | barDualFunc f = 0 ∧ ∀ t : Idx1 W, t.q ≠ q → f t = 0 }
      add_mem' := fun {f₁ f₂} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero],
        fun t ht => by show f₁ t + f₂ t = 0; rw [ha.2 t ht, hb.2 t ht, add_zero]⟩
      zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
      smul_mem' := fun c f hf => ⟨by rw [map_smul, hf.1, smul_zero],
        fun t ht => by change c * f t = 0; rw [hf.2 t ht, mul_zero]⟩ }
  exact Module.Finite.equiv
    ({ toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
       invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : sub ≃ₗ[k] BTSlice k W q)

/-- Left `PAlg k W`-module decomposition `BarTau k W ≃ₗ[PAlg k W] ∀ q : W, BTSlice k W q`. -/
noncomputable def barTauPiSlice (hAcyc : IsAcyclic W) :
    letI : Module (PAlg k W) (BarTau k W) := barTauLeftModule hAcyc
    letI : ∀ q : W, Module (PAlg k W) (BTSlice k W q) := btSliceLeftMod hAcyc
    BarTau k W ≃ₗ[PAlg k W] (∀ q : W, BTSlice k W q) :=
  letI : Module (PAlg k W) (BarTau k W) := barTauLeftModule hAcyc
  letI : ∀ q : W, Module (PAlg k W) (BTSlice k W q) := btSliceLeftMod hAcyc
  let proj : ∀ q : W, BarTau k W → BTSlice k W q := fun q f =>
    ⟨⟨fun t => if t.q = q then f.1 t else 0, by
      rw [LinearMap.mem_ker]; ext s
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hsq : s.q = q
      · simp only [hsq, if_true]
        have := congrFun (LinearMap.mem_ker.mp f.2) ⟨s.i, s.r, q, s.p, hsq ▸ s.π⟩
        rcases s with ⟨si, sr, sq, sp, sπ⟩; dsimp at hsq; subst hsq
        simpa [barDualFunc] using this
      · simp [hsq]⟩,
     fun t ht => if_neg ht⟩
  { toFun := fun f q => proj q f
    invFun := fun g => ∑ q : W, (g q).1
    map_add' := fun f₁ f₂ => funext fun q => Subtype.ext (Subtype.ext (funext fun t => by
      change (if t.q = q then f₁.1 t + f₂.1 t else 0) = (if t.q = q then f₁.1 t else 0) + (if t.q = q then f₂.1 t else 0); by_cases h : t.q = q <;> simp [h]))
    map_smul' := fun x f => funext fun q => Subtype.ext (Subtype.ext (funext fun t => by
      change (if t.q = q then barTauLAct x f.1 t else 0) =
        barTauLAct x (fun t' => if t'.q = q then f.1 t' else 0) t
      exact palg_ind (motive := fun x => (if t.q = q then barTauLAct x f.1 t else 0) =
          barTauLAct x (fun t' => if t'.q = q then f.1 t' else 0) t)
        (by rw [barTauLAct_zero, barTauLAct_zero]; simp)
        (fun a b h₁ h₂ => by
          rw [barTauLAct_add, barTauLAct_add, Pi.add_apply, Pi.add_apply, ← h₁, ← h₂]
          by_cases h : t.q = q <;> simp [h])
        (fun ⟨r₁, r₂, α⟩ c => by
          rw [barTauLAct_single, barTauLAct_single]
          dsimp only [Pi.smul_apply, smul_eq_mul, barTauLActPath]
          by_cases hr : t.r = r₂ <;> by_cases hq : t.q = q <;> simp [hr, hq]) x))
    left_inv := fun f => Subtype.ext (funext fun t => by
      have hval : ∀ (S : Finset W) (F : W → BarTau k W),
          (∑ q ∈ S, F q).1 t = ∑ q ∈ S, (F q).1 t := fun S F => by
        induction S using Finset.induction_on with
        | empty => rfl
        | @insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq, ← ih]; rfl
      rw [hval, Finset.sum_eq_single t.q]
      · simp [proj]
      · intro q _ hne; simp [proj, Ne.symm hne]
      · simp)
    right_inv := fun g => funext fun q₀ => Subtype.ext (Subtype.ext (funext fun t => by
      have hval : ∀ (S : Finset W) (F : W → BarTau k W),
          (∑ q ∈ S, F q).1 t = ∑ q ∈ S, (F q).1 t := fun S F => by
        induction S using Finset.induction_on with
        | empty => rfl
        | @insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq, ← ih]; rfl
      change (if t.q = q₀ then (∑ q : W, (g q).1).1 t else 0) = (g q₀).1.1 t
      by_cases ht : t.q = q₀
      · rw [if_pos ht, hval]; exact Finset.sum_eq_single q₀ (fun q _ hne => (g q).2 t (ht.trans_ne hne.symm)) (fun h => absurd (Finset.mem_univ q₀) h)
      · rw [if_neg ht, (g q₀).2 t ht])) }

/-- `pVert r • BTSlice k W q ≃ₗ[k] ker (barDualQR q r)`. -/
noncomputable def btSliceVertEquiv (hAcyc : IsAcyclic W) (q r : W) :
    letI := btSliceLeftMod (k := k) hAcyc q
    letI := btSliceScalarTower (k := k) hAcyc q
    LinearMap.range (vertEndo (k := k) (BTSlice k W q) r) ≃ₗ[k]
      LinearMap.ker (barDualQR (k := k) q r) := by
  letI := btSliceLeftMod (k := k) hAcyc q
  letI := btSliceScalarTower (k := k) hAcyc q
  have hpv : ∀ (f : Idx1 W → k) (t : Idx1 W),
      barTauLAct (pVert (k := k) r) f t = if t.r = r then f t else 0 := fun f t => by
    rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩
    rw [pVert, barTauLAct_single, one_smul]; dsimp only [barTauLActPath]
    by_cases h : tr = r
    · subst h; rw [dif_pos rfl, if_pos rfl, Quiver.Path.nil_comp]
    · rw [dif_neg h, if_neg h]
  refine
    { toFun := fun z => ⟨fun t => z.1.1.1 ⟨t.u, t.v, r, q, t.a, t.p, t.π⟩, by
        rw [LinearMap.mem_ker]; ext ⟨si, sp, sπ⟩
        have := congrFun (LinearMap.mem_ker.mp z.1.1.2) ⟨si, r, q, sp, sπ⟩
        simpa [barDualQR, barDualFunc] using this⟩
      invFun := fun g =>
        let f : BarTau k W := ⟨fun t =>
            if h : t.r = r ∧ t.q = q then
              g.1 ⟨t.u, t.v, t.a, h.1 ▸ t.p, h.2 ▸ t.π⟩
            else 0, by
          rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
          simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          by_cases h : sr = r ∧ sq = q
          · rcases h with ⟨rfl, rfl⟩
            have := congrFun (LinearMap.mem_ker.mp g.2) ⟨si, sp, sπ⟩
            simpa [barDualQR] using this
          · simp [h]⟩
        let s : BTSlice k W q := ⟨f, fun t ht => dif_neg (fun h => ht h.2)⟩
        ⟨vertEndo (BTSlice k W q) r s, ⟨s, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, s, hs⟩ => Subtype.ext (Subtype.ext (Subtype.ext (funext fun t => by
        subst hs
        rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        change barTauLAct (pVert r) _ _ = barTauLAct (pVert r) s.1.1 _
        rw [hpv, hpv]
        by_cases hr : tr = r
        · subst hr
          by_cases hq : tq = q
          · subst hq; simp only [ite_true]; exact (hpv s.1.1 ⟨tu, tv, tr, tq, ta, tp, tπ⟩).trans (if_pos rfl)
          · simp only [ite_true, hq, and_false, dite_false]; exact (s.2 ⟨tu, tv, tr, tq, ta, tp, tπ⟩ hq).symm
        · simp [hr])))
      right_inv := fun g => Subtype.ext (funext fun ⟨tu, tv, ta, tp, tπ⟩ => by
        show barTauLAct (pVert r) _ ⟨tu, tv, r, q, ta, tp, tπ⟩ = g.1 ⟨tu, tv, ta, tp, tπ⟩
        rw [hpv]; simp) }

/-! ### Injective module `InjQ q` and surjectivity of `barDualQR q r` -/

abbrev InjIdx (W : Type) [Quiver.{0, 0} W] (q : W) : Type :=
  Σ i : W, Quiver.Path i q

abbrev InjQ (k W : Type) [Field k] [Quiver.{0, 0} W] (q : W) : Type :=
  InjIdx W q → k

instance injQAddCommGroup (q : W) : AddCommGroup (InjQ k W q) :=
  inferInstanceAs (AddCommGroup (InjIdx W q → k))

instance injQModuleK (q : W) : Module k (InjQ k W q) :=
  inferInstanceAs (Module k (InjIdx W q → k))

noncomputable def injQActPath {q : W} (p : QPath W) (h : InjQ k W q) : InjQ k W q :=
  fun ⟨i, π⟩ => if hi : i = p.tgt then h ⟨p.src, p.path.comp (hi ▸ π)⟩ else 0

noncomputable def injQAct {q : W} (x : PAlg k W) (h : InjQ k W q) : InjQ k W q :=
  Finsupp.sum x fun p c => c • injQActPath p h

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_zero_left {q : W} (h : InjQ k W q) : injQAct (0 : PAlg k W) h = 0 :=
  Finsupp.sum_zero_index

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_add_left {q : W} (x y : PAlg k W) (h : InjQ k W q) :
    injQAct (x + y) h = injQAct x h + injQAct y h :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

omit [Fintype W] [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_single {q : W} (p : QPath W) (c : k) (h : InjQ k W q) :
    injQAct (pSingle p c) h = c • injQActPath p h :=
  Finsupp.sum_single_index (zero_smul _ _)

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_smul_left {q : W} (c : k) (x : PAlg k W) (h : InjQ k W q) :
    injQAct (c • x) h = c • injQAct x h :=
  palg_ind (motive := fun x => injQAct (c • x) h = c • injQAct x h)
    (by rw [smul_zero, injQAct_zero_left, smul_zero])
    (fun a b h₁ h₂ => by rw [smul_add, injQAct_add_left, injQAct_add_left, h₁, h₂, smul_add])
    (fun p d => by rw [smul_pSingle, injQAct_single, injQAct_single, mul_smul]) x

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_add_right {q : W} (x : PAlg k W) (h₁ h₂ : InjQ k W q) :
    injQAct x (h₁ + h₂) = injQAct x h₁ + injQAct x h₂ :=
  palg_ind (motive := fun x => injQAct x (h₁ + h₂) = injQAct x h₁ + injQAct x h₂)
    (by simp only [injQAct_zero_left, add_zero])
    (fun a b ih₁ ih₂ => by simp only [injQAct_add_left, ih₁, ih₂]; abel)
    (fun p c => funext fun ⟨i, π⟩ => by
      simp only [injQAct_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, injQActPath]
      split_ifs <;> simp [mul_add]) x

omit [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma injQAct_zero_right {q : W} (x : PAlg k W) : injQAct x (0 : InjQ k W q) = 0 :=
  palg_ind (motive := fun x => injQAct x (0 : InjQ k W q) = 0)
    (injQAct_zero_left 0)
    (fun a b ih₁ ih₂ => by rw [injQAct_add_left, ih₁, ih₂, add_zero])
    (fun p c => funext fun ⟨i, π⟩ => by
      simp only [injQAct_single, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, injQActPath]
      split_ifs <;> simp) x

noncomputable instance injQModulePAlg (q : W) : Module (PAlg k W) (InjQ k W q) where
  smul := injQAct
  one_smul h := by
    change injQAct (∑ v : W, pVert v) h = h
    have : ∀ S : Finset W, ∀ s : InjIdx W q,
        injQAct (∑ v ∈ S, pVert (k := k) v) h s = if s.1 ∈ S then h s else 0 := fun S => by
      induction S using Finset.induction_on with
      | empty => intro s; simp [injQAct_zero_left]
      | @insert v S hvs ih =>
        rintro ⟨i, π⟩
        rw [Finset.sum_insert hvs, injQAct_add_left, show ∀ f g : InjQ k W q, (f + g) ⟨i, π⟩ = f ⟨i, π⟩ + g ⟨i, π⟩ from fun _ _ => rfl, ih, pVert, injQAct_single,
          one_smul]
        simp only [injQActPath, Finset.mem_insert]
        by_cases hiv : i = v
        · subst hiv; simp [hvs, Quiver.Path.nil_comp]
        · simp [hiv]
    funext s; simpa using this Finset.univ s
  mul_smul x y h := by
    refine palg_ind (motive := fun x => injQAct (x * y) h = injQAct x (injQAct y h))
      (by rw [zero_mul, injQAct_zero_left, injQAct_zero_left])
      (fun a b ih₁ ih₂ => by
        rw [add_mul, injQAct_add_left, injQAct_add_left, ih₁, ih₂])
      (fun p₁ c₁ => ?_) x
    refine palg_ind (motive := fun y => injQAct (pSingle p₁ c₁ * y) h = injQAct (pSingle p₁ c₁) (injQAct y h))
      (by rw [mul_zero, injQAct_zero_left, injQAct_zero_right])
      (fun a b ih₁ ih₂ => by
        change injQAct (pSingle p₁ c₁ * (a + b)) h = injQAct (pSingle p₁ c₁) (injQAct (a + b) h)
        rw [mul_add, injQAct_add_left, injQAct_add_left, injQAct_add_right]
        exact congrArg₂ _ ih₁ ih₂)
      (fun p₂ c₂ => ?_) y
    rcases p₁ with ⟨u₁, v₁, α₁⟩; rcases p₂ with ⟨u₂, v₂, α₂⟩
    change injQAct (palgMul (pSingle ⟨u₁, v₁, α₁⟩ c₁) (pSingle ⟨u₂, v₂, α₂⟩ c₂)) h =
      injQAct (pSingle ⟨u₁, v₁, α₁⟩ c₁) (injQAct (pSingle ⟨u₂, v₂, α₂⟩ c₂) h)
    rw [palgMul_single_single, injQAct_smul_left, injQAct_single, injQAct_single]
    apply funext; rintro ⟨i, π⟩
    simp only [qpathMul, Pi.smul_apply, smul_eq_mul, injQActPath]
    by_cases h12 : v₂ = u₁
    · subst h12
      simp only [dite_true, injQAct_single, one_smul, injQActPath]
      by_cases hi : i = v₁
      · subst hi; simp [Quiver.Path.comp_assoc]; ring
      · simp [hi]
    · simp only [h12, dite_false, injQAct_zero_left, Pi.zero_apply, mul_zero]
      by_cases hi : i = v₁
      · subst hi; simp [Ne.symm h12]
      · simp [hi]
  smul_zero := injQAct_zero_right
  smul_add := injQAct_add_right
  add_smul := injQAct_add_left
  zero_smul := injQAct_zero_left

instance injQScalarTower (q : W) : IsScalarTower k (PAlg k W) (InjQ k W q) :=
  ⟨fun c x h => injQAct_smul_left c x h⟩

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
/-- Every `PAlg k W`-linear endomorphism of `InjQ k W q` is scalar multiplication (`W` acyclic). -/
lemma end_injQ_scalar (hAcyc : IsAcyclic W) (q : W)
    (η : InjQ k W q →ₗ[PAlg k W] InjQ k W q) :
    ∃ c : k, ∀ h : InjQ k W q, η h = c • h := by
  let : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  let : Fintype (InjIdx W q) := Sigma.instFintype
  let : DecidableEq (InjIdx W q) := fun ⟨i₁, π₁⟩ ⟨i₂, π₂⟩ =>
    if hi : i₁ = i₂ then by
      subst hi; exact Classical.propDecidable _
    else isFalse (fun h => hi (by cases h; rfl))
  let δ : InjIdx W q → InjQ k W q := fun s => Pi.single s 1
  have hact_δ : ∀ {i : W} (π : Quiver.Path i q),
      (pSingle ⟨i, q, π⟩ 1 : PAlg k W) • δ ⟨i, π⟩ = δ ⟨q, .nil⟩ := fun {i} π => by
    ext ⟨j, ρ⟩
    change injQAct (pSingle ⟨i, q, π⟩ 1) (δ ⟨i, π⟩) ⟨j, ρ⟩ = δ ⟨q, .nil⟩ ⟨j, ρ⟩
    rw [injQAct_single, one_smul]
    simp only [injQActPath, δ]
    by_cases hj : j = q
    · subst hj
      have hρ : ρ = .nil := by
        cases ρ with
        | nil => rfl
        | cons ρ' e => exfalso; have := hAcyc j (ρ'.cons e); simp at this
      subst hρ; simp
    · have hne : (⟨j, ρ⟩ : InjIdx W q) ≠ ⟨q, .nil⟩ := fun h => hj (by cases h; rfl)
      simp [hj, hne]
  refine ⟨η (δ ⟨q, .nil⟩) ⟨q, .nil⟩, fun h => ?_⟩
  have hbasis : ∀ s : InjIdx W q, η (δ s) = (η (δ ⟨q, .nil⟩) ⟨q, .nil⟩) • δ s := by
    rintro ⟨i, π⟩
    ext ⟨j, ρ⟩
    -- Compute (pSingle ⟨j, q, ρ⟩ 1 • η (δ ⟨i, π⟩)) ⟨q, .nil⟩ in two ways!
    have hlhs : ((pSingle ⟨j, q, ρ⟩ 1 : PAlg k W) • η (δ ⟨i, π⟩)) ⟨q, .nil⟩ =
        η (δ ⟨i, π⟩) ⟨j, ρ⟩ := by
      change injQAct (pSingle ⟨j, q, ρ⟩ 1) _ ⟨q, .nil⟩ = _
      rw [injQAct_single, one_smul]; simp [injQActPath]
    rw [← hlhs, ← η.map_smul]
    have hsm : (pSingle ⟨j, q, ρ⟩ 1 : PAlg k W) • δ ⟨i, π⟩ =
        if (⟨j, ρ⟩ : InjIdx W q) = ⟨i, π⟩ then δ ⟨q, .nil⟩ else 0 := by
      by_cases hs : (⟨j, ρ⟩ : InjIdx W q) = ⟨i, π⟩
      · cases hs; rw [if_pos rfl, hact_δ]
      · rw [if_neg hs]; ext ⟨w, σ⟩
        change injQAct (pSingle ⟨j, q, ρ⟩ 1) (δ ⟨i, π⟩) ⟨w, σ⟩ = 0
        rw [injQAct_single, one_smul]; simp only [injQActPath, δ]
        by_cases hw : w = q
        · subst hw
          have hσ : σ = .nil := by
            cases σ with
            | nil => rfl
            | cons σ' e => exfalso; have := hAcyc w (σ'.cons e); simp at this
          subst hσ; simp only [dite_true]
          rw [Quiver.Path.comp_nil]; exact Pi.single_eq_of_ne (M := fun _ : InjIdx W w => k) hs 1
        · simp [hw]
    rw [hsm]
    by_cases hs : (⟨j, ρ⟩ : InjIdx W q) = ⟨i, π⟩
    · rw [if_pos hs]; simp [δ, hs]
    · rw [if_neg hs, map_zero]; simp [δ, Pi.single_eq_of_ne hs]
  have hexp : h = ∑ s : InjIdx W q, h s • δ s := by
    apply funext; intro s₀; simp [δ, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hexp]
  have hmap_k : ∀ (c : k) (g : InjQ k W q), η (c • g) = c • η g := fun c g => by
    rw [← algebraMap_smul (PAlg k W) c g, η.map_smul, algebraMap_smul]
  rw [map_sum]
  have hst : ∀ s : InjIdx W q, η (h s • δ s) = (h s) • (η (δ ⟨q, .nil⟩) ⟨q, .nil⟩ • δ s) := fun s => by
    rw [hmap_k, hbasis s]
  simp_rw [hst, smul_comm _ (η (δ ⟨q, .nil⟩) ⟨q, .nil⟩)]
  rw [← Finset.smul_sum, ← hexp]

/-- Abstract splitting helper: if `0 → Q1 →[del] Q0 →[eps] I → 0` is short exact over `R`,
`End_R(I)` consists of `k`-scalars, and a nonzero `φ : I →ₗ[R] P` has projective range, then `del`
admits a left inverse `ret : Q0 →ₗ[R] Q1` with `ret.comp del = id`. -/
lemma ses_retract_of_scalar_end {k R Q1 Q0 I P : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q0] [Module R Q0]
    [AddCommGroup I] [Module k I] [Module R I] [IsScalarTower k R I]
    [AddCommGroup P] [Module R P]
    (del : Q1 →ₗ[R] Q0) (eps : Q0 →ₗ[R] I)
    (hdel_inj : Function.Injective del) (heps_surj : Function.Surjective eps)
    (hcomp0 : eps.comp del = 0) (hker_le : LinearMap.ker eps ≤ LinearMap.range del)
    (hend : ∀ η : I →ₗ[R] I, ∃ c : k, ∀ h : I, η h = c • h)
    (φ : I →ₗ[R] P) (hφ_ne : φ ≠ 0) [Module.Projective R (LinearMap.range φ)] :
    ∃ ret : Q0 →ₗ[R] Q1, ret.comp del = LinearMap.id := by
  let φR : I →ₗ[R] LinearMap.range φ := φ.rangeRestrict
  obtain ⟨sp, hsp⟩ := Module.projective_lifting_property φR LinearMap.id
    φ.surjective_rangeRestrict
  have hφsp : ∀ z, φR (sp z) = z := fun z => congrArg (fun l : _ →ₗ[R] _ => l z) hsp
  obtain ⟨c₀, hc₀⟩ := hend (sp.comp φR)
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    obtain ⟨h, hh⟩ : ∃ h, φ h ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (LinearMap.ext hall)
    have h1 : φR (sp (φR h)) = φR h := hφsp (φR h)
    have h2 : sp (φR h) = 0 := by change (sp.comp φR) h = 0; rw [hc₀, hc0, zero_smul]
    rw [h2, map_zero] at h1
    exact hh (congrArg Subtype.val h1.symm)
  have hφ_inj : Function.Injective φR := fun h₁ h₂ hh => by
    have h0 : (sp.comp φR) (h₁ - h₂) = 0 := by
      rw [LinearMap.comp_apply, map_sub, map_sub, hh, sub_self]
    rw [hc₀] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hc₀_ne)
  have : Module.Projective R I :=
    Module.Projective.of_equiv (LinearEquiv.ofBijective φR ⟨hφ_inj, φ.surjective_rangeRestrict⟩).symm
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property eps LinearMap.id heps_surj
  have heps_σ : ∀ h, eps (σ₀ h) = h := fun h => congrArg (fun l : _ →ₗ[R] _ => l h) hσ₀
  have hmem_ret : ∀ u : Q0, u - σ₀ (eps u) ∈ LinearMap.range del := fun u =>
    hker_le (by rw [LinearMap.mem_ker, map_sub, heps_σ, sub_self])
  refine ⟨{ toFun := fun u => (hmem_ret u).choose
            map_add' := fun u₁ u₂ => hdel_inj (
              calc del ((hmem_ret (u₁ + u₂)).choose)
                  = u₁ + u₂ - σ₀ (eps (u₁ + u₂)) := (hmem_ret (u₁ + u₂)).choose_spec
                _ = (u₁ - σ₀ (eps u₁)) + (u₂ - σ₀ (eps u₂)) := by rw [map_add, map_add]; abel
                _ = del ((hmem_ret u₁).choose) + del ((hmem_ret u₂).choose) := by
                    rw [(hmem_ret u₁).choose_spec, (hmem_ret u₂).choose_spec]
                _ = del ((hmem_ret u₁).choose + (hmem_ret u₂).choose) := (map_add del _ _).symm)
            map_smul' := fun x u => hdel_inj (
              calc del ((hmem_ret (x • u)).choose)
                  = x • u - σ₀ (eps (x • u)) := (hmem_ret (x • u)).choose_spec
                _ = x • (u - σ₀ (eps u)) := by rw [map_smul, map_smul, smul_sub]
                _ = x • del ((hmem_ret u).choose) := by rw [(hmem_ret u).choose_spec]
                _ = del (x • (hmem_ret u).choose) := (map_smul del x _).symm) },
    LinearMap.ext fun y => hdel_inj (
      calc del ((hmem_ret (del y)).choose)
          = del y - σ₀ (eps (del y)) := (hmem_ret (del y)).choose_spec
        _ = del y := by
            have hy0 : eps (del y) = 0 := congrArg (fun l : Q1 →ₗ[R] _ => l y) hcomp0
            rw [hy0, map_zero, sub_zero])⟩

omit [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma pVert_sandwich_expand (hAcyc : IsAcyclic W) (r' si : W) (x : PAlg k W) :
    let : Fintype (Quiver.Path r' si) := pathFintype hAcyc r' si
    pVert (k := k) si * (x * pVert r') =
      ∑ p : Quiver.Path r' si,
        pSingle ⟨r', si, p⟩ ((pVert (k := k) si * (x * pVert r') : QPath W →₀ k) ⟨r', si, p⟩) := by
  let : Fintype (Quiver.Path r' si) := pathFintype hAcyc r' si
  let : DecidableEq (Quiver.Path r' si) := Classical.decEq _
  refine palg_ind (motive := fun x => pVert (k := k) si * (x * pVert r') =
      ∑ p : Quiver.Path r' si,
        pSingle ⟨r', si, p⟩ ((pVert (k := k) si * (x * pVert r') : QPath W →₀ k) ⟨r', si, p⟩))
    (by
      rw [zero_mul, mul_zero]
      exact (Finset.sum_eq_zero fun p _ => (congrArg (pSingle ⟨r', si, p⟩)
        (congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', si, p⟩)
          (mul_zero (pVert (k := k) si)))).trans (pSingle_zero ⟨r', si, p⟩)).symm)
    (fun a b h₁ h₂ => by
      rw [add_mul, mul_add, h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← pSingle_add]
      exact congrArg (pSingle _) (congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', si, p⟩)
        (mul_add (pVert (k := k) si) (a * pVert r') (b * pVert r')).symm))
    (fun (qp : QPath W) c => by
      rcases qp with ⟨pu, pv, pp⟩
      have hv : pVert (k := k) si * (pSingle ⟨pu, pv, pp⟩ c * pVert r') =
          if r' = pu ∧ pv = si then pSingle ⟨pu, pv, pp⟩ c else 0 := by
        change palgMul (pVert si) (palgMul _ (pVert r')) = _
        rw [palgMul_pVert_right]
        by_cases h1 : r' = pu
        · simp only [h1, if_true, true_and, palgMul_pVert_left]
          by_cases h2 : pv = si <;> simp [h2]
        · simp [h1, palgMul_zero_right]
      by_cases h : r' = pu ∧ pv = si
      · rcases h with ⟨rfl, rfl⟩
        have hv1 : pVert (k := k) pv * (pSingle ⟨r', pv, pp⟩ c * pVert r') =
            pSingle ⟨r', pv, pp⟩ c := hv.trans (if_pos ⟨rfl, rfl⟩)
        rw [hv1]
        symm
        rw [Finset.sum_eq_single pp]
        · exact congrArg (pSingle ⟨r', pv, pp⟩)
            ((congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', pv, pp⟩) hv1).trans
              Finsupp.single_eq_same)
        · intro p _ hne
          exact (congrArg (pSingle ⟨r', pv, p⟩)
            ((congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', pv, p⟩) hv1).trans
              (Finsupp.single_eq_of_ne (fun h2 => hne (eq_of_heq (QPath.mk.inj h2).2.2))))).trans
            (pSingle_zero (k := k) ⟨r', pv, p⟩)
        · intro habs; exact False.elim (habs (Finset.mem_univ pp))
      · have hv0 : pVert (k := k) si * (pSingle ⟨pu, pv, pp⟩ c * pVert r') = 0 :=
          hv.trans (if_neg h)
        rw [hv0]
        exact (Finset.sum_eq_zero fun p _ => (congrArg (pSingle ⟨r', si, p⟩)
          (congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', si, p⟩) hv0)).trans
          (pSingle_zero (k := k) ⟨r', si, p⟩)).symm) x

open Classical in
lemma barDualQR_dual_pair (hAcyc : IsAcyclic W) (q r' : W)
    (f : Idx1qr W q r' → k) (g : Idx0qr W q r' → k) :
    let : Fintype (Idx0qr W q r') := idx0qrFintype hAcyc q r'
    let : Fintype (Idx1qr W q r') := idx1qrFintype hAcyc q r'
    (∑ s : Idx0qr W q r', barDualQR q r' f s * g s) =
      ∑ t : Idx1qr W q r', f t *
        ((match pathUncons t.π with
          | Sum.inl _ => (0 : k)
          | Sum.inr ⟨v', a', π'⟩ =>
            if h : v' = t.v ∧ HEq a' t.a then g ⟨t.v, t.p, h.1 ▸ π'⟩ else 0) -
         (match t.p with
          | .nil => (0 : k)
          | @Quiver.Path.cons _ _ _ u' _ p₀ a' =>
            if h : u' = t.u ∧ HEq a' t.a then g ⟨t.u, h.1 ▸ p₀, t.π⟩ else 0)) := by
  let : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  let := idx0qrFintype hAcyc q r'
  let := idx1qrFintype hAcyc q r'
  simp_rw [barDualQR, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_sub_distrib]
  let e0 : Idx0qr W q r' ≃ Σ i : W, Quiver.Path r' i × Quiver.Path i q :=
    { toFun := fun ⟨i, p, π⟩ => ⟨i, p, π⟩, invFun := fun ⟨i, p, π⟩ => ⟨i, p, π⟩,
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  let e1 : Idx1qr W q r' ≃ Σ u : W, Σ v : W, (u ⟶ v) × Quiver.Path r' v × Quiver.Path u q :=
    { toFun := fun ⟨u, v, a, p, π⟩ => ⟨u, v, a, p, π⟩,
      invFun := fun ⟨u, v, a, p, π⟩ => ⟨u, v, a, p, π⟩,
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  congr 1
  · simp_rw [Finset.sum_mul]
    rw [Fintype.sum_equiv e0 _ (fun x => ∑ u : W, ∑ a : u ⟶ x.1,
          f ⟨u, x.1, a, x.2.1, (Quiver.Path.nil.cons a).comp x.2.2⟩ * g ⟨x.1, x.2.1, x.2.2⟩)
          (fun ⟨_, _, _⟩ => rfl),
        Fintype.sum_equiv e1 _ (fun y => f ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩ *
          match pathUncons y.2.2.2.2 with
          | Sum.inl _ => (0 : k)
          | Sum.inr ⟨v', a', π'⟩ =>
            if h : v' = y.2.1 ∧ HEq a' y.2.2.1 then g ⟨y.2.1, y.2.2.2.1, h.1 ▸ π'⟩ else 0)
          (fun ⟨_, _, _, _, π⟩ => by
            dsimp only [e1]; rcases pathUncons π with _ | ⟨_, _, _⟩ <;> rfl)]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    have hrhs : ∀ (u v : W) (a : u ⟶ v) (p : Quiver.Path r' v),
        (∑ π : Quiver.Path u q, f ⟨u, v, a, p, π⟩ *
          match pathUncons π with
          | Sum.inl _ => (0 : k)
          | Sum.inr ⟨v', a', π'⟩ =>
            if h : v' = v ∧ HEq a' a then g ⟨v, p, h.1 ▸ π'⟩ else 0) =
        ∑ π' : Quiver.Path v q,
          f ⟨u, v, a, p, (Quiver.Path.nil.cons a).comp π'⟩ * g ⟨v, p, π'⟩ := fun u v a p => by
      rw [← Equiv.sum_comp (pathFirstEquiv u q).symm]
      simp only [Fintype.sum_sum_type, pathFirstEquiv, Equiv.coe_fn_symm_mk]
      have h1 : (∑ x : PLift (u = q), f ⟨u, v, a, p, x.1 ▸ .nil⟩ *
          match pathUncons (x.1 ▸ Quiver.Path.nil : Quiver.Path u q) with
          | Sum.inl _ => (0 : k)
          | Sum.inr ⟨v', a', π'⟩ =>
            if h : v' = v ∧ HEq a' a then g ⟨v, p, h.1 ▸ π'⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun ⟨heq⟩ _ => ?_; subst heq; simp [pathUncons_nil]
      rw [h1, zero_add, Fintype.sum_sigma, Finset.sum_eq_single v]
      · simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun π' _ => ?_
          rw [pathUncons_cons_comp]; simp
        · intro a' _ hne; refine Finset.sum_eq_zero fun π' _ => ?_
          rw [pathUncons_cons_comp]; simp [hne]
        · simp
      · intro v' _ hne; simp only [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun π' _ => ?_
        rw [pathUncons_cons_comp]; dsimp only
        rw [dif_neg (fun h => hne h.1), mul_zero]
      · simp
    trans (∑ u : W, ∑ v : W, ∑ a : u ⟶ v, ∑ p : Quiver.Path r' v, ∑ π' : Quiver.Path v q,
        f ⟨u, v, a, p, (Quiver.Path.nil.cons a).comp π'⟩ * g ⟨v, p, π'⟩)
    · trans (∑ i : W, ∑ u : W, ∑ a : u ⟶ i, ∑ p : Quiver.Path r' i, ∑ π' : Quiver.Path i q,
          f ⟨u, i, a, p, (Quiver.Path.nil.cons a).comp π'⟩ * g ⟨i, p, π'⟩)
      · refine Finset.sum_congr rfl fun i _ => ?_
        trans (∑ u : W, ∑ p : Quiver.Path r' i, ∑ π' : Quiver.Path i q, ∑ a : u ⟶ i,
            f ⟨u, i, a, p, (Quiver.Path.nil.cons a).comp π'⟩ * g ⟨i, p, π'⟩)
        · exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm
        · exact Finset.sum_congr rfl fun u _ =>
            (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm
      · exact Finset.sum_comm
    · symm
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ =>
          (Finset.sum_congr rfl fun π _ => by
            rcases pathUncons π with _ | ⟨_, _, _⟩ <;> rfl).trans (hrhs u v a p)
  · simp_rw [Finset.sum_mul]
    rw [Fintype.sum_equiv e0 _ (fun x => ∑ v : W, ∑ a : x.1 ⟶ v,
          f ⟨x.1, v, a, x.2.1.cons a, x.2.2⟩ * g ⟨x.1, x.2.1, x.2.2⟩)
          (fun ⟨_, _, _⟩ => rfl),
        Fintype.sum_equiv e1 _ (fun y => f ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩ *
          match y.2.2.2.1 with
          | .nil => (0 : k)
          | @Quiver.Path.cons _ _ _ u' _ p₀ a' =>
            if h : u' = y.1 ∧ HEq a' y.2.2.1 then g ⟨y.1, h.1 ▸ p₀, y.2.2.2.2⟩ else 0)
          (fun ⟨_, _, _, p, _⟩ => by cases p <;> rfl)]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    have hrhs2 : ∀ (u v : W) (a : u ⟶ v),
        (∑ p : Quiver.Path r' v, ∑ π : Quiver.Path u q, f ⟨u, v, a, p, π⟩ *
          match p with
          | .nil => (0 : k)
          | @Quiver.Path.cons _ _ _ u' _ p₀ a' =>
            if h : u' = u ∧ HEq a' a then g ⟨u, h.1 ▸ p₀, π⟩ else 0) =
        ∑ p₀ : Quiver.Path r' u, ∑ π : Quiver.Path u q,
          f ⟨u, v, a, p₀.cons a, π⟩ * g ⟨u, p₀, π⟩ := fun u v a => by
      rw [← Equiv.sum_comp (pathLastEquiv r' v).symm]
      simp only [Fintype.sum_sum_type, pathLastEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_eq_zero (fun ⟨heq⟩ _ => by subst heq; simp),
        zero_add, Fintype.sum_sigma, Finset.sum_eq_single u]
      · simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p₀ _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; simp [hne]
        · simp
      · intro u' _ hne; simp only [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun a' _ =>
          Finset.sum_eq_zero fun π' _ => ?_
        rw [dif_neg (fun h => hne h.1), mul_zero]
      · simp
    trans (∑ u : W, ∑ v : W, ∑ a : u ⟶ v, ∑ p₀ : Quiver.Path r' u, ∑ π : Quiver.Path u q,
        f ⟨u, v, a, p₀.cons a, π⟩ * g ⟨u, p₀, π⟩)
    · refine Finset.sum_congr rfl fun i _ => ?_
      trans (∑ v : W, ∑ p₀ : Quiver.Path r' i, ∑ π : Quiver.Path i q, ∑ a : i ⟶ v,
        f ⟨i, v, a, p₀.cons a, π⟩ * g ⟨i, p₀, π⟩)
      · exact (Finset.sum_congr rfl fun p₀ _ => Finset.sum_comm).trans Finset.sum_comm
      · exact Finset.sum_congr rfl fun v _ =>
          (Finset.sum_congr rfl fun p₀ _ => Finset.sum_comm).trans Finset.sum_comm
    · symm
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun a _ =>
          (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ =>
            by cases p <;> rfl).trans (hrhs2 u v a)

/-- Surjectivity of `barDualQR q r` whenever `BTSlice k W q ≠ 0` (i.e. some `r₀` has
`ker (barDualQR q r₀) ≠ ⊥`). -/
lemma barDualQR_surjective (hAcyc : IsAcyclic W) (q : W)
    (hnz : ∃ r₀ : W, ∃ f₀ : Idx1qr W q r₀ → k, barDualQR q r₀ f₀ = 0 ∧ f₀ ≠ 0) (r : W) :
    Function.Surjective (barDualQR (k := k) q r) := by
  let : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  let : ∀ a b : W, DecidableEq (Quiver.Path a b) := fun _ _ => Classical.decEq _
  let : Fintype (QPath W) := qpathFintype W hAcyc
  let : Fintype (InjIdx W q) := Sigma.instFintype
  let : DecidableEq (InjIdx W q) := fun ⟨i₁, π₁⟩ ⟨i₂, π₂⟩ =>
    if hi : i₁ = i₂ then by subst hi; exact inferInstance
    else isFalse (fun h => hi (by cases h; rfl))
  let S1 := Σ a : QArrow W, Quiver.Path a.src q
  let : Fintype S1 := Sigma.instFintype
  let : DecidableEq S1 := fun ⟨a₁, π₁⟩ ⟨a₂, π₂⟩ =>
    if ha : a₁ = a₂ then by subst ha; exact inferInstance
    else isFalse (fun h => ha (by cases h; rfl))
  let Q0 := ∀ s : InjIdx W q, LeftIdem (PAlg k W) (pVert (k := k) s.1)
  let Q1 := ∀ t : S1, LeftIdem (PAlg k W) (pVert (k := k) t.1.tgt)
  -- Explicit standard projective resolution 0 → Q1 →[del] Q0 →[eps] InjQ k W q → 0:
  let δ : InjIdx W q → InjQ k W q := fun s => Pi.single s 1
  have hδ_vert : ∀ s : InjIdx W q, (pVert (k := k) s.1) • δ s = δ s := fun ⟨i, π⟩ => by
    ext ⟨j, ρ⟩
    change injQAct (pVert i) (δ ⟨i, π⟩) ⟨j, ρ⟩ = δ ⟨i, π⟩ ⟨j, ρ⟩
    rw [pVert, injQAct_single, one_smul]; simp only [injQActPath, δ]
    by_cases hj : j = i
    · subst hj; simp [Quiver.Path.nil_comp]
    · rw [dif_neg hj, Pi.single_eq_of_ne (M := fun _ : InjIdx W q => k) (fun h => hj (by cases h; rfl)) 1]
  have hδ_arr : ∀ (a : QArrow W) (σ : Quiver.Path a.src q),
      (pArr (k := k) a.arr) • δ ⟨a.src, σ⟩ =
        match pathUncons σ with
        | Sum.inl _ => 0
        | Sum.inr ⟨v', a', π'⟩ =>
          @dite _ (v' = a.tgt ∧ HEq a' a.arr) (Classical.propDecidable _) (fun h => δ ⟨a.tgt, h.1 ▸ π'⟩) (fun _ => 0) := by
    rintro ⟨u, v, a⟩ σ
    have hsp := pathUncons_spec σ
    cases hu : pathUncons σ with
    | inl heq =>
      rcases heq with ⟨rfl⟩; rw [hu] at hsp; dsimp at hsp; subst hsp
      ext ⟨j, ρ⟩
      change injQAct (pArr a) (δ ⟨u, .nil⟩) ⟨j, ρ⟩ = 0
      rw [pArr, injQAct_single, one_smul]; simp only [injQActPath, δ]
      by_cases hj : j = v
      · subst hj; simp only [dite_true]
        refine Pi.single_eq_of_ne (M := fun _ : InjIdx W u => k) (fun heq => ?_) 1
        have hpeq : (Quiver.Path.nil.cons a).comp ρ = (.nil : Quiver.Path u u) := by injection heq with _ hh
        have hlen := congrArg Quiver.Path.length hpeq; simp [Quiver.Path.length_comp] at hlen
      · simp [hj]
    | inr tr =>
      rcases tr with ⟨v', a', π'⟩; rw [hu] at hsp; dsimp at hsp; subst hsp
      ext ⟨j, ρ⟩
      change injQAct (pArr a) (δ ⟨u, (Quiver.Path.nil.cons a').comp π'⟩) ⟨j, ρ⟩ = _
      rw [pArr, injQAct_single, one_smul]; simp only [injQActPath, δ]
      by_cases h : v' = v ∧ HEq a' a
      · rcases h with ⟨rfl, haa⟩; cases eq_of_heq haa
        simp only [and_self, heq_eq_eq, dite_true]
        by_cases hj : j = v'
        · subst hj; simp only [dite_true]
          by_cases hρ : ρ = π'
          · subst hρ; simp
          · rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne (fun h2 => hρ (by cases h2; rfl))]
            intro h2
            have hpeq : (Quiver.Path.nil.cons a).comp ρ = (Quiver.Path.nil.cons a).comp π' := by
              injection h2 with _ hh
            have hun := congrArg pathUncons hpeq
            rw [pathUncons_cons_comp, pathUncons_cons_comp] at hun
            exact hρ (by cases hun; rfl)
        · rw [dif_neg hj, Pi.single_eq_of_ne (M := fun _ : InjIdx W q => k) (fun h2 => hj (by cases h2; rfl)) 1]
      · simp only [h, dite_false, Pi.zero_apply]
        by_cases hj : j = v
        · subst hj; simp only [dite_true]
          refine Pi.single_eq_of_ne (M := fun _ : InjIdx W q => k) (fun h2 => h ?_) 1
          have hpeq : (Quiver.Path.nil.cons a).comp ρ = (Quiver.Path.nil.cons a').comp π' := by
            injection h2 with _ hh
          have hun := congrArg pathUncons hpeq
          rw [pathUncons_cons_comp, pathUncons_cons_comp] at hun
          have hvv : j = v' := by cases hun; rfl
          subst hvv
          exact ⟨rfl, heq_of_eq (by cases hun; rfl)⟩
        · simp [hj]
  let eps : Q0 →ₗ[PAlg k W] InjQ k W q :=
    { toFun := fun u => ∑ s : InjIdx W q, (u s).1 • δ s
      map_add' := fun u₁ u₂ => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => add_smul (u₁ s).1 (u₂ s).1 _
      map_smul' := fun x u => by
        simp only [Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun s _ => mul_smul x (u s).1 _ }
  let delPos : S1 → Q0 := fun ⟨a, σ⟩ =>
    match pathUncons σ with
    | Sum.inl _ => 0
    | Sum.inr ⟨v', a', π'⟩ =>
      @dite _ (v' = a.tgt ∧ HEq a' a.arr) (Classical.propDecidable _)
        (fun h => piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨a.tgt, h.1 ▸ π'⟩
          ⟨pVert a.tgt, pVert_idem a.tgt⟩)
        (fun _ => 0)
  let delGen : S1 → Q0 := fun ⟨a, σ⟩ =>
    delPos ⟨a, σ⟩ -
    piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨a.src, σ⟩
      ⟨pArr a.arr, pArr_mul_pVert a.arr⟩
  let del : Q1 →ₗ[PAlg k W] Q0 :=
    { toFun := fun y => ∑ t : S1, (y t).1 • delGen t
      map_add' := fun y₁ y₂ => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => add_smul (y₁ t).1 (y₂ t).1 _
      map_smul' := fun x y => by
        simp only [Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun t _ => mul_smul x (y t).1 _ }
  have heps_single : ∀ (s : InjIdx W q) (z : LeftIdem (PAlg k W) (pVert s.1)),
      eps (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s z) = z.1 • δ s :=
    fun s z => by
      simp only [eps, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single s]
      · rw [piSingleLeftIdem_same]
      · intro s' _ hne; rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, zero_smul]
      · simp
  have heps_surj : Function.Surjective eps := fun h => by
    refine ⟨fun s => ⟨h s • pVert s.1, by rw [smul_mul_assoc, pVert_idem]⟩, ?_⟩
    apply funext; intro s₀
    have hsm : ∀ s : InjIdx W q, (h s • pVert (k := k) s.1) • δ s = h s • δ s := fun s => by
      rw [smul_assoc, hδ_vert]
    simp only [eps, LinearMap.coe_mk, AddHom.coe_mk, hsm, Finset.sum_apply, Pi.smul_apply, δ,
      smul_eq_mul]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hne; change h s * (δ s s₀) = 0; rw [show δ s s₀ = 0 from Pi.single_eq_of_ne (Ne.symm hne) 1, mul_zero]
    · simp
  have hcomp0 : eps.comp del = 0 := LinearMap.ext fun y => by
    have hdy : del y = ∑ t : S1, (y t).1 • delGen t := rfl
    rw [LinearMap.comp_apply, hdy, LinearMap.zero_apply]
    rw [map_sum]
    refine Finset.sum_eq_zero fun ⟨a, σ⟩ _ => ?_
    rw [map_smul]
    suffices eps (delGen ⟨a, σ⟩) = 0 by rw [this, smul_zero]
    simp only [delGen, map_sub, heps_single, hδ_arr, delPos]
    cases pathUncons σ with
    | inl _ => simp
    | inr tr =>
      rcases tr with ⟨v', a', π'⟩; dsimp only
      by_cases h : v' = a.tgt ∧ HEq a' a.arr
      · rw [dif_pos h, dif_pos h, heps_single]; dsimp only; rw [hδ_vert ⟨a.tgt, h.1 ▸ π'⟩, sub_self]
      · rw [dif_neg h, dif_neg h, map_zero, sub_self]
  have hker_le : LinearMap.ker eps ≤ LinearMap.range del := by
    intro u hu
    let red : InjQ k W q → Q0 := fun h s =>
      ⟨h s • pVert s.1, by rw [smul_mul_assoc, pVert_idem]⟩
    have hred_add : ∀ h₁ h₂, red (h₁ + h₂) = red h₁ + red h₂ := fun h₁ h₂ => by
      ext s; exact LeftIdem.ext (add_smul (h₁ s) (h₂ s) _)
    have hred_smul : ∀ (c : k) h, red (c • h) = algebraMap k (PAlg k W) c • red h := fun c h => by
      ext s; apply LeftIdem.ext
      change (c * h s) • pVert s.1 = algebraMap k _ c * (h s • pVert s.1)
      rw [← Algebra.smul_def, smul_smul]
    have hstep : ∀ (n : ℕ) (i w : W) (p : Quiver.Path i w) (π : Quiver.Path i q),
        p.length = n →
        piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨i, π⟩
          ⟨pSingle ⟨i, w, p⟩ 1, by change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩ -
        red ((pSingle ⟨i, w, p⟩ 1 : PAlg k W) • δ ⟨i, π⟩) ∈ LinearMap.range del := by
      intro n
      induction n with
      | zero =>
        intro i w p π hlen
        cases p with
        | nil =>
          have heq : piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨i, π⟩
              ⟨pVert i, pVert_idem i⟩ = red (δ ⟨i, π⟩) := by
            ext s; apply LeftIdem.ext
            by_cases hs : s = ⟨i, π⟩
            · subst hs; simp [piSingleLeftIdem_same, red, δ]
            · rw [piSingleLeftIdem_of_ne _ _ hs]; dsimp only [red, δ]; rw [Pi.single_eq_of_ne hs, zero_smul]; rfl
          change piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨i, π⟩ ⟨pVert (k := k) i, pVert_idem i⟩ - red (pVert (k := k) i • δ ⟨i, π⟩) ∈ _
          rw [hδ_vert ⟨i, π⟩, heq, sub_self]; exact zero_mem _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro i w p π hlen
        have hsp := pathUncons_spec p
        cases hp : pathUncons p with
        | inl heq => rcases heq with ⟨rfl⟩; rw [hp] at hsp; dsimp at hsp; subst hsp; simp at hlen
        | inr tr =>
          rcases tr with ⟨j, a, p'⟩; rw [hp] at hsp; dsimp at hsp; subst hsp
          simp only [Quiver.Path.length_comp, Quiver.Path.length_cons,
            Quiver.Path.length_nil] at hlen
          have hn' : p'.length = n := by omega
          let t₀ : S1 := ⟨⟨i, j, a⟩, π⟩
          let z' : LeftIdem (PAlg k W) (pVert (k := k) j) :=
            ⟨pSingle ⟨j, w, p'⟩ 1, by change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩
          let y : Q1 := piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt) t₀ z'
          have hdy : del y = z'.1 • delPos t₀ -
              piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨i, π⟩
                ⟨pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1, by
                  change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩ := by
            simp only [del, LinearMap.coe_mk, AddHom.coe_mk, y]
            rw [Finset.sum_eq_single t₀]
            · simp only [piSingleLeftIdem_same, delGen, smul_sub, t₀]
              congr 1; ext s
              by_cases hs : s = ⟨i, π⟩
              · subst hs; rw [Pi.smul_apply, piSingleLeftIdem_same, piSingleLeftIdem_same]; exact LeftIdem.ext (pSingle_comp (Quiver.Path.nil.cons a) p')
              · rw [Pi.smul_apply, piSingleLeftIdem_of_ne _ _ hs, piSingleLeftIdem_of_ne _ _ hs, smul_zero]
            · intro t _ ht
              rw [piSingleLeftIdem_of_ne _ _ ht, LeftIdem.zero_val, zero_smul]
            · simp
          have hact_eq : (pSingle ⟨i, w, (Quiver.Path.nil.cons a).comp p'⟩ 1 : PAlg k W) •
              δ ⟨i, π⟩ = z'.1 • ((pArr (k := k) a) • δ ⟨i, π⟩) := by
            rw [← mul_smul]; congr 1; exact (pSingle_comp (Quiver.Path.nil.cons a) p').symm
          have hpos_mem : z'.1 • delPos t₀ - red (z'.1 • ((pArr (k := k) a) • δ ⟨i, π⟩)) ∈
              LinearMap.range del := by
            simp only [delPos, t₀]; rw [hδ_arr ⟨i, j, a⟩ π]
            cases pathUncons π with
            | inl _ =>
              simp only [smul_zero]
              have hr0 : red 0 = 0 := by ext s; exact LeftIdem.ext (zero_smul k _)
              rw [hr0, sub_zero]; exact zero_mem _
            | inr tr' =>
              rcases tr' with ⟨v', a', π'⟩; dsimp only
              by_cases h : v' = j ∧ HEq a' a
              · rw [dif_pos h, dif_pos h]
                have hsm : z'.1 • piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1)
                    ⟨j, h.1 ▸ π'⟩ ⟨pVert j, pVert_idem j⟩ =
                    piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1)
                      ⟨j, h.1 ▸ π'⟩ z' := by
                  rw [← (piSingleLeftIdem _ _).map_smul]; congr 1; exact LeftIdem.ext z'.2
                rw [hsm]; exact ih j w p' (h.1 ▸ π') hn'
              · have hr0 : red 0 = 0 := by ext s; exact LeftIdem.ext (zero_smul k _)
                rw [dif_neg h, dif_neg h, smul_zero, smul_zero, hr0, sub_zero]; exact zero_mem _
          have hcomb := sub_mem hpos_mem (⟨y, rfl⟩ : del y ∈ LinearMap.range del)
          rw [hdy, ← hact_eq] at hcomb
          convert hcomb using 1; abel
    have hmod_s : ∀ (s : InjIdx W q) (z : LeftIdem (PAlg k W) (pVert s.1)),
        piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s z -
          red (z.1 • δ s) ∈ LinearMap.range del := by
      rintro ⟨i, π⟩ z
      suffices ∀ x : PAlg k W,
          piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨i, π⟩
            ⟨x * pVert i, by rw [mul_assoc, pVert_idem]⟩ -
          red ((x * pVert i) • δ ⟨i, π⟩) ∈ LinearMap.range del by
        simpa only [z.2] using this z.1
      refine palg_ind (by
        have h0 : red 0 = 0 := by ext s; exact LeftIdem.ext (zero_smul k _)
        have h1 : (⟨0 * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
            LeftIdem (PAlg k W) (pVert i)) = 0 := LeftIdem.ext (zero_mul _)
        rw [h1, zero_mul, zero_smul, map_zero, h0, sub_self]; exact zero_mem _)
        (fun a b h₁ h₂ => by
          have ha : (⟨(a + b) * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
              LeftIdem (PAlg k W) (pVert i)) =
              ⟨a * pVert i, by rw [mul_assoc, pVert_idem]⟩ +
              ⟨b * pVert i, by rw [mul_assoc, pVert_idem]⟩ := LeftIdem.ext (add_mul a b _)
          rw [ha, map_add, add_mul, add_smul, hred_add]
          convert add_mem h₁ h₂ using 1; abel)
        fun ⟨pu, w, pp⟩ c => by
          by_cases hpu : i = pu
          · subst hpu
            have hm : pSingle (k := k) ⟨i, w, pp⟩ c * pVert i =
                algebraMap k (PAlg k W) c * pSingle ⟨i, w, pp⟩ 1 := by
              rw [← Algebra.smul_def, smul_pSingle, mul_one]
              change palgMul _ _ = _; rw [palgMul_pVert_right]; simp
            have hle : (⟨pSingle ⟨i, w, pp⟩ c * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
                LeftIdem (PAlg k W) (pVert i)) =
                algebraMap k (PAlg k W) c •
                  ⟨pSingle ⟨i, w, pp⟩ 1, by
                    change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩ := LeftIdem.ext hm
            rw [hle, (piSingleLeftIdem _ _).map_smul, hm, mul_smul]
            have halg : algebraMap k (PAlg k W) c • (pSingle (k := k) ⟨i, w, pp⟩ 1 • δ ⟨i, π⟩) = c • (pSingle (k := k) ⟨i, w, pp⟩ 1 • δ ⟨i, π⟩) := algebraMap_smul (PAlg k W) c _
            rw [halg, hred_smul, ← smul_sub]
            exact Submodule.smul_mem _ _ (hstep pp.length i w pp π rfl)
          · have hm : pSingle (k := k) ⟨pu, w, pp⟩ c * pVert i = 0 := by
              change palgMul _ _ = _; rw [palgMul_pVert_right]; simp [hpu]
            have hle : (⟨pSingle ⟨pu, w, pp⟩ c * pVert i, by rw [mul_assoc, pVert_idem]⟩ :
                LeftIdem (PAlg k W) (pVert i)) = 0 := LeftIdem.ext hm
            have h0 : red 0 = 0 := by ext s; exact LeftIdem.ext (zero_smul k _)
            rw [hle, hm, map_zero, zero_smul, h0, sub_self]; exact zero_mem _
    have hu_sum : u = ∑ s : InjIdx W q,
        piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s (u s) := by
      ext s₀; rw [Finset.sum_apply, Finset.sum_eq_single s₀]; · simp
      · intro s _ h; exact piSingleLeftIdem_of_ne _ _ h.symm
      · simp
    have hred_sum : ∀ (S : Finset (InjIdx W q)) (F : InjIdx W q → InjQ k W q),
        red (∑ s ∈ S, F s) = ∑ s ∈ S, red (F s) := fun S F => by
      induction S using Finset.induction_on with
      | empty => ext s; exact LeftIdem.ext (zero_smul k _)
      | @insert s S hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, hred_add, ih]
    have hmem : u - red (eps u) ∈ LinearMap.range del := by
      change u - red (∑ s, (u s).1 • δ s) ∈ _
      have hsplit : u - red (∑ s : InjIdx W q, (u s).1 • δ s) = ∑ s : InjIdx W q, (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s (u s) - red ((u s).1 • δ s)) := by rw [Finset.sum_sub_distrib, ← hu_sum, ← hred_sum]
      rw [hsplit]
      exact Submodule.sum_mem _ fun s _ => hmod_s s (u s)
    rw [LinearMap.mem_ker.mp hu] at hmem
    have h0 : red 0 = 0 := by ext s; exact LeftIdem.ext (zero_smul k _)
    rwa [h0, sub_zero] at hmem
  have hdel_inj : Function.Injective del := by
    -- Exact k-dimension equality or maximal-path-length argument:
    intro y₁ y₂ hy
    suffices ∀ y : Q1, del y = 0 → y = 0 from
      sub_eq_zero.mp (this (y₁ - y₂) (by rw [map_sub, hy, sub_self]))
    intro y hy0
    by_contra hne
    let hasLen : ℕ → Prop := fun n =>
      ∃ (t : S1) (p : QPath W), p.path.length = n ∧ ((y t).1 : QPath W →₀ k) p ≠ 0
    have hex : ∃ n, hasLen n := by
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
      have ⟨p, hp⟩ : ∃ p, ((y t).1 : QPath W →₀ k) p ≠ 0 := by
        by_contra hall; push Not at hall; exact ht (LeftIdem.ext (palg_ext hall))
      exact ⟨p.path.length, t, p, rfl, hp⟩
    have hbdd : ∀ n, hasLen n → n < Fintype.card W := by
      rintro n ⟨_, p, rfl, _⟩; exact path_length_lt_card hAcyc p.path
    classical
    let S := (Finset.range (Fintype.card W)).filter hasLen
    have hS : S.Nonempty := by
      obtain ⟨n, hn⟩ := hex
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd n hn), hn⟩⟩
    obtain ⟨⟨⟨u₀, v₀, a₀⟩, σ₀⟩, ⟨pu, w, pp⟩, hlen0, hcoeff⟩ :=
      (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hmax : ∀ m, hasLen m → m ≤ pp.length := fun m hm =>
      hlen0 ▸ Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd m hm), hm⟩)
    have hpu : pu = v₀ := by
      by_contra hne'; apply hcoeff; rw [← (y ⟨⟨u₀, v₀, a₀⟩, σ₀⟩).2]
      exact palg_ind (motive := fun x : PAlg k W => ((x * pVert (k := k) v₀ : PAlg k W)) ⟨pu, w, pp⟩ = 0)
        (by rw [zero_mul]; rfl)
        (fun a b h₁ h₂ => by rw [add_mul, palg_add_apply, h₁, h₂, add_zero])
        (fun qp c => by
          change (palgMul (pSingle (k := k) qp c) (pVert (k := k) v₀)) ⟨pu, w, pp⟩ = 0
          rw [palgMul_pVert_right]
          by_cases hq : v₀ = qp.src
          · rw [if_pos hq]; exact Finsupp.single_eq_of_ne (fun h => hne' (by subst h; exact hq.symm))
          · rw [if_neg hq]; rfl) _
    subst hpu
    let q₀ : QPath W := ⟨u₀, w, (Quiver.Path.nil.cons a₀).comp pp⟩
    have hq0_zero : ∀ t : S1, ((y t).1) q₀ = 0 := fun t => by
      by_contra hnz
      have := hmax q₀.path.length ⟨t, q₀, rfl, hnz⟩
      simp [q₀, Quiver.Path.length_comp] at this
    have hpos_zero : ∀ t : S1, (((y t).1 • delPos t ⟨u₀, σ₀⟩).1) q₀ = 0 :=
      fun ⟨a, σ⟩ => by
        simp only [delPos]
        cases pathUncons σ with
        | inl _ => change ((_ * 0 : PAlg k W)) q₀ = 0; rw [mul_zero]; rfl
        | inr tr =>
          rcases tr with ⟨v', a', π'⟩; dsimp only
          by_cases h : v' = a.tgt ∧ HEq a' a.arr
          · rw [dif_pos h];
            by_cases hs : (⟨u₀, σ₀⟩ : InjIdx W q) = ⟨a.tgt, h.1 ▸ π'⟩
            · have hs' : (⟨a.tgt, h.1 ▸ π'⟩ : InjIdx W q) = ⟨u₀, σ₀⟩ := hs.symm
              have hval : (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨a.tgt, h.1 ▸ π'⟩ ⟨pVert a.tgt, pVert_idem _⟩ ⟨u₀, σ₀⟩).1 = pVert (k := k) a.tgt := by
                cases hs'; rw [piSingleLeftIdem_same]
              rw [LeftIdem.smul_val, hval, (y ⟨a, σ⟩).2]; exact hq0_zero ⟨a, σ⟩
            · rw [piSingleLeftIdem_of_ne _ _ hs]; change ((_ * 0 : PAlg k W)) q₀ = 0
              rw [mul_zero]; rfl
          · rw [dif_neg h]; change ((_ * 0 : PAlg k W)) q₀ = 0; rw [mul_zero]; rfl
    have harr_coeff : ∀ (v : W) (a : u₀ ⟶ v) (x : PAlg k W),
        ((x * pArr a : PAlg k W)) q₀ =
          if hv : v = pu ∧ HEq a a₀ then (x) ⟨v, w, hv.1.symm ▸ pp⟩ else 0 :=
      fun v a => palg_ind (by rw [zero_mul]; split_ifs <;> rfl)
        (fun x₁ x₂ h₁ h₂ => by rw [add_mul, palg_add_apply, h₁, h₂]; split_ifs <;> simp)
        fun ⟨ru, rw', rp⟩ c => by
          change (palgMul (pSingle ⟨ru, rw', rp⟩ c) (pArr a)) q₀ = _
          rw [pArr, palgMul_single_single, mul_one]
          by_cases hvr : v = ru
          · subst hvr; simp only [qpathMul, dite_true, smul_pSingle, mul_one]
            change Finsupp.single (⟨u₀, rw', (Quiver.Path.nil.cons a).comp rp⟩ : QPath W) c q₀ = _
            by_cases heq : (⟨u₀, rw', (Quiver.Path.nil.cons a).comp rp⟩ : QPath W) = q₀
            · rw [← heq, Finsupp.single_eq_same]
              have hw' : rw' = w := congrArg QPath.tgt heq; subst hw'
              have hpeq : (Quiver.Path.nil.cons a).comp rp = (Quiver.Path.nil.cons a₀).comp pp := by
                injection heq with _ _ hh
              have hun := congrArg pathUncons hpeq
              rw [pathUncons_cons_comp, pathUncons_cons_comp] at hun
              have hvp : v = pu := by injection hun with h1; injection h1 with h2
              subst hvp
              have haa : a = a₀ := by injection hun with h1; injection h1 with _ h3; injection h3 with h4
              have hpp : rp = pp := by injection hun with h1; injection h1 with _ h3; injection h3 with _ h5
              subst haa; subst hpp
              rw [dif_pos ⟨rfl, HEq.rfl⟩]; exact Finsupp.single_eq_same.symm
            · rw [Finsupp.single_eq_of_ne (Ne.symm heq)]
              by_cases hv : v = pu ∧ HEq a a₀
              · rcases hv with ⟨rfl, haa⟩; cases eq_of_heq haa
                simp only [and_self, heq_eq_eq, dite_true]
                exact (Finsupp.single_eq_of_ne (fun h2 => heq (by cases h2; rfl))).symm
              · rw [dif_neg hv]
          · simp only [qpathMul, hvr, dite_false, smul_zero]
            by_cases hv : v = pu ∧ HEq a a₀
            · rcases hv with ⟨rfl, haa⟩; cases eq_of_heq haa
              simp only [and_self, heq_eq_eq, dite_true]
              exact (Finsupp.single_eq_of_ne (fun h2 => hvr (by cases h2; rfl))).symm
            · rw [dif_neg hv]; rfl
    have hev : ((del y ⟨u₀, σ₀⟩).1) q₀ = 0 := by rw [hy0]; rfl
    have hsum_v : ∀ (T : Finset S1) (F : S1 → LeftIdem (PAlg k W) (pVert u₀)),
        (∑ t ∈ T, F t).1 = ∑ t ∈ T, (F t).1 := fun T F => by
      induction T using Finset.induction_on with
      | empty => rfl
      | @insert t T ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, ← ih]; rfl
    have hdel_ev : (del y ⟨u₀, σ₀⟩).1 q₀ = ∑ t : S1, ((y t).1 • delGen t ⟨u₀, σ₀⟩).1 q₀ := by
      have hd1 : del y ⟨u₀, σ₀⟩ = ∑ t : S1, (y t).1 • (delGen t ⟨u₀, σ₀⟩) := Finset.sum_apply _ _ _
      rw [hd1, LeftIdem.sum_val, palg_sum_apply]
    rw [hdel_ev] at hev
    rw [Finset.sum_eq_single ⟨⟨u₀, pu, a₀⟩, σ₀⟩] at hev
    · dsimp only [delGen] at hev; rw [Pi.sub_apply, smul_sub, LeftIdem.sub_val, palg_sub_apply, hpos_zero, zero_sub, neg_eq_zero, piSingleLeftIdem_same] at hev
      rw [LeftIdem.smul_val] at hev
      rw [harr_coeff, dif_pos ⟨rfl, HEq.rfl⟩] at hev
      exact hcoeff hev
    · rintro ⟨⟨u, v, a⟩, σ⟩ _ hne
      dsimp only [delGen]; rw [Pi.sub_apply, smul_sub, LeftIdem.sub_val, palg_sub_apply, hpos_zero, zero_sub, neg_eq_zero]

      by_cases hs : (⟨u₀, σ₀⟩ : InjIdx W q) = ⟨u, σ⟩
      · cases hs; rw [piSingleLeftIdem_same]
        change (((y ⟨⟨u₀, v, a⟩, σ₀⟩).1 * pArr a : PAlg k W)) q₀ = 0
        rw [harr_coeff, dif_neg]
        rintro ⟨rfl, haa⟩; cases eq_of_heq haa; exact hne rfl
      · rw [piSingleLeftIdem_of_ne _ _ hs]; change ((_ * 0 : PAlg k W)) q₀ = 0
        rw [mul_zero]; rfl
    · simp
  -- Pair barDualQR with Hom_{PAlg k W}(del, LeftIdem (pVert r'))!
  let toHom0 : ∀ r' : W, (Idx0qr W q r' → k) →
      (Q0 →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r')) := fun r' g =>
    { toFun := fun u => ⟨∑ s : InjIdx W q, (u s).1 *
          (∑ p : Quiver.Path r' s.1, pSingle ⟨r', s.1, p⟩ (g ⟨s.1, p, s.2⟩)), by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩
      map_add' := fun u₁ u₂ => LeftIdem.ext (by
        rw [LeftIdem.add_val]; dsimp only; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => add_mul (u₁ s).1 (u₂ s).1 _)
      map_smul' := fun x u => LeftIdem.ext (by
        rw [LeftIdem.smul_val]; dsimp only; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => mul_assoc x (u s).1 _) }
  let fromHom0 : ∀ r' : W, (Q0 →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r')) →
      (Idx0qr W q r' → k) := fun r' ψ s =>
    ((ψ (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨s.i, s.π⟩
      ⟨pVert s.i, pVert_idem s.i⟩)).1 : QPath W →₀ k) ⟨r', s.i, s.p⟩
  let toHom1 : ∀ r' : W, (Idx1qr W q r' → k) →
      (Q1 →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r')) := fun r' h =>
    { toFun := fun y => ⟨∑ t : S1, (y t).1 *
          (∑ p : Quiver.Path r' t.1.tgt, pSingle ⟨r', t.1.tgt, p⟩
            (h ⟨t.1.src, t.1.tgt, t.1.arr, p, t.2⟩)), by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        change palgMul _ _ = _; rw [palgMul_pVert_right]; simp⟩
      map_add' := fun y₁ y₂ => LeftIdem.ext (by
        rw [LeftIdem.add_val]; dsimp only; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => add_mul (y₁ t).1 (y₂ t).1 _)
      map_smul' := fun x y => LeftIdem.ext (by
        rw [LeftIdem.smul_val]; dsimp only; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => mul_assoc x (y t).1 _) }
  let fromHom1 : ∀ r' : W, (Q1 →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r')) →
      (Idx1qr W q r' → k) := fun r' ψ t =>
    ((ψ (piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt) ⟨⟨t.u, t.v, t.a⟩, t.π⟩
      ⟨pVert t.v, pVert_idem t.v⟩)).1 : QPath W →₀ k) ⟨r', t.v, t.p⟩
  -- Key transpose formula: fromHom1 r' ((toHom0 r' g).comp del) = dual(barDualQR q r') g!
  let transQR : ∀ r' : W, (Idx0qr W q r' → k) → (Idx1qr W q r' → k) := fun r' g t =>
    fromHom1 r' ((toHom0 r' g).comp del) t
  have hpair : ∀ (r' : W) (f : Idx1qr W q r' → k) (g : Idx0qr W q r' → k),
      let := idx0qrFintype hAcyc q r'
      let := idx1qrFintype hAcyc q r'
      (∑ s : Idx0qr W q r', barDualQR q r' f s * g s) =
        ∑ t : Idx1qr W q r', f t * transQR r' g t := fun r' f g => by
    let := idx0qrFintype hAcyc q r'
    let := idx1qrFintype hAcyc q r'
    -- Compute transQR r' g t explicitly!
    have hto0_s : ∀ (s : InjIdx W q) (z : LeftIdem (PAlg k W) (pVert s.1)),
        (toHom0 r' g (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s z)).1 =
          z.1 * ∑ p : Quiver.Path r' s.1, pSingle ⟨r', s.1, p⟩ (g ⟨s.1, p, s.2⟩) := fun s z => by
      simp only [toHom0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, zero_mul]
      · simp
    classical
    have htr : ∀ t : Idx1qr W q r', transQR r' g t =
        (match pathUncons t.π with
         | Sum.inl _ => 0
         | Sum.inr ⟨v', a', π'⟩ =>
           if h : v' = t.v ∧ HEq a' t.a then g ⟨t.v, t.p, h.1 ▸ π'⟩ else 0) -
        (match t.p with
         | .nil => 0
         | @Quiver.Path.cons _ _ _ u' _ p₀ a' =>
           if h : u' = t.u ∧ HEq a' t.a then g ⟨t.u, h.1 ▸ p₀, t.π⟩ else 0) := by
      rintro ⟨tu, tv, ta, tp, tπ⟩
      have hdel_s : del (piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
          ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩) =
          pVert (k := k) tv • delGen ⟨⟨tu, tv, ta⟩, tπ⟩ := by
        simp only [del, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single ⟨⟨tu, tv, ta⟩, tπ⟩]
        · simp
        · intro t _ ht; rw [piSingleLeftIdem_of_ne _ _ ht, LeftIdem.zero_val, zero_smul]
        · simp
      dsimp only [transQR, fromHom1, LinearMap.comp_apply, delGen]
      rw [hdel_s, map_smul, map_sub, LeftIdem.smul_val, LeftIdem.sub_val,
        mul_sub, palg_sub_apply]
      congr 1
      · simp only [delPos]
        cases pathUncons tπ with
        | inl _ => rw [map_zero, LeftIdem.zero_val, mul_zero]; rfl
        | inr tr =>
          rcases tr with ⟨v', a', π'⟩; dsimp only
          by_cases h : v' = tv ∧ HEq a' ta
          · rw [dif_pos h, dif_pos h, hto0_s]
            rw [← mul_assoc, pVert_idem, Finset.mul_sum, palg_sum_apply]
            rw [Finset.sum_eq_single tp]
            · have : pVert (k := k) tv * pSingle ⟨r', tv, tp⟩ (g ⟨tv, tp, h.1 ▸ π'⟩) =
                  pSingle ⟨r', tv, tp⟩ (g ⟨tv, tp, h.1 ▸ π'⟩) := by
                change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
              rw [this]; exact Finsupp.single_eq_same
            · intro p _ hne
              have : pVert (k := k) tv * pSingle ⟨r', tv, p⟩ (g ⟨tv, p, h.1 ▸ π'⟩) =
                  pSingle ⟨r', tv, p⟩ (g ⟨tv, p, h.1 ▸ π'⟩) := by
                change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
              rw [this]; exact Finsupp.single_eq_of_ne (fun h2 => hne (by cases h2; rfl))
            · simp
          · rw [dif_neg h, dif_neg h, map_zero, LeftIdem.zero_val, mul_zero]; rfl
      · rw [hto0_s, ← mul_assoc, pVert_mul_pArr, Finset.mul_sum, palg_sum_apply]
        have hmul_a : ∀ (p₀ : Quiver.Path r' tu) (c : k),
            pArr (k := k) ta * pSingle ⟨r', tu, p₀⟩ c = pSingle ⟨r', tv, p₀.cons ta⟩ c :=
          fun p₀ c => by
            change palgMul _ _ = _; rw [pArr, palgMul_single_single, one_mul]
            simp [qpathMul, smul_pSingle]
        simp_rw [hmul_a]
        cases tp with
        | nil =>
          refine Finset.sum_eq_zero fun p₀ _ => Finsupp.single_eq_of_ne fun h2 => ?_
          cases h2
        | @cons u' _ p₀ a' =>
          dsimp only
          by_cases h : u' = tu ∧ HEq a' ta
          · rcases h with ⟨rfl, haa⟩; cases eq_of_heq haa
            simp only [and_self, heq_eq_eq, dite_true]
            rw [Finset.sum_eq_single p₀]
            · exact Finsupp.single_eq_same
            · intro p' _ hne
              refine Finsupp.single_eq_of_ne fun h2 => hne ?_
              have hpeq : p'.cons a' = p₀.cons a' := by cases h2; rfl
              cases hpeq; rfl
            · simp
          · rw [dif_neg h]
            refine Finset.sum_eq_zero fun p' _ => Finsupp.single_eq_of_ne fun h2 => h ?_
            have hpair' : (⟨tu, p'⟩ : Σ x : W, Quiver.Path r' x) = ⟨u', p₀⟩ := by
              have hpeq : p'.cons ta = p₀.cons a' := by cases h2; rfl
              exact congrArg (fun q : Quiver.Path r' tv =>
                match q with
                | .nil => (⟨r', .nil⟩ : Σ x : W, Quiver.Path r' x)
                | @Quiver.Path.cons _ _ _ x _ p'' _ => (⟨x, p''⟩ : Σ x : W, Quiver.Path r' x)) hpeq
            have htu : u' = tu := (congrArg Sigma.fst hpair').symm
            subst htu
            have hpp : p' = p₀ := by cases hpair'; rfl
            subst hpp
            have hpeq : p'.cons ta = p'.cons a' := by cases h2; rfl
            have haa : a' = ta := by cases hpeq; rfl
            exact ⟨rfl, heq_of_eq haa⟩
    exact (barDualQR_dual_pair hAcyc q r' f g).trans
      (Finset.sum_congr rfl fun ⟨tu, tv, ta, tp, tπ⟩ _ => by rw [htr ⟨tu, tv, ta, tp, tπ⟩])
  have hfrom0_to0 : ∀ (r' : W) (g : Idx0qr W q r' → k), fromHom0 r' (toHom0 r' g) = g :=
    fun r' g => funext fun ⟨si, sp, sπ⟩ => by
      simp only [fromHom0, toHom0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨si, sπ⟩]
      · rw [piSingleLeftIdem_same, Finset.mul_sum, palg_sum_apply]
        rw [Finset.sum_eq_single sp]
        · have : pVert (k := k) si * pSingle ⟨r', si, sp⟩ (g ⟨si, sp, sπ⟩) =
              pSingle ⟨r', si, sp⟩ (g ⟨si, sp, sπ⟩) := by
            change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
          rw [this]; exact Finsupp.single_eq_same
        · intro p _ hne
          have : pVert (k := k) si * pSingle ⟨r', si, p⟩ (g ⟨si, p, sπ⟩) =
              pSingle ⟨r', si, p⟩ (g ⟨si, p, sπ⟩) := by
            change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
          rw [this]; exact Finsupp.single_eq_of_ne (fun h2 => hne (by cases h2; rfl))
        · simp
      · intro s' _ hne
        rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, zero_mul]
      · simp
  have hto1_comp : ∀ (r' : W) (ψ : Q0 →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r')),
      toHom0 r' (fromHom0 r' ψ) = ψ := fun r' ψ => by
    refine LinearMap.ext fun u => ?_
    have hu : u = ∑ s : InjIdx W q,
        (u s).1 • piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) s
          ⟨pVert s.1, pVert_idem s.1⟩ := by
      ext s₀
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single s₀]
      · rw [piSingleLeftIdem_same]; exact LeftIdem.ext (u s₀).2.symm
      · intro s _ hne; rw [piSingleLeftIdem_of_ne _ _ hne.symm, smul_zero]
      · simp
    apply LeftIdem.ext
    conv_rhs => rw [hu]
    rw [map_sum, LeftIdem.sum_val]
    simp only [map_smul, LeftIdem.smul_val, toHom0, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun ⟨si, sπ⟩ _ => ?_
    congr 1
    set z := ψ (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨si, sπ⟩
      ⟨pVert si, pVert_idem si⟩)
    have hzl : pVert (k := k) si * z.1 = z.1 := by
      have h1 : pVert (k := k) si • piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1)
          ⟨si, sπ⟩ ⟨pVert si, pVert_idem si⟩ =
          piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1)
            ⟨si, sπ⟩ ⟨pVert si, pVert_idem si⟩ := by
        rw [← (piSingleLeftIdem _ _).map_smul]; congr 1; exact LeftIdem.ext (pVert_idem si)
      have h2 : (ψ (pVert (k := k) si •
          piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨si, sπ⟩
            ⟨pVert si, pVert_idem si⟩)).1 = pVert si * z.1 :=
        congrArg LeftIdem.val (ψ.map_smul (pVert si)
          (piSingleLeftIdem (fun s : InjIdx W q => pVert (k := k) s.1) ⟨si, sπ⟩
            ⟨pVert si, pVert_idem si⟩))
      rw [h1] at h2; exact h2.symm
    have hzr : z.1 * pVert (k := k) r' = z.1 := z.2
    have hzz : pVert (k := k) si * (z.1 * pVert r') =
        ∑ p : Quiver.Path r' si,
          pSingle ⟨r', si, p⟩ ((pVert (k := k) si * (z.1 * pVert r') : QPath W →₀ k) ⟨r', si, p⟩) :=
      pVert_sandwich_expand hAcyc r' si z.1
    rw [hzr, hzl] at hzz
    exact (Finset.sum_congr rfl fun p _ => congrArg (pSingle ⟨r', si, p⟩)
      (congrArg (fun w : PAlg k W => (w : QPath W →₀ k) ⟨r', si, p⟩) hzl.symm)).trans hzz.symm
  have hfrom1_to1 : ∀ (r' : W) (h : Idx1qr W q r' → k), fromHom1 r' (toHom1 r' h) = h :=
    fun r' h => funext fun ⟨tu, tv, ta, tp, tπ⟩ => by
      simp only [fromHom1, toHom1, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨⟨tu, tv, ta⟩, tπ⟩]
      · rw [piSingleLeftIdem_same, Finset.mul_sum, palg_sum_apply]
        rw [Finset.sum_eq_single tp]
        · have : pVert (k := k) tv * pSingle ⟨r', tv, tp⟩ (h ⟨tu, tv, ta, tp, tπ⟩) =
              pSingle ⟨r', tv, tp⟩ (h ⟨tu, tv, ta, tp, tπ⟩) := by
            change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
          rw [this]; exact Finsupp.single_eq_same
        · intro p _ hne
          have : pVert (k := k) tv * pSingle ⟨r', tv, p⟩ (h ⟨tu, tv, ta, p, tπ⟩) =
              pSingle ⟨r', tv, p⟩ (h ⟨tu, tv, ta, p, tπ⟩) := by
            change palgMul _ _ = _; rw [palgMul_pVert_left]; simp
          rw [this]; exact Finsupp.single_eq_of_ne (fun h2 => hne (by cases h2; rfl))
        · simp
      · intro t' _ hne
        rw [piSingleLeftIdem_of_ne _ _ hne, LeftIdem.zero_val, zero_mul]
      · simp
  -- Prove surjectivity of barDualQR q r by contradiction!
  let := idx0qrFintype hAcyc q r
  let := idx1qrFintype hAcyc q r
  let := Classical.decEq (Idx0qr W q r)
  let := Classical.decEq (Idx1qr W q r)
  by_contra hnot_surj
  have hlt : LinearMap.range (barDualQR (k := k) q r) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop => hnot_surj (LinearMap.range_eq_top.mp htop)
  -- Pick a nonzero linear functional λ : (Idx0qr W q r → k) →ₗ[k] k vanishing on range (barDualQR q r):
  have hquot_nt : Nontrivial ((Idx0qr W q r → k) ⧸ LinearMap.range (barDualQR (k := k) q r)) :=
    Submodule.Quotient.nontrivial_iff.mpr hlt.ne
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : (Idx0qr W q r → k) ⧸ LinearMap.range (barDualQR (k := k) q r))
  obtain ⟨lam, hlam⟩ :
      ∃ lam : ((Idx0qr W q r → k) ⧸ LinearMap.range (barDualQR (k := k) q r)) →ₗ[k] k,
        lam z₀ ≠ 0 := by
    let b := Module.Basis.ofVectorSpace k
      ((Idx0qr W q r → k) ⧸ LinearMap.range (barDualQR (k := k) q r))
    have hne : b.repr z₀ ≠ 0 := fun h => hz₀ (b.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    exact ⟨b.coord i, hi⟩
  let g : Idx0qr W q r → k := fun s => lam (Submodule.Quotient.mk (Pi.single s 1))
  have hpi_exp : ∀ v : Idx0qr W q r → k, v = ∑ s : Idx0qr W q r, v s • Pi.single s (1 : k) :=
    fun v => funext fun s₀ => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hne; rw [Pi.single_eq_of_ne hne.symm, mul_zero]
      · simp
  have hg_ne : g ≠ 0 := by
    intro hg0; apply hlam
    induction z₀ using Quotient.inductionOn' with | h v =>
    rw [hpi_exp v]; change lam ((Submodule.mkQ _) (∑ s, _)) = 0; rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, map_smul]
    change v s • g s = 0
    rw [hg0, Pi.zero_apply, smul_zero]
  have hg_orth : ∀ f : Idx1qr W q r → k, ∑ s : Idx0qr W q r, barDualQR q r f s * g s = 0 :=
    fun f => by
      have : ∑ s : Idx0qr W q r, barDualQR q r f s * g s =
          lam (Submodule.Quotient.mk (barDualQR q r f)) := by
        conv_rhs => rw [hpi_exp (barDualQR q r f)]
        change _ = lam ((Submodule.mkQ _) (∑ s, _)); rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]; rfl
      have h0q : Submodule.Quotient.mk (p := LinearMap.range (barDualQR (k := k) q r))
          (barDualQR q r f) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ f)
      rw [this, h0q, map_zero]
  have htrans0 : transQR r g = 0 := by
    ext t
    have := hg_orth (Pi.single t 1)
    rw [hpair, Finset.sum_eq_single t] at this
    · simpa using this
    · intro t' _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  -- Hence (toHom0 r g).comp del = 0!
  have hcomp_g0 : (toHom0 r g).comp del = 0 := by
    refine LinearMap.ext fun y => ?_
    have hy : y = ∑ t : S1, (y t).1 •
        piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt) t ⟨pVert t.1.tgt, pVert_idem _⟩ := by
      ext t₀
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single t₀]
      · rw [piSingleLeftIdem_same]; exact LeftIdem.ext (y t₀).2.symm
      · intro t _ hne; rw [piSingleLeftIdem_of_ne _ _ hne.symm, smul_zero]
      · simp
    rw [hy, map_sum]
    refine Finset.sum_eq_zero fun ⟨⟨tu, tv, ta⟩, tπ⟩ _ => ?_
    rw [map_smul]
    suffices (toHom0 r g).comp del (piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
        ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩) = 0 by rw [this, smul_zero]
    set w := (toHom0 r g).comp del (piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
      ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩)
    apply LeftIdem.ext
    have hwl : pVert (k := k) tv * w.1 = w.1 := by
      have h1 : pVert (k := k) tv • piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
          ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩ =
          piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
            ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩ := by
        rw [← (piSingleLeftIdem _ _).map_smul]; congr 1; exact LeftIdem.ext (pVert_idem tv)
      have := congrArg LeftIdem.val (((toHom0 r g).comp del).map_smul (pVert tv)
        (piSingleLeftIdem (fun t : S1 => pVert (k := k) t.1.tgt)
          ⟨⟨tu, tv, ta⟩, tπ⟩ ⟨pVert tv, pVert_idem tv⟩))
      rw [h1] at this; exact this.symm
    apply Finsupp.ext; rintro ⟨pu, pv, pp⟩
    by_cases h1 : r = pu
    · subst h1
      by_cases h2 : pv = tv
      · subst h2
        exact congrFun htrans0 ⟨tu, pv, ta, pp, tπ⟩
      · change w.1 ⟨r, pv, pp⟩ = 0; rw [← hwl]
        exact palg_ind (motive := fun x => (pVert (k := k) tv * x) ⟨r, pv, pp⟩ = 0)
          (by rw [mul_zero]; rfl)
          (fun a b ha hb => by rw [mul_add, palg_add_apply, ha, hb, add_zero])
          (fun qp c => by
            change (palgMul (pVert tv) (pSingle qp c) : QPath W →₀ k) ⟨r, pv, pp⟩ = 0
            rw [palgMul_pVert_left]
            by_cases hq : qp.tgt = tv
            · rw [if_pos hq]; exact Finsupp.single_eq_of_ne (fun h3 => h2 (by subst h3; exact hq))
            · rw [if_neg hq]; rfl) w.1
    · change w.1 ⟨pu, pv, pp⟩ = 0; rw [← w.2]
      exact palg_ind (motive := fun x => (x * pVert (k := k) r) ⟨pu, pv, pp⟩ = 0)
        (by rw [zero_mul]; rfl)
        (fun a b ha hb => by rw [add_mul, palg_add_apply, ha, hb, add_zero])
        (fun qp c => by
          change (palgMul (pSingle qp c) (pVert r) : QPath W →₀ k) ⟨pu, pv, pp⟩ = 0
          rw [palgMul_pVert_right]
          by_cases hq : r = qp.src
          · rw [if_pos hq]; exact Finsupp.single_eq_of_ne (fun h3 => h1 (by subst h3; exact hq))
          · rw [if_neg hq]; rfl) w.1
  -- Descend toHom0 r g across surjective eps (since ker eps ≤ range del ≤ ker (toHom0 r g))!
  let sec0 : InjQ k W q → Q0 := fun h s =>
    ⟨h s • pVert s.1, by rw [smul_mul_assoc, pVert_idem]⟩
  have heps_sec0 : ∀ h, eps (sec0 h) = h := fun h => by
    ext s₀
    simp only [eps, sec0, LinearMap.coe_mk, AddHom.coe_mk, smul_assoc, hδ_vert, Finset.sum_apply,
      Pi.smul_apply, δ, smul_eq_mul]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hne; rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · simp
  have hvan_ker : ∀ u : Q0, eps u = 0 → toHom0 r g u = 0 := fun u hu => by
    obtain ⟨y, rfl⟩ := hker_le hu
    exact congrArg (fun φ : Q1 →ₗ[PAlg k W] _ => φ y) hcomp_g0
  let φ : InjQ k W q →ₗ[PAlg k W] LeftIdem (PAlg k W) (pVert (k := k) r) :=
    { toFun := fun h => toHom0 r g (sec0 h)
      map_add' := fun h₁ h₂ => by
        rw [← map_add]; apply sub_eq_zero.mp; rw [← map_sub]
        exact hvan_ker _ (by rw [map_sub, map_add, heps_sec0, heps_sec0, heps_sec0, sub_self])
      map_smul' := fun x h => by
        change toHom0 r g (sec0 (x • h)) = x • toHom0 r g (sec0 h)
        rw [← map_smul]
        apply sub_eq_zero.mp; rw [← map_sub]
        exact hvan_ker _ (by rw [map_sub, map_smul, heps_sec0, heps_sec0, sub_self]) }
  have hφ_eps : ∀ u, φ (eps u) = toHom0 r g u := fun u =>
    sub_eq_zero.mp (by
      change toHom0 r g (sec0 (eps u)) - toHom0 r g u = 0
      rw [← map_sub]; exact hvan_ker _ (by rw [map_sub, heps_sec0, sub_self]))
  have hφ_ne : φ ≠ 0 := fun h0 => hg_ne (by
    rw [← hfrom0_to0 r g]
    have : toHom0 r g = 0 := LinearMap.ext fun u => by rw [← hφ_eps, h0]; rfl
    rw [this]; rfl)
  -- range φ ⊆ LeftIdem (pVert r) is projective by palg_submodule_projective!
  have : Module.Finite k (LeftIdem (PAlg k W) (pVert (k := k) r)) := leftIdem_finite_k hAcyc r
  have : Module.Projective (PAlg k W) (LeftIdem (PAlg k W) (pVert (k := k) r)) :=
    leftIdem_projective (pVert_idem r)
  have : Module.Projective (PAlg k W) (LinearMap.range φ) :=
    palg_submodule_projective hAcyc (LinearMap.range φ)
  obtain ⟨ret, hret_del⟩ := ses_retract_of_scalar_end (k := k) del eps hdel_inj heps_surj hcomp0
    hker_le (end_injQ_scalar hAcyc q) φ hφ_ne
  -- Contradict hnz!
  obtain ⟨r₀, f₀, hf₀, hf₀_ne⟩ := hnz
  let := idx0qrFintype hAcyc q r₀
  let := idx1qrFintype hAcyc q r₀
  let : DecidableEq (Idx1qr W q r₀) := fun a b => Classical.propDecidable (a = b)
  apply hf₀_ne; ext t₀
  let g₀ : Idx0qr W q r₀ → k := fromHom0 r₀ ((toHom1 r₀ (Pi.single t₀ 1)).comp ret)
  have htr_g0 : transQR r₀ g₀ = Pi.single t₀ 1 := by
    funext t
    change fromHom1 r₀ ((toHom0 r₀ g₀).comp del) t = _
    rw [hto1_comp r₀, LinearMap.comp_assoc, hret_del, LinearMap.comp_id, hfrom1_to1]
  have hp := hpair r₀ f₀ g₀
  rw [hf₀, htr_g0] at hp
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hp
  rw [Finset.sum_eq_single t₀] at hp
  · simpa using hp.symm
  · intro t _ hne; simp [Pi.single_eq_of_ne hne]
  · simp

/-! ### Opposite quiver duality `BarTau k W ≃+ BarTau k (QOpp W)` -/

structure QOpp (W : Type) : Type where
  unop : W

abbrev QOpp.op {W : Type} (v : W) : QOpp W := ⟨v⟩

structure QOppHom {W : Type} [Quiver.{0, 0} W] (u v : QOpp W) : Type where
  unopHom : v.unop ⟶ u.unop

abbrev QOppHom.op {W : Type} [Quiver.{0, 0} W] {u v : W} (a : u ⟶ v) :
    QOppHom (QOpp.op v) (QOpp.op u) := ⟨a⟩

instance qoppQuiver (W : Type) [Quiver.{0, 0} W] : Quiver.{0, 0} (QOpp W) where
  Hom := QOppHom

def qoppHomEquiv {W : Type} [Quiver.{0, 0} W] {X Y : QOpp W} :
    (Y.unop ⟶ X.unop) ≃ (X ⟶ Y) where
  toFun a := ⟨a⟩
  invFun := QOppHom.unopHom
  left_inv _ := rfl
  right_inv := fun ⟨_⟩ => rfl

@[simp] lemma qoppHomEquiv_apply {W : Type} [Quiver.{0, 0} W] {X Y : QOpp W}
    (a : Y.unop ⟶ X.unop) : qoppHomEquiv a = (⟨a⟩ : X ⟶ Y) := rfl
@[simp] lemma qoppHomEquiv_symm_apply {W : Type} [Quiver.{0, 0} W] {X Y : QOpp W}
    (a : X ⟶ Y) : qoppHomEquiv.symm a = QOppHom.unopHom a := rfl

instance qoppHomFintype {W : Type} [Quiver.{0, 0} W] [∀ a b : W, Fintype (a ⟶ b)]
    (u v : QOpp W) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv (v.unop ⟶ u.unop) qoppHomEquiv

instance qoppHomDecEq {W : Type} [Quiver.{0, 0} W] [∀ a b : W, DecidableEq (a ⟶ b)]
    (u v : QOpp W) : DecidableEq (u ⟶ v) := fun a b =>
  decidable_of_iff (QOppHom.unopHom a = QOppHom.unopHom b)
    ⟨fun h => by rcases a with ⟨_⟩; rcases b with ⟨_⟩; cases h; rfl, congrArg QOppHom.unopHom⟩

def qoppPathOp {W : Type} [Quiver.{0, 0} W] {u : W} :
    ∀ {v : W}, Quiver.Path u v → Quiver.Path (QOpp.op v) (QOpp.op u) :=
  fun p => @Quiver.Path.rec W _ u (fun v _ => Quiver.Path (QOpp.op v) (QOpp.op u))
    Quiver.Path.nil
    (fun {_ _} _ a ih => (Quiver.Path.nil.cons (QOppHom.op a)).comp ih) _ p

def qoppPathUnop {W : Type} [Quiver.{0, 0} W] {u : QOpp W} :
    ∀ {v : QOpp W}, Quiver.Path u v → Quiver.Path v.unop u.unop :=
  fun p => @Quiver.Path.rec (QOpp W) _ u (fun v _ => Quiver.Path v.unop u.unop)
    Quiver.Path.nil
    (fun {_ _} _ a ih => (Quiver.Path.nil.cons (QOppHom.unopHom a)).comp ih) _ p

@[simp] lemma qoppPathOp_nil {W : Type} [Quiver.{0, 0} W] (u : W) :
    qoppPathOp (.nil : Quiver.Path u u) = .nil := rfl

@[simp] lemma qoppPathUnop_nil {W : Type} [Quiver.{0, 0} W] (u : QOpp W) :
    qoppPathUnop (.nil : Quiver.Path u u) = .nil := rfl

@[simp] lemma qoppPathOp_cons {W : Type} [Quiver.{0, 0} W] {u v w : W}
    (p : Quiver.Path u v) (a : v ⟶ w) :
    qoppPathOp (p.cons a) = (Quiver.Path.nil.cons (QOppHom.op a)).comp (qoppPathOp p) := rfl

@[simp] lemma qoppPathUnop_cons {W : Type} [Quiver.{0, 0} W] {u v w : QOpp W}
    (p : Quiver.Path u v) (a : v ⟶ w) :
    qoppPathUnop (p.cons a) = (Quiver.Path.nil.cons (QOppHom.unopHom a)).comp (qoppPathUnop p) := rfl

lemma qoppPathOp_comp {W : Type} [Quiver.{0, 0} W] {u v w : W}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    qoppPathOp (p.comp q) = (qoppPathOp q).comp (qoppPathOp p) := by
  induction q with
  | nil => simp
  | cons q a ih =>
    simp only [Quiver.Path.comp_cons, qoppPathOp_cons, ih, Quiver.Path.comp_assoc]

lemma qoppPathUnop_comp {W : Type} [Quiver.{0, 0} W] {u v w : QOpp W}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    qoppPathUnop (p.comp q) = (qoppPathUnop q).comp (qoppPathUnop p) := by
  induction q with
  | nil => simp
  | cons q a ih =>
    simp only [Quiver.Path.comp_cons, qoppPathUnop_cons, ih, Quiver.Path.comp_assoc]

@[simp] lemma qoppPathUnop_op {W : Type} [Quiver.{0, 0} W] {u v : W} (p : Quiver.Path u v) :
    qoppPathUnop (qoppPathOp p) = p := by
  induction p with
  | nil => rfl
  | cons p a ih =>
    simp [qoppPathUnop_comp, ih]

@[simp] lemma qoppPathOp_unop {W : Type} [Quiver.{0, 0} W] {u v : QOpp W}
    (p : Quiver.Path u v) : qoppPathOp (qoppPathUnop p) = p := by
  induction p with
  | nil => cases u; rfl
  | cons p a ih =>
    rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases a with ⟨a⟩
    rw [qoppPathUnop_cons, qoppPathOp_comp, ih, qoppPathOp_cons, qoppPathOp_nil, Quiver.Path.comp_nil]; rfl

@[simp] lemma qoppPathUnop_length {W : Type} [Quiver.{0, 0} W] {u v : QOpp W}
    (p : Quiver.Path u v) : (qoppPathUnop p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p a ih =>
    simp [ih]; omega

omit [Fintype W] [DecidableEq W] [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma isAcyclic_opposite (hAcyc : IsAcyclic W) : IsAcyclic (QOpp W) := by
  intro ⟨v⟩ p
  exact (qoppPathUnop_length p).symm.trans (hAcyc v (qoppPathUnop p))

instance opFintype : Fintype (QOpp W) :=
  Fintype.ofEquiv W
    { toFun := QOpp.op, invFun := QOpp.unop,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

instance opDecEq : DecidableEq (QOpp W) :=
  fun a b => decidable_of_iff (a.unop = b.unop)
    ⟨fun h => by rcases a with ⟨_⟩; rcases b with ⟨_⟩; cases h; rfl, congrArg QOpp.unop⟩

def qpathOpEquiv (W : Type) [Quiver.{0, 0} W] : QPath W ≃ QPath (QOpp W) where
  toFun p := ⟨QOpp.op p.tgt, QOpp.op p.src, qoppPathOp p.path⟩
  invFun p := ⟨p.tgt.unop, p.src.unop, qoppPathUnop p.path⟩
  left_inv := fun ⟨_, _, p⟩ => by dsimp only [QOpp.op]; rw [qoppPathUnop_op]
  right_inv := fun ⟨⟨_⟩, ⟨_⟩, p⟩ => by dsimp only [QOpp.op]; rw [qoppPathOp_unop]

/-- `(PAlg k W)ᵐᵒᵖ ≃ₐ[k] PAlg k (QOpp W)`. -/
noncomputable def opPAlgEquiv : (PAlg k W)ᵐᵒᵖ ≃ₐ[k] PAlg k (QOpp W) := by
  let lin : PAlg k W ≃ₗ[k] PAlg k (QOpp W) :=
    Finsupp.domLCongr (qpathOpEquiv W)
  let toL : (PAlg k W)ᵐᵒᵖ ≃ₗ[k] PAlg k (QOpp W) :=
    (MulOpposite.opLinearEquiv k).symm.trans lin
  have hsingle : ∀ (p : QPath W) (c : k),
      lin (pSingle p c) = pSingle (qpathOpEquiv W p) c :=
    fun p c => Finsupp.domLCongr_single (qpathOpEquiv W) p c
  have hmul : ∀ x y : (PAlg k W)ᵐᵒᵖ, toL (x * y) = toL x * toL y := fun x y => by
    change lin (y.unop * x.unop) = lin x.unop * lin y.unop
    refine palg_ind (motive := fun z => lin (y.unop * z) = lin z * lin y.unop) (by simp only [mul_zero, zero_mul, map_zero])
      (fun a b h₁ h₂ => by rw [mul_add, map_add, map_add, add_mul, h₁, h₂])
      (fun p₁ c₁ => ?_) x.unop
    refine palg_ind (motive := fun w => lin (w * pSingle p₁ c₁) = lin (pSingle p₁ c₁) * lin w) (by simp only [zero_mul, mul_zero, map_zero])
      (fun a b h₁ h₂ => by rw [add_mul, map_add, map_add, mul_add, h₁, h₂])
      (fun p₂ c₂ => ?_) y.unop
    rcases p₁ with ⟨u₁, v₁, α₁⟩; rcases p₂ with ⟨u₂, v₂, α₂⟩
    change lin (palgMul _ _) = palgMul (lin _) (lin _)
    rw [palgMul_single_single, map_smul, hsingle, hsingle, palgMul_single_single, mul_comm c₂ c₁]
    congr 1
    dsimp only [qpathMul]
    by_cases h : v₁ = u₂
    · subst h
      have heq : (qpathOpEquiv W ⟨v₁, v₂, α₂⟩).tgt = (qpathOpEquiv W ⟨u₁, v₁, α₁⟩).src := rfl
      rw [dif_pos rfl, dif_pos heq, hsingle]
      simp only [qpathOpEquiv, Equiv.coe_fn_mk, qoppPathOp_comp]
    · have hop : (qpathOpEquiv W ⟨u₂, v₂, α₂⟩).tgt ≠ (qpathOpEquiv W ⟨u₁, v₁, α₁⟩).src :=
        fun heq => h (congrArg QOpp.unop heq).symm
      rw [dif_neg h, dif_neg hop, map_zero]
  have hone : toL 1 = 1 := by
    change lin (∑ v : W, pVert v) = ∑ v' : QOpp W, pVert v'
    rw [map_sum]
    simp_rw [pVert, hsingle]
    refine Fintype.sum_equiv
      { toFun := QOpp.op, invFun := QOpp.unop,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      _ _ fun _ => rfl
  exact AlgEquiv.ofLinearEquiv toL hone hmul

def idx1OpTo (t : Idx1 (QOpp W)) : Idx1 W :=
  ⟨t.v.unop, t.u.unop, t.q.unop, t.r.unop, QOppHom.unopHom t.a, qoppPathUnop t.π, qoppPathUnop t.p⟩

def idx1ToOp (t : Idx1 W) : Idx1 (QOpp W) :=
  ⟨QOpp.op t.v, QOpp.op t.u, QOpp.op t.q,
   QOpp.op t.r, QOppHom.op t.a, qoppPathOp t.π, qoppPathOp t.p⟩

omit [Fintype W] [DecidableEq W] [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma path_unop_cons {u v w : QOpp W} (p : Quiver.Path u v) (a : v ⟶ w) :
    qoppPathUnop (p.cons a) = (Quiver.Path.nil.cons (QOppHom.unopHom a)).comp (qoppPathUnop p) := rfl

omit [Fintype W] [DecidableEq W] [∀ u v : W, Fintype (u ⟶ v)] [∀ u v : W, DecidableEq (u ⟶ v)] in
lemma path_unop_cons_comp {u v w : QOpp W} (a : u ⟶ v) (p : Quiver.Path v w) :
    qoppPathUnop ((Quiver.Path.nil.cons a).comp p) = (qoppPathUnop p).cons (QOppHom.unopHom a) := by
  simp [qoppPathUnop_comp]

/-- Additive equivalence `BarTau k W ≃+ BarTau k (QOpp W)` swapping `barTauRAct` and
`barTauLAct` (and `barTauLAct` and `barTauRAct`)! -/
noncomputable def barTauOpEquiv :
    { e : BarTau k W ≃+ BarTau k (QOpp W) //
      (∀ (y : PAlg k W) (f : BarTau k W),
        (e f).1 ∘ idx1ToOp = f.1 ∧
        barTauLAct (opPAlgEquiv (MulOpposite.op y)) (e f).1 =
          barTauRAct y f.1 ∘ idx1OpTo) ∧
      (∀ (x : PAlg k W) (f : BarTau k W),
        barTauRAct (opPAlgEquiv (MulOpposite.op x)) (e f).1 =
          barTauLAct x f.1 ∘ idx1OpTo) } := by
  have hmem_to : ∀ f : BarTau k W,
      (f.1 ∘ idx1OpTo) ∈ LinearMap.ker (barDualFunc (k := k) (V := QOpp W)) := fun f => by
    rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Function.comp_apply,
      idx1OpTo]
    have hf0 := congrFun (LinearMap.mem_ker.mp f.2)
      ⟨si.unop, sq.unop, sr.unop, qoppPathUnop sπ, qoppPathUnop sp⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hf0
    have h1 : (∑ u : QOpp W, ∑ a : u ⟶ si,
        f.1 ⟨si.unop, u.unop, sq.unop, sr.unop, QOppHom.unopHom a,
          qoppPathUnop ((Quiver.Path.nil.cons a).comp sπ), qoppPathUnop sp⟩) =
        ∑ v : W, ∑ b : si.unop ⟶ v,
          f.1 ⟨si.unop, v, sq.unop, sr.unop, b, (qoppPathUnop sπ).cons b, qoppPathUnop sp⟩ := by
      refine Fintype.sum_equiv
        { toFun := QOpp.unop, invFun := QOpp.op,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun u => ?_
      refine Fintype.sum_equiv qoppHomEquiv.symm _ _ fun a => ?_
      simp [path_unop_cons_comp]
    have h2 : (∑ v : QOpp W, ∑ a : si ⟶ v,
        f.1 ⟨v.unop, si.unop, sq.unop, sr.unop, QOppHom.unopHom a, qoppPathUnop sπ, qoppPathUnop (sp.cons a)⟩) =
        ∑ u : W, ∑ b : u ⟶ si.unop,
          f.1 ⟨u, si.unop, sq.unop, sr.unop, b, qoppPathUnop sπ, (Quiver.Path.nil.cons b).comp (qoppPathUnop sp)⟩ := by
      refine Fintype.sum_equiv
        { toFun := QOpp.unop, invFun := QOpp.op,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun v => ?_
      refine Fintype.sum_equiv qoppHomEquiv.symm _ _ fun a => ?_
      simp
    rw [h1, h2, ← neg_sub, hf0, neg_zero]
  have hmem_from : ∀ g : BarTau k (QOpp W),
      (g.1 ∘ idx1ToOp) ∈ LinearMap.ker (barDualFunc (k := k) (V := W)) := fun g => by
    rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Function.comp_apply,
      idx1ToOp]
    have hg0 := congrFun (LinearMap.mem_ker.mp g.2)
      ⟨QOpp.op si, QOpp.op sq, QOpp.op sr, qoppPathOp sπ, qoppPathOp sp⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hg0
    have h1 : (∑ u : W, ∑ b : u ⟶ si,
        g.1 ⟨QOpp.op si, QOpp.op u, QOpp.op sq,
          QOpp.op sr, QOppHom.op b, qoppPathOp ((Quiver.Path.nil.cons b).comp sπ), qoppPathOp sp⟩) =
        ∑ v : QOpp W, ∑ a : QOpp.op si ⟶ v,
          g.1 ⟨QOpp.op si, v, QOpp.op sq, QOpp.op sr,
            a, (qoppPathOp sπ).cons a, qoppPathOp sp⟩ := by
      refine Fintype.sum_equiv
        { toFun := QOpp.op, invFun := QOpp.unop,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun u => ?_
      refine Fintype.sum_equiv qoppHomEquiv _ _ fun b => ?_
      have : qoppPathOp ((Quiver.Path.nil.cons b).comp sπ) = (qoppPathOp sπ).cons (QOppHom.op b) := by
        simp [qoppPathOp_comp]
      simp [this]; rfl
    have h2 : (∑ v : W, ∑ b : si ⟶ v,
        g.1 ⟨QOpp.op v, QOpp.op si, QOpp.op sq,
          QOpp.op sr, QOppHom.op b, qoppPathOp sπ, qoppPathOp (sp.cons b)⟩) =
        ∑ u : QOpp W, ∑ a : u ⟶ QOpp.op si,
          g.1 ⟨u, QOpp.op si, QOpp.op sq, QOpp.op sr,
            a, qoppPathOp sπ, (Quiver.Path.nil.cons a).comp (qoppPathOp sp)⟩ := by
      refine Fintype.sum_equiv
        { toFun := QOpp.op, invFun := QOpp.unop,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun v => ?_
      refine Fintype.sum_equiv qoppHomEquiv _ _ fun b => ?_
      have : qoppPathOp (sp.cons b) = (Quiver.Path.nil.cons (QOppHom.op b)).comp (qoppPathOp sp) := by
        simp [qoppPathOp_cons]
      simp [this]; rfl
    rw [h1, h2, ← neg_sub, hg0, neg_zero]
  let e : BarTau k W ≃+ BarTau k (QOpp W) :=
    { toFun := fun f => ⟨f.1 ∘ idx1OpTo, hmem_to f⟩
      invFun := fun g => ⟨g.1 ∘ idx1ToOp, hmem_from g⟩
      map_add' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun ⟨_, _, _, _, _, _, _⟩ => by
        simp [idx1OpTo, idx1ToOp])
      right_inv := fun g => Subtype.ext (funext fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _⟩ => by
        simp [idx1OpTo, idx1ToOp]) }
  refine ⟨e, fun y f => ⟨funext fun ⟨_, _, _, _, _, _, _⟩ => by simp [e, idx1OpTo, idx1ToOp], ?_⟩,
    fun x f => ?_⟩
  · exact palg_ind (motive := fun y => barTauLAct (opPAlgEquiv (MulOpposite.op y)) (e f).1 = barTauRAct y f.1 ∘ idx1OpTo)
      (by ext t; rw [MulOpposite.op_zero, map_zero, barTauLAct_zero, barTauRAct_zero]; rfl)
      (fun a b h₁ h₂ => by
        ext t
        rw [MulOpposite.op_add, map_add, barTauLAct_add, barTauRAct_add, Pi.add_apply,
          Function.comp_apply, Pi.add_apply, congrFun h₁ t, congrFun h₂ t]; rfl)
      (fun ⟨q₁, q₂, β⟩ c => by
        ext ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        have hop : opPAlgEquiv (k := k) (MulOpposite.op (pSingle ⟨q₁, q₂, β⟩ c)) =
            pSingle ⟨QOpp.op q₂, QOpp.op q₁, qoppPathOp β⟩ c :=
          Finsupp.domLCongr_single (R := k) (M := k) (qpathOpEquiv W) ⟨q₁, q₂, β⟩ c
        rcases tr with ⟨tr⟩
        rw [hop, barTauLAct_single]
        simp only [Function.comp_apply, barTauRAct_single, Pi.smul_apply, smul_eq_mul,
          barTauLActPath, barTauRActPath, idx1OpTo, e]
        by_cases h : tr = q₁
        · subst h
          have heq : QOpp.op tr = QOpp.op tr := rfl
          rw [dif_pos heq, dif_pos rfl]
          change c * f.1 (idx1OpTo _) = _
          dsimp only [idx1OpTo, QOpp.op]
          rw [qoppPathUnop_comp, qoppPathUnop_op]
        · have h2 : QOpp.op tr ≠ QOpp.op q₁ := fun heq => h (congrArg QOpp.unop heq)
          rw [dif_neg h2, dif_neg h, mul_zero]) y
  · exact palg_ind (motive := fun x => barTauRAct (opPAlgEquiv (MulOpposite.op x)) (e f).1 = barTauLAct x f.1 ∘ idx1OpTo)
      (by ext t; rw [MulOpposite.op_zero, map_zero, barTauRAct_zero, barTauLAct_zero]; rfl)
      (fun a b h₁ h₂ => by
        ext t
        rw [MulOpposite.op_add, map_add, barTauRAct_add, barTauLAct_add, Pi.add_apply,
          Function.comp_apply, Pi.add_apply, congrFun h₁ t, congrFun h₂ t]; rfl)
      (fun ⟨r₁, r₂, α⟩ c => by
        ext ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        have hop : opPAlgEquiv (k := k) (MulOpposite.op (pSingle ⟨r₁, r₂, α⟩ c)) =
            pSingle ⟨QOpp.op r₂, QOpp.op r₁, qoppPathOp α⟩ c :=
          Finsupp.domLCongr_single (R := k) (M := k) (qpathOpEquiv W) ⟨r₁, r₂, α⟩ c
        rcases tq with ⟨tq⟩
        rw [hop, barTauRAct_single]
        simp only [Function.comp_apply, barTauLAct_single, Pi.smul_apply, smul_eq_mul,
          barTauLActPath, barTauRActPath, idx1OpTo, e]
        by_cases h : tq = r₂
        · subst h
          have heq : QOpp.op tq = QOpp.op tq := rfl
          rw [dif_pos heq, dif_pos rfl]
          change c * f.1 (idx1OpTo _) = _
          dsimp only [idx1OpTo, QOpp.op]
          rw [qoppPathUnop_comp, qoppPathUnop_op]
        · have h2 : QOpp.op tq ≠ QOpp.op r₂ := fun heq => h (congrArg QOpp.unop heq)
          rw [dif_neg h2, dif_neg h, mul_zero]) x

/-- Connected-component necessity theorem: if a nonempty weakly connected finite acyclic quiver `W`
has additive isomorphisms `BarTau k W ≃+ PAlg k W` intertwining the left and right `PAlg k W`
actions respectively, then `W` is quiver-isomorphic to `A3Sink` or `A3Source`! -/
instance instFintypeA3Sink : Fintype A3Sink := inferInstanceAs (Fintype (Fin 3))
instance instDecEqA3Sink : DecidableEq A3Sink := inferInstanceAs (DecidableEq (Fin 3))
instance instFintypeHomA3Sink (u v : A3Sink) : Fintype (u ⟶ v) :=
  if h : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 2 ∧ v.1 = 1) then
    cast (congrArg Fintype (if_pos h)).symm (inferInstance : Fintype Unit)
  else
    cast (congrArg Fintype (if_neg h)).symm (inferInstance : Fintype Empty)
instance instDecEqHomA3Sink (u v : A3Sink) : DecidableEq (u ⟶ v) :=
  if h : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 2 ∧ v.1 = 1) then
    cast (congrArg DecidableEq (if_pos h)).symm (inferInstance : DecidableEq Unit)
  else
    cast (congrArg DecidableEq (if_neg h)).symm (inferInstance : DecidableEq Empty)
instance instFintypeA3Source : Fintype A3Source := inferInstanceAs (Fintype (Fin 3))
instance instDecEqA3Source : DecidableEq A3Source := inferInstanceAs (DecidableEq (Fin 3))
instance instFintypeHomA3Source (u v : A3Source) : Fintype (u ⟶ v) :=
  if h : (u.1 = 1 ∧ v.1 = 0) ∨ (u.1 = 1 ∧ v.1 = 2) then
    cast (congrArg Fintype (if_pos h)).symm (inferInstance : Fintype Unit)
  else
    cast (congrArg Fintype (if_neg h)).symm (inferInstance : Fintype Empty)
instance instDecEqHomA3Source (u v : A3Source) : DecidableEq (u ⟶ v) :=
  if h : (u.1 = 1 ∧ v.1 = 0) ∨ (u.1 = 1 ∧ v.1 = 2) then
    cast (congrArg DecidableEq (if_pos h)).symm (inferInstance : DecidableEq Unit)
  else
    cast (congrArg DecidableEq (if_neg h)).symm (inferInstance : DecidableEq Empty)

theorem connected_necessity [Nonempty W] (hAcyc : IsAcyclic W)
    (hConn : ∀ u v : W, Quiver.WeaklyConnectedComponent.mk u =
      Quiver.WeaklyConnectedComponent.mk v)
    (eL : BarTau k W ≃+ PAlg k W)
    (heL : ∀ (x : PAlg k W) (f : BarTau k W),
      eL ⟨barTauLAct x f.1, barTauLAct_mem hAcyc x f⟩ = x * eL f)
    (eR : BarTau k W ≃+ PAlg k W)
    (heR : ∀ (y : PAlg k W) (f : BarTau k W),
      eR ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩ = eR f * y) :
    IsQuiverIso W A3Sink ∨ IsQuiverIso W A3Source := by
  let : ∀ a b : W, Fintype (Quiver.Path a b) := pathFintype hAcyc
  have hAcycOp : IsAcyclic (QOpp W) := isAcyclic_opposite hAcyc
  let : ∀ a b : QOpp W, Fintype (Quiver.Path a b) := pathFintype hAcycOp
  -- 1. Left-module decomposition: m i q = topL (BTSlice k W q) i
  let m : W → W → ℕ := fun i q =>
    let := btSliceLeftMod (k := k) hAcyc q
    let := btSliceScalarTower (k := k) hAcyc q
    topL (k := k) (W := W) (BTSlice k W q) i
  let M : W → W → ℕ := fun r q =>
    Module.finrank k (LinearMap.ker (barDualQR (k := k) q r))
  have hm_sum : ∀ i : W, ∑ q : W, m i q = 1 := fun i => by
    let : Module (PAlg k W) (BarTau k W) := barTauLeftModule hAcyc
    let : ∀ q : W, Module (PAlg k W) (BTSlice k W q) := btSliceLeftMod hAcyc
    let : ∀ q : W, IsScalarTower k (PAlg k W) (BTSlice k W q) := btSliceScalarTower hAcyc
    have : ∀ q : W, Module.Finite k (BTSlice k W q) := btSliceFiniteK hAcyc
    let eLlin : BarTau k W ≃ₗ[PAlg k W] PAlg k W :=
      { eL with map_smul' := fun x f => heL x f }
    have h1 := topL_congr ((barTauPiSlice (k := k) hAcyc).symm.trans eLlin) i
    rw [topL_pi, topL_palg hAcyc] at h1
    exact h1
  have hslice_proj : ∀ q : W,
      let := btSliceLeftMod (k := k) hAcyc q
      Module.Projective (PAlg k W) (BTSlice k W q) := fun q => by
    let : Module (PAlg k W) (BarTau k W) := barTauLeftModule hAcyc
    let : ∀ q' : W, Module (PAlg k W) (BTSlice k W q') := btSliceLeftMod hAcyc
    let eLlin : BarTau k W ≃ₗ[PAlg k W] PAlg k W :=
      { eL with map_smul' := fun x f => heL x f }
    have : Module.Projective (PAlg k W) (∀ q' : W, BTSlice k W q') :=
      Module.Projective.of_equiv (eLlin.symm.trans (barTauPiSlice (k := k) hAcyc))
    exact Module.Projective.of_split
      (LinearMap.single (PAlg k W) (fun q' => BTSlice k W q') q)
      (LinearMap.proj q)
      (LinearMap.ext fun x => Pi.single_eq_same q x)
  have hM_left : ∀ r q : W, M r q = ∑ i : W, Fintype.card (Quiver.Path i r) * m i q :=
    fun r q => by
      let := btSliceLeftMod (k := k) hAcyc q
      let := btSliceScalarTower (k := k) hAcyc q
      have := btSliceFiniteK (k := k) hAcyc q
      have := hslice_proj q
      have heq := LinearEquiv.finrank_eq (btSliceVertEquiv (k := k) hAcyc q r)
      change Module.finrank k (LinearMap.ker (barDualQR q r)) = _
      rw [← heq, proj_decomp_finrank hAcyc (BTSlice k W q) r]
  -- 2. Right-module decomposition via QOpp W!
  obtain ⟨eOp, hOpRL, _⟩ := barTauOpEquiv (k := k) (W := W)
  let eR_op : BarTau k (QOpp W) ≃+ PAlg k (QOpp W) :=
    eOp.symm.trans (eR.trans (MulOpposite.opAddEquiv.trans opPAlgEquiv.toAddEquiv))
  have heR_op : ∀ (z : PAlg k (QOpp W)) (g : BarTau k (QOpp W)),
      eR_op ⟨barTauLAct z g.1, barTauLAct_mem hAcycOp z g⟩ = z * eR_op g := fun z g => by
    obtain ⟨y, rfl⟩ : ∃ y : PAlg k W, opPAlgEquiv (MulOpposite.op y) = z :=
      ⟨MulOpposite.unop (opPAlgEquiv.symm z), by simp⟩
    obtain ⟨f, rfl⟩ : ∃ f : BarTau k W, eOp f = g := ⟨eOp.symm g, eOp.apply_symm_apply g⟩
    have hact : eOp.symm ⟨barTauLAct (opPAlgEquiv (MulOpposite.op y)) (eOp f).1,
        barTauLAct_mem hAcycOp _ (eOp f)⟩ =
        ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩ := by
      apply eOp.injective; rw [eOp.apply_symm_apply]; apply Subtype.ext
      dsimp only; rw [(hOpRL y f).2]
      funext t; have h0 := congrFun (hOpRL 0 ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩).1 (idx1OpTo t)
      dsimp only [Function.comp_apply] at h0 ⊢
      have hio : idx1ToOp (idx1OpTo t) = t := by rcases t with ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _⟩; simp [idx1OpTo, idx1ToOp]
      rw [hio] at h0; exact h0.symm
    change opPAlgEquiv (MulOpposite.op (eR (eOp.symm _))) =
      opPAlgEquiv (MulOpposite.op y) * opPAlgEquiv (MulOpposite.op (eR (eOp.symm (eOp f))))
    rw [hact, eOp.symm_apply_apply, heR, ← map_mul, ← MulOpposite.op_mul]
  let n : W → W → ℕ := fun r j =>
    let := btSliceLeftMod (k := k) hAcycOp (QOpp.op r)
    let := btSliceScalarTower (k := k) hAcycOp (QOpp.op r)
    topL (k := k) (W := QOpp W)
      (BTSlice k (QOpp W) (QOpp.op r)) (QOpp.op j)
  have hn_sum : ∀ j : W, ∑ r : W, n r j = 1 := fun j => by
    let : Module (PAlg k (QOpp W)) (BarTau k (QOpp W)) :=
      barTauLeftModule hAcycOp
    let : ∀ r' : QOpp W, Module (PAlg k (QOpp W))
        (BTSlice k (QOpp W) r') := btSliceLeftMod hAcycOp
    let : ∀ r' : QOpp W, IsScalarTower k (PAlg k (QOpp W))
        (BTSlice k (QOpp W) r') := btSliceScalarTower hAcycOp
    have : ∀ r' : QOpp W, Module.Finite k (BTSlice k (QOpp W) r') :=
      btSliceFiniteK hAcycOp
    let eRlin : BarTau k (QOpp W) ≃ₗ[PAlg k (QOpp W)]
        PAlg k (QOpp W) :=
      { eR_op with map_smul' := fun z g => heR_op z g }
    have h1 := topL_congr ((barTauPiSlice (k := k) hAcycOp).symm.trans eRlin)
      (QOpp.op j)
    rw [topL_pi, topL_palg hAcycOp] at h1
    rw [← h1]
    exact Fintype.sum_equiv
      { toFun := QOpp.op, invFun := QOpp.unop,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun _ => rfl
  have hM_op : ∀ r q : W,
      Module.finrank k (LinearMap.ker
        (barDualQR (k := k) (QOpp.op r) (QOpp.op q))) = M r q :=
    fun r q => by
      let eqv : LinearMap.ker (barDualQR (k := k) q r) ≃ₗ[k]
          LinearMap.ker (barDualQR (k := k) (QOpp.op r) (QOpp.op q)) :=
        { toFun := fun f => ⟨fun t => f.1 ⟨t.v.unop, t.u.unop, QOppHom.unopHom t.a, qoppPathUnop t.π, qoppPathUnop t.p⟩, by
            rw [LinearMap.mem_ker]; ext ⟨si, sp, sπ⟩
            simp only [barDualQR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            have hf0 := congrFun (LinearMap.mem_ker.mp f.2) ⟨si.unop, qoppPathUnop sπ, qoppPathUnop sp⟩
            simp only [barDualQR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hf0
            have h1 : (∑ u : QOpp W, ∑ a : u ⟶ si,
                f.1 ⟨si.unop, u.unop, QOppHom.unopHom a, qoppPathUnop ((Quiver.Path.nil.cons a).comp sπ), qoppPathUnop sp⟩) =
                ∑ v : W, ∑ b : si.unop ⟶ v, f.1 ⟨si.unop, v, b, (qoppPathUnop sπ).cons b, qoppPathUnop sp⟩ :=
              Fintype.sum_equiv
                { toFun := QOpp.unop, invFun := QOpp.op,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun u =>
                Fintype.sum_equiv qoppHomEquiv.symm _ _ fun a => by simp [path_unop_cons_comp]
            have h2 : (∑ v : QOpp W, ∑ a : si ⟶ v,
                f.1 ⟨v.unop, si.unop, QOppHom.unopHom a, qoppPathUnop sπ, qoppPathUnop (sp.cons a)⟩) =
                ∑ u : W, ∑ b : u ⟶ si.unop,
                  f.1 ⟨u, si.unop, b, qoppPathUnop sπ, (Quiver.Path.nil.cons b).comp (qoppPathUnop sp)⟩ :=
              Fintype.sum_equiv
                { toFun := QOpp.unop, invFun := QOpp.op,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun v =>
                Fintype.sum_equiv qoppHomEquiv.symm _ _ fun a => by simp
            rw [h1, h2, ← neg_sub, hf0, neg_zero]⟩
          invFun := fun g => ⟨fun t =>
            g.1 ⟨QOpp.op t.v, QOpp.op t.u, QOppHom.op t.a, qoppPathOp t.π, qoppPathOp t.p⟩, by
            rw [LinearMap.mem_ker]; ext ⟨si, sp, sπ⟩
            simp only [barDualQR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            have hg0 := congrFun (LinearMap.mem_ker.mp g.2)
              ⟨QOpp.op si, qoppPathOp sπ, qoppPathOp sp⟩
            simp only [barDualQR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hg0
            have h1 : (∑ u : W, ∑ b : u ⟶ si,
                g.1 ⟨QOpp.op si, QOpp.op u, QOppHom.op b,
                  qoppPathOp ((Quiver.Path.nil.cons b).comp sπ), qoppPathOp sp⟩) =
                ∑ v : QOpp W, ∑ a : QOpp.op si ⟶ v,
                  g.1 ⟨QOpp.op si, v, a, (qoppPathOp sπ).cons a, qoppPathOp sp⟩ :=
              Fintype.sum_equiv
                { toFun := QOpp.op, invFun := QOpp.unop,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun u =>
                Fintype.sum_equiv qoppHomEquiv _ _ fun b => by
                  have : qoppPathOp ((Quiver.Path.nil.cons b).comp sπ) = (qoppPathOp sπ).cons (QOppHom.op b) := by
                    simp [qoppPathOp_comp]
                  simp [this]; rfl
            have h2 : (∑ v : W, ∑ b : si ⟶ v,
                g.1 ⟨QOpp.op v, QOpp.op si, QOppHom.op b, qoppPathOp sπ, qoppPathOp (sp.cons b)⟩) =
                ∑ u : QOpp W, ∑ a : u ⟶ QOpp.op si,
                  g.1 ⟨u, QOpp.op si, a, qoppPathOp sπ, (Quiver.Path.nil.cons a).comp (qoppPathOp sp)⟩ :=
              Fintype.sum_equiv
                { toFun := QOpp.op, invFun := QOpp.unop,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun v =>
                Fintype.sum_equiv qoppHomEquiv _ _ fun b => by
                  have : qoppPathOp (sp.cons b) = (Quiver.Path.nil.cons (QOppHom.op b)).comp (qoppPathOp sp) := by
                    simp [qoppPathOp_cons]
                  simp [this]; rfl
            rw [h1, h2, ← neg_sub, hg0, neg_zero]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => Subtype.ext (funext fun ⟨_, _, _, _, _⟩ => by simp)
          right_inv := fun g => Subtype.ext (funext fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, _, _⟩ => by simp) }
      exact (LinearEquiv.finrank_eq eqv).symm
  have hM_right : ∀ r q : W, M r q = ∑ j : W, n r j * Fintype.card (Quiver.Path q j) :=
    fun r q => by
      let : Module (PAlg k (QOpp W)) (BarTau k (QOpp W)) :=
        barTauLeftModule hAcycOp
      let : ∀ r' : QOpp W, Module (PAlg k (QOpp W))
          (BTSlice k (QOpp W) r') := btSliceLeftMod hAcycOp
      let : ∀ r' : QOpp W, IsScalarTower k (PAlg k (QOpp W))
          (BTSlice k (QOpp W) r') := btSliceScalarTower hAcycOp
      have := btSliceFiniteK (k := k) hAcycOp (QOpp.op r)
      let eRlin : BarTau k (QOpp W) ≃ₗ[PAlg k (QOpp W)]
          PAlg k (QOpp W) :=
        { eR_op with map_smul' := fun z g => heR_op z g }
      have : Module.Projective (PAlg k (QOpp W))
          (∀ r' : QOpp W, BTSlice k (QOpp W) r') :=
        Module.Projective.of_equiv (eRlin.symm.trans (barTauPiSlice (k := k) hAcycOp))
      have : Module.Projective (PAlg k (QOpp W))
          (BTSlice k (QOpp W) (QOpp.op r)) :=
        Module.Projective.of_split
          (LinearMap.single (PAlg k (QOpp W))
            (fun r' => BTSlice k (QOpp W) r') (QOpp.op r))
          (LinearMap.proj (QOpp.op r))
          (LinearMap.ext fun x => Pi.single_eq_same _ x)
      rw [← hM_op r q,
          ← LinearEquiv.finrank_eq (btSliceVertEquiv (k := k) hAcycOp
            (QOpp.op r) (QOpp.op q)),
          proj_decomp_finrank hAcycOp
            (BTSlice k (QOpp W) (QOpp.op r)) (QOpp.op q)]
      refine Fintype.sum_equiv
        { toFun := QOpp.unop, invFun := QOpp.op,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun j' => ?_
      have hcard : Fintype.card (Quiver.Path j' (QOpp.op q)) =
          Fintype.card (Quiver.Path q j'.unop) :=
        Fintype.card_congr
          { toFun := qoppPathUnop, invFun := qoppPathOp,
            left_inv := qoppPathOp_unop, right_inv := qoppPathUnop_op }
      rw [hcard, mul_comm]; rfl
  -- 3. Three-line row/column permutation miracle!
  have hdiag_card : ∀ u : W, Fintype.card (Quiver.Path u u) = 1 := fun u =>
    Fintype.card_eq_one_iff.mpr ⟨.nil, fun p => by
      cases p with
      | nil => rfl
      | cons p' e => exfalso; have := hAcyc u (p'.cons e); simp at this⟩
  have hcol_pos : ∀ q : W, 1 ≤ ∑ i : W, m i q := fun q => by
    by_contra h0; push Not at h0
    have hall : ∀ i : W, m i q = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun x => m x q) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Nat.lt_one_iff.mp h0).le)
    have hnr : ∃ r : W, 1 ≤ n r q := by
      by_contra hn0; push Not at hn0
      have : ∑ r : W, n r q = 0 :=
        Finset.sum_eq_zero fun r _ => Nat.lt_one_iff.mp (hn0 r)
      have := hn_sum q; omega
    obtain ⟨r₀, hr₀⟩ := hnr
    have hM0 : M r₀ q = 0 := by rw [hM_left]; simp [hall]
    have hM1 : 1 ≤ M r₀ q := by
      rw [hM_right]
      calc 1 ≤ n r₀ q * Fintype.card (Quiver.Path q q) := by rw [hdiag_card, mul_one]; exact hr₀
        _ ≤ ∑ j : W, n r₀ j * Fintype.card (Quiver.Path q j) :=
            Finset.single_le_sum (f := fun j : W => n r₀ j * Fintype.card (Quiver.Path q j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  have hcol_one : ∀ q : W, ∑ i : W, m i q = 1 := fun q => by
    have htot : ∑ q' : W, ∑ i : W, m i q' = Fintype.card W := by
      rw [Finset.sum_comm]; simp [hm_sum]
    by_contra hne
    have hgt : 1 < ∑ i : W, m i q := lt_of_le_of_ne (hcol_pos q) (Ne.symm hne)
    have : Fintype.card W < ∑ q' : W, ∑ i : W, m i q' := by
      calc Fintype.card W = ∑ _q' : W, (1 : ℕ) := by simp
        _ < ∑ q' : W, ∑ i : W, m i q' :=
            Finset.sum_lt_sum (fun q' _ => hcol_pos q') ⟨q, Finset.mem_univ q, hgt⟩
    omega
  have hσ_ex : ∀ q : W, ∃ i : W, m i q = 1 ∧ ∀ i' : W, i' ≠ i → m i' q = 0 := fun q => by
    have ⟨i, hi⟩ : ∃ i : W, 0 < m i q := by
      by_contra hall; push Not at hall
      have : ∑ i : W, m i q = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      have := hcol_one q; omega
    have hrest : ∀ i' : W, i' ≠ i → m i' q = 0 := fun i' hne => by
      have hpair := Finset.add_le_sum (f := fun j => m j q) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ i') hne.symm
      have := hcol_one q; omega
    have h1 := hcol_one q
    rw [Finset.sum_eq_single i (fun i' _ hne => hrest i' hne) (by simp)] at h1
    exact ⟨i, h1, hrest⟩
  choose σFun hσ1 hσ0 using hσ_ex
  have hσ_inj : Function.Injective σFun := fun q₁ q₂ heq => by
    by_contra hne
    have hpair := Finset.add_le_sum (f := fun q => m (σFun q₁) q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne
    have h1 := hσ1 q₁; have h2 := hσ1 q₂; rw [← heq] at h2
    have := hm_sum (σFun q₁); omega
  let σ : Equiv.Perm W := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hM_perm : ∀ r q : W, M r q = Fintype.card (Quiver.Path (σ q) r) := fun r q => by
    rw [hM_left, Finset.sum_eq_single (σ q)]
    · change _ * m (σFun q) q = _; rw [hσ1 q, mul_one]
    · intro i _ hne; rw [hσ0 q i hne, mul_zero]
    · simp
  -- 4. Surjectivity of barDualQR q r for all q, r → Coxeter square = -permMat σ.symm!
  have hsurj : ∀ q r : W, Function.Surjective (barDualQR (k := k) q r) := fun q r => by
    refine barDualQR_surjective hAcyc q ⟨σ q, ?_⟩ r
    have hpos : 0 < Module.finrank k (LinearMap.ker (barDualQR (k := k) q (σ q))) := by
      change 0 < M (σ q) q; rw [hM_perm, hdiag_card]; omega
    have : Nontrivial (LinearMap.ker (barDualQR (k := k) q (σ q))) :=
      Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨f₀, hf₀⟩, hne⟩ := exists_ne (0 : LinearMap.ker (barDualQR (k := k) q (σ q)))
    exact ⟨f₀, hf₀, fun h => hne (Subtype.ext h)⟩
  let E : Matrix W W ℤ := Matrix.of fun v u => (Fintype.card (u ⟶ v) : ℤ)
  let C : Matrix W W ℤ := Matrix.of fun v u => (Fintype.card (Quiver.Path u v) : ℤ)
  have hrank : ∀ r q : W, (M r q : ℤ) = (-(Cᵀ * (1 - E) * Cᵀ)) r q := fun r q => by
    let := idx0qrFintype hAcyc q r
    let := idx1qrFintype hAcyc q r
    have hrn := LinearMap.finrank_range_add_finrank_ker (barDualQR (k := k) q r)
    rw [LinearMap.range_eq_top.mpr (hsurj q r), finrank_top, Module.finrank_pi,
      Module.finrank_pi] at hrn
    have hM_eq : (M r q : ℤ) = (Fintype.card (Idx1qr W q r) : ℤ) -
        (Fintype.card (Idx0qr W q r) : ℤ) := by
      change (Module.finrank k (LinearMap.ker (barDualQR q r)) : ℤ) = _; omega
    have hc0 : (Fintype.card (Idx0qr W q r) : ℤ) = (Cᵀ * Cᵀ) r q := by
      have : Fintype.card (Idx0qr W q r) =
          ∑ i : W, Fintype.card (Quiver.Path r i) * Fintype.card (Quiver.Path i q) := by
        rw [Fintype.card_congr ⟨fun (s : Idx0qr W q r) => (⟨s.i, s.p, s.π⟩ : Σ i : W, Quiver.Path r i × Quiver.Path i q), fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩]
        simp [Fintype.card_sigma, Fintype.card_prod]
      rw [this]; simp [C, Matrix.mul_apply]
    have hc1 : (Fintype.card (Idx1qr W q r) : ℤ) = (Cᵀ * E * Cᵀ) r q := by
      have : Fintype.card (Idx1qr W q r) =
          ∑ u : W, ∑ v : W, Fintype.card (u ⟶ v) *
            (Fintype.card (Quiver.Path r v) * Fintype.card (Quiver.Path u q)) := by
        rw [Fintype.card_congr ⟨fun (s : Idx1qr W q r) => (⟨s.u, s.v, s.a, s.p, s.π⟩ : Σ u : W, Σ v : W, (u ⟶ v) × Quiver.Path r v × Quiver.Path u q), fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨_, _, _, _, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩]
        simp [Fintype.card_sigma, Fintype.card_prod]
      rw [this]; push_cast
      simp only [C, E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hM_eq, hc1, hc0]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have hCperm : C * Mo364303Part1.permMat σ.symm = -(Cᵀ * (1 - E) * Cᵀ) := by
    ext r q
    have hlhs : (C * Mo364303Part1.permMat σ.symm) r q = (M r q : ℤ) := by
      simp only [Matrix.mul_apply, Mo364303Part1.permMat, Matrix.of_apply, C, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single (σ q)]
      · have : σ.symm (σ q) = q := σ.symm_apply_apply q
        simp [this, hM_perm]
      · intro i _ hne
        have hne' : q ≠ σ.symm i := fun h => hne (h ▸ (σ.apply_symm_apply i).symm); simp [hne']
      · simp
    rw [hlhs, hrank]
  -- 5. Verify AcycQuiverMat E C and apply AcycQuiverMat.classify!
  have hMat : Mo364303Part1.AcycQuiverMat E C :=
      { E_nonneg := fun i j => Nat.cast_nonneg _
        C_nonneg := fun i j => Nat.cast_nonneg _
        E_diag := fun i => by
          have : IsEmpty (i ⟶ i) := ⟨fun a => by
            have := hAcyc i (Quiver.Path.nil.cons a); simp at this⟩
          simp [E]
        C_diag := fun i => by simp [C, hdiag_card]
        C_eq_right := by
          ext v u
          have heq := Fintype.card_congr (pathFirstEquiv u v)
          simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod] at heq
          have hpl : Fintype.card (PLift (u = v)) = if v = u then 1 else 0 := by
            by_cases h : v = u
            · subst h; simp
            · have : IsEmpty (PLift (u = v)) := ⟨fun x => h x.1.symm⟩; simp [h]
          rw [hpl] at heq
          have h2 : (Fintype.card (Quiver.Path u v) : ℤ) =
              ((if v = u then 1 else 0 : ℕ) : ℤ) +
              ∑ j : W, (Fintype.card (u ⟶ j) : ℤ) * (Fintype.card (Quiver.Path j v) : ℤ) := by
            exact_mod_cast heq
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
          change (Fintype.card (Quiver.Path u v) : ℤ) =
            (if v = u then 1 else 0) + ∑ j : W, (Fintype.card (Quiver.Path j v) : ℤ) * (Fintype.card (u ⟶ j) : ℤ)
          rw [h2]; congr 1
          · split_ifs <;> rfl
          · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        C_eq_left := by
          ext v u
          have heq := Fintype.card_congr (pathLastEquiv u v)
          simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod] at heq
          have hpl : Fintype.card (PLift (u = v)) = if v = u then 1 else 0 := by
            by_cases h : v = u
            · subst h; simp
            · have : IsEmpty (PLift (u = v)) := ⟨fun x => h x.1.symm⟩; simp [h]
          rw [hpl] at heq
          have h2 : (Fintype.card (Quiver.Path u v) : ℤ) =
              ((if v = u then 1 else 0 : ℕ) : ℤ) +
              ∑ j : W, (Fintype.card (Quiver.Path u j) : ℤ) * (Fintype.card (j ⟶ v) : ℤ) := by
            exact_mod_cast heq
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
          change (Fintype.card (Quiver.Path u v) : ℤ) =
            (if v = u then 1 else 0) + ∑ j : W, (Fintype.card (j ⟶ v) : ℤ) * (Fintype.card (Quiver.Path u j) : ℤ)
          rw [h2]; congr 1
          · split_ifs <;> rfl
          · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        acyc := fun i j h1 h2 => by
          by_contra hij
          simp only [C, Matrix.of_apply, Nat.cast_pos, Fintype.card_pos_iff] at h1 h2
          obtain ⟨p1⟩ := h1; obtain ⟨p2⟩ := h2
          have h0 := hAcyc j (p1.comp p2)
          rw [Quiver.Path.length_comp] at h0
          cases p1 with
          | nil => exact hij rfl
          | cons _ _ => simp at h0
        conn := fun i j => by
          rcases (Quiver.WeaklyConnectedComponent.eq i j).mp (hConn i j) with ⟨sp⟩
          have hwalk : ∀ {a b : W}, @Quiver.Path (Quiver.Symmetrify W) _ a b →
              Relation.ReflTransGen (fun x y => 0 < E y x ∨ 0 < E x y) a b := by
            intro a b p; induction p with
            | nil => exact .refl
            | cons _ step ih =>
              refine ih.tail ?_
              rcases step with fwd | bwd
              · left; simp only [E, Matrix.of_apply, Nat.cast_pos, Fintype.card_pos_iff]; exact ⟨fwd⟩
              · right; simp only [E, Matrix.of_apply, Nat.cast_pos, Fintype.card_pos_iff]; exact ⟨bwd⟩
          exact hwalk sp }
  have hMat_linv : (1 - E) * C = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul]; exact sub_eq_iff_eq_add.mpr hMat.C_eq_left
  have hB2 : ((1 - E) * Cᵀ) * ((1 - E) * Cᵀ) = -Mo364303Part1.permMat σ.symm := by
    have h1 := congrArg ((1 - E) * ·) hCperm
    rw [← Matrix.mul_assoc, hMat_linv, Matrix.one_mul, Matrix.mul_neg] at h1
    have h2 : (1 - E) * (Cᵀ * (1 - E) * Cᵀ) = ((1 - E) * Cᵀ) * ((1 - E) * Cᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h2] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  rcases hMat.classify hB2 with ⟨e, hSink⟩ | ⟨e, hSrc⟩
  · left
    let e' : W ≃ A3Sink := e
    refine ⟨e', fun u v => ⟨Fintype.equivOfCardEq ?_⟩⟩
    have h1 := hSink u v; simp only [E, Matrix.of_apply] at h1
    have h2 : (@Fintype.card (e' u ⟶ e' v) (instFintypeHomA3Sink (e' u) (e' v)) : ℤ) =
        if ((e u).1 = 0 ∧ (e v).1 = 1) ∨ ((e u).1 = 2 ∧ (e v).1 = 1) then 1 else 0 := by
      by_cases h : ((e u).1 = 0 ∧ (e v).1 = 1) ∨ ((e u).1 = 2 ∧ (e v).1 = 1)
      · rw [if_pos h]
        have : Unique (e' u ⟶ e' v) := cast (congrArg Unique (if_pos h)).symm inferInstance
        exact congrArg Nat.cast (@Fintype.card_unique _ this _)
      · rw [if_neg h]
        have : IsEmpty (e' u ⟶ e' v) := cast (congrArg IsEmpty (if_neg h)).symm inferInstance
        exact congrArg Nat.cast (@Fintype.card_eq_zero _ _ this)
    exact Nat.cast_injective (R := ℤ) (h1.trans h2.symm)
  · right
    let e' : W ≃ A3Source := e
    refine ⟨e', fun u v => ⟨Fintype.equivOfCardEq ?_⟩⟩
    have h1 := hSrc u v; simp only [E, Matrix.of_apply] at h1
    have h2 : (@Fintype.card (e' u ⟶ e' v) (instFintypeHomA3Source (e' u) (e' v)) : ℤ) =
        if ((e u).1 = 1 ∧ (e v).1 = 0) ∨ ((e u).1 = 1 ∧ (e v).1 = 2) then 1 else 0 := by
      by_cases h : ((e u).1 = 1 ∧ (e v).1 = 0) ∨ ((e u).1 = 1 ∧ (e v).1 = 2)
      · rw [if_pos h]
        have : Unique (e' u ⟶ e' v) := cast (congrArg Unique (if_pos h)).symm inferInstance
        exact congrArg Nat.cast (@Fintype.card_unique _ this _)
      · rw [if_neg h]
        have : IsEmpty (e' u ⟶ e' v) := cast (congrArg IsEmpty (if_neg h)).symm inferInstance
        exact congrArg Nat.cast (@Fintype.card_eq_zero _ _ this)
    exact Nat.cast_injective (R := ℤ) (h1.trans h2.symm)
end NecessityTail


/-! ## Section 6: Weakly connected components, explicit `A3Sink`/`A3Source` sufficiency, & `main` -/

section ComponentsAndSufficiency

lemma wcc_eq_of_hom {V : Type} [Quiver.{0, 0} V] {u v : V} (a : u ⟶ v) :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v :=
  (Quiver.WeaklyConnectedComponent.eq u v).mpr ⟨Quiver.Path.nil.cons (Sum.inl a)⟩

lemma wcc_eq_of_path {V : Type} [Quiver.{0, 0} V] {u v : V} (p : Quiver.Path u v) :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v := by
  induction p with
  | nil => rfl
  | cons p' a ih => exact ih.trans (wcc_eq_of_hom a)

def liftCompPath {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v : V} (p : Quiver.Path u v) (hu : Quiver.WeaklyConnectedComponent.mk u = c)
    (hv : Quiver.WeaklyConnectedComponent.mk v = c) :
    @Quiver.Path (ComponentVertex V c) _ ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact .nil
  | @cons w _ p' a ih =>
    exact (ih ((wcc_eq_of_hom a).trans hv)).cons a

def mapCompPath {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v : ComponentVertex V c} (p : Quiver.Path u v) : Quiver.Path u.1 v.1 := by
  induction p with
  | nil => exact .nil
  | cons p' a ih => exact ih.cons a

lemma mapCompPath_lift {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v : V} (p : Quiver.Path u v) (hu : Quiver.WeaklyConnectedComponent.mk u = c)
    (hv : Quiver.WeaklyConnectedComponent.mk v = c) :
    mapCompPath (liftCompPath p hu hv) = p := by
  induction p with
  | nil => rfl
  | cons p' a ih => change (mapCompPath (liftCompPath p' _ _)).cons a = _; rw [ih]

lemma liftCompPath_map {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v : ComponentVertex V c} (p : Quiver.Path u v) :
    liftCompPath (mapCompPath p) u.2 v.2 = p := by
  induction p with
  | nil => rfl
  | cons p' a ih => change (liftCompPath (mapCompPath p') _ _).cons a = _; rw [ih]

lemma mapCompPath_comp {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v w : ComponentVertex V c} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    mapCompPath (p.comp q) = (mapCompPath p).comp (mapCompPath q) := by
  induction q with
  | nil => rfl
  | cons q' a ih => change (mapCompPath (p.comp q')).cons a = ((mapCompPath p).comp (mapCompPath q')).cons a; rw [ih]

lemma liftCompPath_comp {V : Type} [Quiver.{0, 0} V] {c : Quiver.WeaklyConnectedComponent V}
    {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w)
    (hu : Quiver.WeaklyConnectedComponent.mk u = c)
    (hv : Quiver.WeaklyConnectedComponent.mk v = c)
    (hw : Quiver.WeaklyConnectedComponent.mk w = c) :
    liftCompPath (p.comp q) hu hw = (liftCompPath p hu hv).comp (liftCompPath q hv hw) := by
  induction q with
  | nil => rfl
  | @cons w' _ q' a ih => exact congrArg (fun r => r.cons (show (⟨w', (wcc_eq_of_path (Quiver.Path.nil.cons a)).trans hw⟩ : ComponentVertex V c) ⟶ ⟨_, hw⟩ from a)) (ih _)

lemma isAcyclic_component {V : Type} [Quiver.{0, 0} V] (hAcyc : IsAcyclic V)
    (c : Quiver.WeaklyConnectedComponent V) : IsAcyclic (ComponentVertex V c) := by
  intro u p
  have hlen : ∀ {a b : ComponentVertex V c} (q : Quiver.Path a b),
      (mapCompPath q).length = q.length := by
    intro a b q; induction q with
    | nil => rfl
    | cons _ _ ih => exact congrArg (· + 1) ih
  exact (hlen p).symm.trans (hAcyc u.1 (mapCompPath p))

lemma component_connected {V : Type} [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) (u v : ComponentVertex V c) :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v := by
  have h :=
    (Quiver.WeaklyConnectedComponent.eq u.1 v.1).mp (u.2.trans v.2.symm)
  rcases h with ⟨sp⟩
  have hlift : ∀ {a b : V} (p : @Quiver.Path (Quiver.Symmetrify V) _ a b)
      (ha : Quiver.WeaklyConnectedComponent.mk a = c)
      (hb : Quiver.WeaklyConnectedComponent.mk b = c),
      @Quiver.Path (Quiver.Symmetrify (ComponentVertex V c)) _ ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro _ _; exact .nil
    | @cons w _ p' step ih =>
      intro ha hb
      rcases step with fwd | bwd
      · exact (ih ha ((wcc_eq_of_hom fwd).trans hb)).cons (Sum.inl fwd)
      · exact (ih ha ((wcc_eq_of_hom bwd).symm.trans hb)).cons (Sum.inr bwd)
  exact (Quiver.WeaklyConnectedComponent.eq u v).mpr ⟨hlift sp u.2 v.2⟩

lemma component_nonempty {V : Type} [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : Nonempty (ComponentVertex V c) :=
  @Quot.ind _ _ (fun c => Nonempty (ComponentVertex V c)) (fun v => ⟨⟨v, rfl⟩⟩) c

noncomputable instance wccFintype (V : Type) [Fintype V] [Quiver.{0, 0} V] :
    Fintype (Quiver.WeaklyConnectedComponent V) := by
  have : Finite (Quiver.WeaklyConnectedComponent V) :=
    Finite.of_surjective (Quiver.WeaklyConnectedComponent.mk : V → _) (Quot.ind fun v => ⟨v, rfl⟩)
  exact Fintype.ofFinite _

noncomputable instance compFintype (V : Type) [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : Fintype (ComponentVertex V c) := by
  letI : DecidableEq (Quiver.WeaklyConnectedComponent V) := Classical.decEq _
  exact Subtype.fintype fun v => Quiver.WeaklyConnectedComponent.mk v = c

instance compHomFintype (V : Type) [Quiver.{0, 0} V] [∀ u v : V, Fintype (u ⟶ v)]
    (c : Quiver.WeaklyConnectedComponent V) (u v : ComponentVertex V c) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (u.1 ⟶ v.1))

/-- Restrict and include `PAlg` on a weakly connected component `c`. -/
noncomputable def compPAlgProj {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : PAlg k V →ₐ[k] PAlg k (ComponentVertex V c) := by
  classical
  let toL : PAlg k V →ₗ[k] PAlg k (ComponentVertex V c) :=
    Finsupp.lsum k fun p : QPath V =>
      { toFun := fun a =>
          if h : Quiver.WeaklyConnectedComponent.mk p.src = c then
            pSingle ⟨⟨p.src, h⟩, ⟨p.tgt, (wcc_eq_of_path p.path).symm.trans h⟩,
              liftCompPath p.path h ((wcc_eq_of_path p.path).symm.trans h)⟩ a
          else 0
        map_add' := fun a b => by split_ifs <;> simp
        map_smul' := fun d a => by split_ifs <;> simp }
  have hs : ∀ (p : QPath V) (a : k), toL (pSingle p a) =
      if h : Quiver.WeaklyConnectedComponent.mk p.src = c then
        pSingle ⟨⟨p.src, h⟩, ⟨p.tgt, (wcc_eq_of_path p.path).symm.trans h⟩,
          liftCompPath p.path h ((wcc_eq_of_path p.path).symm.trans h)⟩ a
      else 0 := fun p a => Finsupp.lsum_single _ _ p a
  have hone : toL 1 = 1 := by
    change toL (∑ v : V, pVert v) = ∑ w : ComponentVertex V c, pVert w
    rw [map_sum]; simp_rw [pVert, hs]
    classical
    have hbij : (∑ w : ComponentVertex V c, pSingle (k := k) ⟨w, w, .nil⟩ 1) =
        ∑ x ∈ Finset.univ.filter (fun x : V => Quiver.WeaklyConnectedComponent.mk x = c),
          if h : Quiver.WeaklyConnectedComponent.mk x = c then
            pSingle ⟨⟨x, h⟩, ⟨x, h⟩, liftCompPath .nil h h⟩ 1 else 0 :=
      Finset.sum_bij' (fun (w : ComponentVertex V c) _ => w.1)
        (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ => rfl)
        (fun _ _ => rfl)
        (fun w _ => by rw [dif_pos w.2]; rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : Quiver.WeaklyConnectedComponent.mk x = c
    · rw [if_pos h, dif_pos h]
    · rw [if_neg h, dif_neg h]
  have hmul : ∀ x y : PAlg k V, toL (x * y) = toL x * toL y := fun x y => by
    refine palg_ind (motive := fun x => toL (x * y) = toL x * toL y) (by simp only [zero_mul, map_zero])
      (fun a b h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) (fun p₁ a₁ => ?_) x
    refine palg_ind (motive := fun y => toL (pSingle p₁ a₁ * y) = toL (pSingle p₁ a₁) * toL y) (by simp only [mul_zero, map_zero])
      (fun a b h₁ h₂ => by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) (fun p₂ a₂ => ?_) y
    rcases p₁ with ⟨u₁, v₁, α₁⟩; rcases p₂ with ⟨u₂, v₂, α₂⟩
    change toL (palgMul _ _) = palgMul (toL _) (toL _)
    rw [palgMul_single_single, map_smul, hs, hs]
    by_cases h12 : v₂ = u₁
    · subst h12
      simp only [qpathMul, dite_true, hs]
      by_cases hc : Quiver.WeaklyConnectedComponent.mk u₂ = c
      · have hc1 : Quiver.WeaklyConnectedComponent.mk v₂ = c :=
          (wcc_eq_of_path α₂).symm.trans hc
        simp only [hc, hc1, dite_true, palgMul_single_single, qpathMul, smul_pSingle, mul_one,
          liftCompPath_comp _ _ hc hc1]
      · have hc1 : Quiver.WeaklyConnectedComponent.mk v₂ ≠ c :=
          fun h => hc ((wcc_eq_of_path α₂).trans h)
        simp [hc, hc1, palgMul_zero_left]
    · simp only [qpathMul, h12, dite_false, map_zero, smul_zero]
      by_cases hc1 : Quiver.WeaklyConnectedComponent.mk u₁ = c <;>
        by_cases hc2 : Quiver.WeaklyConnectedComponent.mk u₂ = c
      · simp only [hc1, hc2, dite_true, palgMul_single_single, qpathMul]
        have : (⟨v₂, (wcc_eq_of_path α₂).symm.trans hc2⟩ : ComponentVertex V c) ≠ ⟨u₁, hc1⟩ :=
          fun h => h12 (congrArg Subtype.val h)
        simp [this]
      · simp [hc1, hc2, palgMul_zero_right]
      · simp [hc1, hc2, palgMul_zero_left]
      · simp [hc1, hc2, palgMul_zero_left]
  exact AlgHom.ofLinearMap toL hone hmul

noncomputable def compPAlgIncl {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : PAlg k (ComponentVertex V c) →ₗ[k] PAlg k V :=
  Finsupp.lsum k fun p : QPath (ComponentVertex V c) =>
    { toFun := fun a => pSingle ⟨p.src.1, p.tgt.1, mapCompPath p.path⟩ a
      map_add' := fun _ _ => pSingle_add _ _ _
      map_smul' := fun r a => (smul_pSingle r _ a).symm }

lemma compPAlgIncl_mul {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) (x y : PAlg k (ComponentVertex V c)) :
    compPAlgIncl c (x * y) = compPAlgIncl c x * compPAlgIncl c y := by
  refine palg_ind (motive := fun x => compPAlgIncl c (x * y) = compPAlgIncl c x * compPAlgIncl c y) (by simp only [zero_mul, map_zero])
    (fun a b h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) (fun p₁ a₁ => ?_) x
  refine palg_ind (motive := fun y => compPAlgIncl c (pSingle p₁ a₁ * y) = compPAlgIncl c (pSingle p₁ a₁) * compPAlgIncl c y) (by simp only [mul_zero, map_zero])
    (fun a b h₁ h₂ => by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) (fun p₂ a₂ => ?_) y
  rcases p₁ with ⟨u₁, v₁, α₁⟩; rcases p₂ with ⟨u₂, v₂, α₂⟩
  change compPAlgIncl c (palgMul _ _) = palgMul (compPAlgIncl c _) (compPAlgIncl c _)
  have hs : ∀ (p : QPath (ComponentVertex V c)) (a : k),
      compPAlgIncl (k := k) c (pSingle p a) = pSingle ⟨p.src.1, p.tgt.1, mapCompPath p.path⟩ a :=
    fun p a => Finsupp.lsum_single _ _ p a
  rw [palgMul_single_single, map_smul, hs, hs, palgMul_single_single]
  congr 1
  by_cases h : v₂ = u₁
  · subst h; simp [qpathMul, hs, mapCompPath_comp]
  · have hv : v₂.1 ≠ u₁.1 := fun heq => h (Subtype.ext heq)
    simp [qpathMul, h, hv]

lemma compPAlgIncl_orth {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    {c₁ c₂ : Quiver.WeaklyConnectedComponent V} (hne : c₁ ≠ c₂)
    (x : PAlg k (ComponentVertex V c₁)) (y : PAlg k (ComponentVertex V c₂)) :
    compPAlgIncl c₁ x * compPAlgIncl c₂ y = 0 := by
  refine palg_ind (motive := fun x => compPAlgIncl c₁ x * compPAlgIncl c₂ y = 0) (by simp only [map_zero, zero_mul])
    (fun a b h₁ h₂ => by rw [map_add, add_mul, h₁, h₂, add_zero]) (fun p₁ a₁ => ?_) x
  refine palg_ind (motive := fun y => compPAlgIncl c₁ (pSingle p₁ a₁) * compPAlgIncl c₂ y = 0) (by simp only [map_zero, mul_zero])
    (fun a b h₁ h₂ => by rw [map_add, mul_add, h₁, h₂, add_zero]) (fun p₂ a₂ => ?_) y
  have hs : ∀ c (p : QPath (ComponentVertex V c)) (a : k),
      compPAlgIncl (k := k) c (pSingle p a) = pSingle ⟨p.src.1, p.tgt.1, mapCompPath p.path⟩ a :=
    fun _ p a => Finsupp.lsum_single _ _ p a
  rw [hs, hs]; change palgMul _ _ = 0
  rw [palgMul_single_single]
  have : p₂.tgt.1 ≠ p₁.src.1 := fun heq => hne (p₁.src.2.symm.trans (heq ▸ p₂.tgt.2))
  simp [qpathMul, this]

lemma compPAlgProj_incl {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) (x : PAlg k (ComponentVertex V c)) :
    compPAlgProj c (compPAlgIncl c x) = x := by
  classical
  exact palg_ind (motive := fun x => compPAlgProj c (compPAlgIncl c x) = x) (by rw [map_zero, map_zero])
    (fun a b h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
    (fun ⟨u, v, p⟩ a => by
      have hi : compPAlgIncl c (pSingle (k := k) ⟨u, v, p⟩ a) = pSingle ⟨u.1, v.1, mapCompPath p⟩ a := Finsupp.lsum_single _ _ _ _
      have hs : compPAlgProj c (pSingle (k := k) ⟨u.1, v.1, mapCompPath p⟩ a) =
          if hu : Quiver.WeaklyConnectedComponent.mk u.1 = c then
            pSingle ⟨⟨u.1, hu⟩, ⟨v.1, (wcc_eq_of_path (mapCompPath p)).symm.trans hu⟩,
              liftCompPath (mapCompPath p) hu ((wcc_eq_of_path (mapCompPath p)).symm.trans hu)⟩ a
          else 0 := Finsupp.sum_single_index (map_zero _)
      rw [hi, hs, dif_pos u.2]; simp [liftCompPath_map]) x

lemma compPAlgProj_incl_ne {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    {c₁ c₂ : Quiver.WeaklyConnectedComponent V} (hne : c₁ ≠ c₂)
    (x : PAlg k (ComponentVertex V c₁)) :
    compPAlgProj c₂ (compPAlgIncl c₁ x) = 0 :=
  by
  classical
  exact palg_ind (motive := fun x => compPAlgProj c₂ (compPAlgIncl c₁ x) = 0) (by rw [map_zero, map_zero])
    (fun a b h₁ h₂ => by rw [map_add, map_add, h₁, h₂, add_zero])
    (fun ⟨u, v, p⟩ a => by
      have hi : compPAlgIncl c₁ (pSingle (k := k) ⟨u, v, p⟩ a) = pSingle ⟨u.1, v.1, mapCompPath p⟩ a := Finsupp.lsum_single _ _ _ _
      have hs : compPAlgProj c₂ (pSingle (k := k) ⟨u.1, v.1, mapCompPath p⟩ a) =
          if hu : Quiver.WeaklyConnectedComponent.mk u.1 = c₂ then
            pSingle ⟨⟨u.1, hu⟩, ⟨v.1, (wcc_eq_of_path (mapCompPath p)).symm.trans hu⟩,
              liftCompPath (mapCompPath p) hu ((wcc_eq_of_path (mapCompPath p)).symm.trans hu)⟩ a
          else 0 := Finsupp.sum_single_index (map_zero _)
      rw [hi, hs, dif_neg (u.2.trans_ne hne)]) x

lemma compPAlg_sum {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V] (x : PAlg k V) :
    ∑ c : Quiver.WeaklyConnectedComponent V, compPAlgIncl c (compPAlgProj c x) = x := by
  classical
  refine palg_ind (motive := fun x => ∑ c : Quiver.WeaklyConnectedComponent V, compPAlgIncl c (compPAlgProj c x) = x) (by simp only [map_zero, Finset.sum_const_zero])
    (fun a b h₁ h₂ => by simp only [map_add, Finset.sum_add_distrib, h₁, h₂])
    (fun ⟨u, v, p⟩ a => by
      rw [Finset.sum_eq_single (Quiver.WeaklyConnectedComponent.mk u)]
      · have hp : compPAlgProj (Quiver.WeaklyConnectedComponent.mk u) (pSingle ⟨u, v, p⟩ a) =
            pSingle ⟨⟨u, rfl⟩, ⟨v, (wcc_eq_of_path p).symm⟩,
              liftCompPath p rfl (wcc_eq_of_path p).symm⟩ a := by
          have hs : compPAlgProj (Quiver.WeaklyConnectedComponent.mk u) (pSingle (k := k) ⟨u, v, p⟩ a) =
              if hu : Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk u then
                pSingle ⟨⟨u, hu⟩, ⟨v, (wcc_eq_of_path p).symm.trans hu⟩,
                  liftCompPath p hu ((wcc_eq_of_path p).symm.trans hu)⟩ a
              else 0 := Finsupp.sum_single_index (map_zero _)
          rw [hs, dif_pos rfl]
        have hs2 : compPAlgIncl (Quiver.WeaklyConnectedComponent.mk u)
            (pSingle (k := k) ⟨⟨u, rfl⟩, ⟨v, (wcc_eq_of_path p).symm⟩,
              liftCompPath p rfl (wcc_eq_of_path p).symm⟩ a) =
            pSingle ⟨u, v, mapCompPath (liftCompPath p rfl (wcc_eq_of_path p).symm)⟩ a :=
          Finsupp.lsum_single _ _ _ _
        rw [hp, hs2, mapCompPath_lift]
      · intro c _ hne
        have hp : compPAlgProj c (pSingle (k := k) ⟨u, v, p⟩ a) = 0 := by
          change Finsupp.lsum k _ (Finsupp.single (⟨u, v, p⟩ : QPath V) a) = 0; rw [Finsupp.lsum_single]; dsimp only
          exact dif_neg hne.symm
        rw [hp, map_zero]
      · simp) x

lemma compPAlg_mul_incl_one {k V : Type} [Field k] [Fintype V] [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) (x : PAlg k V) :
    compPAlgIncl c 1 * x = compPAlgIncl c (compPAlgProj c x) ∧
    x * compPAlgIncl c 1 = compPAlgIncl c (compPAlgProj c x) := by
  classical
  constructor
  · conv_lhs => rw [← compPAlg_sum x, Finset.mul_sum]
    rw [Finset.sum_eq_single c]
    · rw [← compPAlgIncl_mul, one_mul]
    · intro c' _ hne; exact compPAlgIncl_orth hne.symm _ _
    · simp
  · conv_lhs => rw [← compPAlg_sum x, Finset.sum_mul]
    rw [Finset.sum_eq_single c]
    · rw [← compPAlgIncl_mul, mul_one]
    · intro c' _ hne; exact compPAlgIncl_orth hne _ _
    · simp

/-- Componentwise decomposition of `BarTau k V ≃+ ∀ c, BarTau k (ComponentVertex V c)`. -/
def idx1CompTo {V : Type} [Quiver.{0, 0} V] (c : Quiver.WeaklyConnectedComponent V)
    (t : Idx1 (ComponentVertex V c)) : Idx1 V :=
  ⟨t.u.1, t.v.1, t.r.1, t.q.1, t.a, mapCompPath t.p, mapCompPath t.π⟩

lemma idx1_same_comp {V : Type} [Quiver.{0, 0} V] (t : Idx1 V) :
    let c := Quiver.WeaklyConnectedComponent.mk t.u
    Quiver.WeaklyConnectedComponent.mk t.v = c ∧
    Quiver.WeaklyConnectedComponent.mk t.r = c ∧
    Quiver.WeaklyConnectedComponent.mk t.q = c :=
  ⟨(wcc_eq_of_hom t.a).symm,
   (wcc_eq_of_path t.p).trans (wcc_eq_of_hom t.a).symm,
   (wcc_eq_of_path t.π).symm⟩

noncomputable def barTauCompEquiv {k V : Type} [Field k] [Fintype V] [DecidableEq V]
    [Quiver.{0, 0} V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] :
    { e : BarTau k V ≃+ (∀ c : Quiver.WeaklyConnectedComponent V,
        BarTau k (ComponentVertex V c)) //
      (∀ (f : BarTau k V) (c : Quiver.WeaklyConnectedComponent V)
         (t : Idx1 (ComponentVertex V c)), (e f c).1 t = f.1 (idx1CompTo c t)) ∧
      (∀ (x : PAlg k V) (f : BarTau k V) (c : Quiver.WeaklyConnectedComponent V)
         (t : Idx1 (ComponentVertex V c)),
        barTauLAct x f.1 (idx1CompTo c t) = barTauLAct (compPAlgProj c x) (e f c).1 t) ∧
      (∀ (y : PAlg k V) (f : BarTau k V) (c : Quiver.WeaklyConnectedComponent V)
         (t : Idx1 (ComponentVertex V c)),
        barTauRAct y f.1 (idx1CompTo c t) = barTauRAct (compPAlgProj c y) (e f c).1 t) } := by
  classical
  have hto_mem : ∀ (f : BarTau k V) (c : Quiver.WeaklyConnectedComponent V),
      (f.1 ∘ idx1CompTo c) ∈ LinearMap.ker (barDualFunc (k := k) (V := ComponentVertex V c)) :=
    fun f c => by
      rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Function.comp_apply,
        idx1CompTo]
      have hf0 := congrFun (LinearMap.mem_ker.mp f.2)
        ⟨si.1, sr.1, sq.1, mapCompPath sp, mapCompPath sπ⟩
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hf0
      have h1 : (∑ u : ComponentVertex V c, ∑ a : u ⟶ si,
          f.1 ⟨u.1, si.1, sr.1, sq.1, a, mapCompPath sp,
            mapCompPath ((Quiver.Path.nil.cons a).comp sπ)⟩) =
          ∑ u : V, ∑ a : u ⟶ si.1,
            f.1 ⟨u, si.1, sr.1, sq.1, a, mapCompPath sp,
              (Quiver.Path.nil.cons a).comp (mapCompPath sπ)⟩ := by
        symm
        have hsplit : ∀ u : V, (∑ a : u ⟶ si.1,
            f.1 ⟨u, si.1, sr.1, sq.1, a, mapCompPath sp,
              (Quiver.Path.nil.cons a).comp (mapCompPath sπ)⟩) =
            if Quiver.WeaklyConnectedComponent.mk u = c then
              ∑ a : u ⟶ si.1, f.1 ⟨u, si.1, sr.1, sq.1, a, mapCompPath sp,
                (Quiver.Path.nil.cons a).comp (mapCompPath sπ)⟩
            else 0 := fun u => by
          by_cases hu : Quiver.WeaklyConnectedComponent.mk u = c
          · rw [if_pos hu]
          · rw [if_neg hu]; exact Finset.sum_eq_zero fun a _ =>
              False.elim (hu ((wcc_eq_of_hom a).trans si.2))
        rw [Finset.sum_congr rfl fun x _ => hsplit x, ← Finset.sum_filter]
        refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by cases h; rfl)
          (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          (fun u _ => Finset.sum_congr rfl fun a _ => by rw [mapCompPath_comp]; rfl)
      have h2 : (∑ v : ComponentVertex V c, ∑ a : si ⟶ v,
          f.1 ⟨si.1, v.1, sr.1, sq.1, a, mapCompPath (sp.cons a), mapCompPath sπ⟩) =
          ∑ v : V, ∑ a : si.1 ⟶ v,
            f.1 ⟨si.1, v, sr.1, sq.1, a, (mapCompPath sp).cons a, mapCompPath sπ⟩ := by
        symm
        have hsplit : ∀ v : V, (∑ a : si.1 ⟶ v,
            f.1 ⟨si.1, v, sr.1, sq.1, a, (mapCompPath sp).cons a, mapCompPath sπ⟩) =
            if Quiver.WeaklyConnectedComponent.mk v = c then
              ∑ a : si.1 ⟶ v, f.1 ⟨si.1, v, sr.1, sq.1, a, (mapCompPath sp).cons a, mapCompPath sπ⟩
            else 0 := fun v => by
          by_cases hv : Quiver.WeaklyConnectedComponent.mk v = c
          · rw [if_pos hv]
          · rw [if_neg hv]; exact Finset.sum_eq_zero fun a _ =>
              False.elim (hv ((wcc_eq_of_hom a).symm.trans si.2))
        rw [Finset.sum_congr rfl fun x _ => hsplit x, ← Finset.sum_filter]
        refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by cases h; rfl)
          (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, h2, hf0]
  let fromFun : (∀ c, BarTau k (ComponentVertex V c)) → Idx1 V → k := fun g t =>
    let c := Quiver.WeaklyConnectedComponent.mk t.u
    have hc := idx1_same_comp t
    (g c).1 ⟨⟨t.u, rfl⟩, ⟨t.v, hc.1⟩, ⟨t.r, hc.2.1⟩, ⟨t.q, hc.2.2⟩, t.a,
      liftCompPath t.p hc.2.1 hc.1, liftCompPath t.π rfl hc.2.2⟩
  have hfrom_mem : ∀ g, fromFun g ∈ LinearMap.ker (barDualFunc (k := k) (V := V)) := fun g => by
    rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    set c := Quiver.WeaklyConnectedComponent.mk si
    have hsr : Quiver.WeaklyConnectedComponent.mk sr = c := wcc_eq_of_path sp
    have hsq : Quiver.WeaklyConnectedComponent.mk sq = c := (wcc_eq_of_path sπ).symm
    have hg0 := congrFun (LinearMap.mem_ker.mp (g c).2)
      ⟨⟨si, rfl⟩, ⟨sr, hsr⟩, ⟨sq, hsq⟩, liftCompPath sp hsr rfl, liftCompPath sπ rfl hsq⟩
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hg0
    have h1 : (∑ u : V, ∑ a : u ⟶ si,
        fromFun g ⟨u, si, sr, sq, a, sp, (Quiver.Path.nil.cons a).comp sπ⟩) =
        ∑ u : ComponentVertex V c, ∑ a : u ⟶ ⟨si, rfl⟩,
          (g c).1 ⟨u, ⟨si, rfl⟩, ⟨sr, hsr⟩, ⟨sq, hsq⟩, a, liftCompPath sp hsr rfl,
            (Quiver.Path.nil.cons a).comp (liftCompPath sπ rfl hsq)⟩ := by
      have hterm : ∀ (u : V) (a : u ⟶ si) (hu : Quiver.WeaklyConnectedComponent.mk u = c),
          fromFun g ⟨u, si, sr, sq, a, sp, (Quiver.Path.nil.cons a).comp sπ⟩ =
            (g c).1 ⟨⟨u, hu⟩, ⟨si, rfl⟩, ⟨sr, hsr⟩, ⟨sq, hsq⟩, a, liftCompPath sp hsr rfl,
              (Quiver.Path.nil.cons (show (⟨u, hu⟩ : ComponentVertex V c) ⟶ ⟨si, rfl⟩ from a)).comp
                (liftCompPath sπ rfl hsq)⟩ := fun u a hu => by
        have hgen : ∀ (c' : Quiver.WeaklyConnectedComponent V) (hu' : Quiver.WeaklyConnectedComponent.mk u = c')
            (hi' : Quiver.WeaklyConnectedComponent.mk si = c') (hr' : Quiver.WeaklyConnectedComponent.mk sr = c')
            (hq' : Quiver.WeaklyConnectedComponent.mk sq = c'),
            fromFun g ⟨u, si, sr, sq, a, sp, (Quiver.Path.nil.cons a).comp sπ⟩ =
              (g c').1 ⟨⟨u, hu'⟩, ⟨si, hi'⟩, ⟨sr, hr'⟩, ⟨sq, hq'⟩, a, liftCompPath sp hr' hi',
                (Quiver.Path.nil.cons (show (⟨u, hu'⟩ : ComponentVertex V c') ⟶ ⟨si, hi'⟩ from a)).comp
                  (liftCompPath sπ hi' hq')⟩ := by
          rintro _ rfl hi' hr' hq'; dsimp only [fromFun]
          exact congrArg (g (Quiver.WeaklyConnectedComponent.mk u)).1 (by congr 1; exact liftCompPath_comp (Quiver.Path.nil.cons a) sπ rfl hi' hq')
        exact hgen c hu rfl hsr hsq
      have hsplit : ∀ u : V, (∑ a : u ⟶ si,
          fromFun g ⟨u, si, sr, sq, a, sp, (Quiver.Path.nil.cons a).comp sπ⟩) =
          if Quiver.WeaklyConnectedComponent.mk u = c then
            ∑ a : u ⟶ si, fromFun g ⟨u, si, sr, sq, a, sp, (Quiver.Path.nil.cons a).comp sπ⟩
          else 0 := fun u => by
        by_cases hu : Quiver.WeaklyConnectedComponent.mk u = c
        · rw [if_pos hu]
        · rw [if_neg hu]; exact Finset.sum_eq_zero fun a _ => False.elim (hu (wcc_eq_of_hom a))
      rw [Finset.sum_congr rfl fun x _ => hsplit x, ← Finset.sum_filter]
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by cases h; rfl)
        (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
        (fun u hu => Finset.sum_congr rfl fun a _ => hterm u a (Finset.mem_filter.mp hu).2)
    have h2 : (∑ v : V, ∑ a : si ⟶ v, fromFun g ⟨si, v, sr, sq, a, sp.cons a, sπ⟩) =
        ∑ v : ComponentVertex V c, ∑ a : (⟨si, rfl⟩ : ComponentVertex V c) ⟶ v,
          (g c).1 ⟨⟨si, rfl⟩, v, ⟨sr, hsr⟩, ⟨sq, hsq⟩, a,
            (liftCompPath sp hsr rfl).cons a, liftCompPath sπ rfl hsq⟩ := by
      have hsplit : ∀ v : V, (∑ a : si ⟶ v, fromFun g ⟨si, v, sr, sq, a, sp.cons a, sπ⟩) =
          if Quiver.WeaklyConnectedComponent.mk v = c then
            ∑ a : si ⟶ v, fromFun g ⟨si, v, sr, sq, a, sp.cons a, sπ⟩
          else 0 := fun v => by
        by_cases hv : Quiver.WeaklyConnectedComponent.mk v = c
        · rw [if_pos hv]
        · rw [if_neg hv]; exact Finset.sum_eq_zero fun a _ =>
            False.elim (hv (wcc_eq_of_hom a).symm)
      rw [Finset.sum_congr rfl fun x _ => hsplit x, ← Finset.sum_filter]
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by cases h; rfl)
        (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, h2, hg0]
  let e : BarTau k V ≃+ (∀ c, BarTau k (ComponentVertex V c)) :=
    { toFun := fun f c => ⟨f.1 ∘ idx1CompTo c, hto_mem f c⟩
      invFun := fun g => ⟨fromFun g, hfrom_mem g⟩
      map_add' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun ⟨tu, tv, tr, tq, ta, tp, tπ⟩ => by
        simp [fromFun, idx1CompTo, mapCompPath_lift])
      right_inv := fun g => funext fun c => Subtype.ext (funext fun
        ⟨⟨tu, hu⟩, ⟨tv, hv⟩, ⟨tr, hr⟩, ⟨tq, hq⟩, ta, tp, tπ⟩ => by
        dsimp only [fromFun, Function.comp_apply, idx1CompTo]
        cases hu; simp only [liftCompPath_map]; rfl) }
  refine ⟨e, fun _ _ _ => rfl, fun x f c t => ?_, fun y f c t => ?_⟩
  · refine palg_ind (motive := fun x => barTauLAct x f.1 (idx1CompTo c t) = barTauLAct (compPAlgProj c x) (e f c).1 t)
      (by rw [map_zero, barTauLAct_zero, barTauLAct_zero]; rfl)
      (fun a b h₁ h₂ => by
        rw [map_add, barTauLAct_add, barTauLAct_add, Pi.add_apply, Pi.add_apply, h₁, h₂])
      (fun ⟨r₁, r₂, α⟩ d => by
        rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        have hp : compPAlgProj c (pSingle (k := k) ⟨r₁, r₂, α⟩ d) =
            if hr₁ : Quiver.WeaklyConnectedComponent.mk r₁ = c then
              pSingle ⟨⟨r₁, hr₁⟩, ⟨r₂, (wcc_eq_of_path α).symm.trans hr₁⟩,
                liftCompPath α hr₁ ((wcc_eq_of_path α).symm.trans hr₁)⟩ d
            else 0 := Finsupp.sum_single_index (map_zero _)
        rw [hp]
        by_cases h : tr.1 = r₂
        · subst h
          have hr₁ : Quiver.WeaklyConnectedComponent.mk r₁ = c :=
            (wcc_eq_of_path α).trans tr.2
          rw [dif_pos hr₁]
          have htr : tr = ⟨tr.1, (wcc_eq_of_path α).symm.trans hr₁⟩ := rfl
          simp [barTauLAct, pSingle, barTauLActPath, idx1CompTo, e, mapCompPath_comp,
            mapCompPath_lift]
        · by_cases hr₁ : Quiver.WeaklyConnectedComponent.mk r₁ = c
          · rw [dif_pos hr₁]
            have hne : tr ≠ ⟨r₂, (wcc_eq_of_path α).symm.trans hr₁⟩ :=
              fun heq => h (congrArg Subtype.val heq)
            simp [barTauLAct, pSingle, barTauLActPath, idx1CompTo, h, hne]
          · rw [dif_neg hr₁, barTauLAct_zero, barTauLAct_single]
            simp [barTauLActPath, idx1CompTo, h]) x
  · refine palg_ind (motive := fun y => barTauRAct y f.1 (idx1CompTo c t) = barTauRAct (compPAlgProj c y) (e f c).1 t)
      (by rw [map_zero, barTauRAct_zero, barTauRAct_zero]; rfl)
      (fun a b h₁ h₂ => by
        rw [map_add, barTauRAct_add, barTauRAct_add, Pi.add_apply, Pi.add_apply, h₁, h₂])
      (fun ⟨q₁, q₂, β⟩ d => by
        rcases t with ⟨tu, tv, tr, tq, ta, tp, tπ⟩
        have hp : compPAlgProj c (pSingle (k := k) ⟨q₁, q₂, β⟩ d) =
            if hq₁ : Quiver.WeaklyConnectedComponent.mk q₁ = c then
              pSingle ⟨⟨q₁, hq₁⟩, ⟨q₂, (wcc_eq_of_path β).symm.trans hq₁⟩,
                liftCompPath β hq₁ ((wcc_eq_of_path β).symm.trans hq₁)⟩ d
            else 0 := Finsupp.sum_single_index (map_zero _)
        rw [hp]
        by_cases h : tq.1 = q₁
        · subst h
          rw [dif_pos tq.2]
          simp [barTauRAct, pSingle, barTauRActPath, idx1CompTo, e, mapCompPath_comp,
            mapCompPath_lift]
        · by_cases hq₁ : Quiver.WeaklyConnectedComponent.mk q₁ = c
          · rw [dif_pos hq₁]
            have hne : tq ≠ ⟨q₁, hq₁⟩ := fun heq => h (congrArg Subtype.val heq)
            simp [barTauRAct, pSingle, barTauRActPath, idx1CompTo, h, hne]
          · rw [dif_neg hq₁, barTauRAct_zero, barTauRAct_single]
            simp [barTauRActPath, idx1CompTo, h]) y

/-! ### Explicit `A3Sink` and `A3Source` sufficiency over every field `k` -/

lemma isAcyclic_a3Sink : IsAcyclic A3Sink := by
  intro v p
  cases p with
  | nil => rfl
  | @cons w _ p' a =>
    -- Every arrow in A3Sink ends at 1, and no arrow leaves 1!
    have hv1 : v.1 = 1 := by
      rcases v with ⟨iv, hv⟩; rcases w with ⟨iw, hw⟩
      have : iw = 0 ∨ iw = 1 ∨ iw = 2 := by omega
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases ‹iw = 0 ∨ iw = 1 ∨ iw = 2› with rfl | rfl | rfl <;>
        rcases ‹iv = 0 ∨ iv = 1 ∨ iv = 2› with rfl | rfl | rfl <;>
        first | rfl | exact a.elim
    have hno : ∀ {x : A3Sink} (q : Quiver.Path v x), q.length = 0 := by
      intro x q
      cases q with
      | nil => rfl
      | @cons y _ q' b =>
        exfalso
        have hstart : ∀ {z : A3Sink}, Quiver.Path v z → (z = v) ∨ ∃ t : A3Sink, Nonempty (v ⟶ t) := by
          intro z r; induction r with
          | nil => exact Or.inl rfl
          | @cons z' z'' _ c ih =>
            rcases ih with rfl | hex
            · exact Or.inr ⟨z'', ⟨c⟩⟩
            · exact Or.inr hex
        have ⟨t, ⟨c⟩⟩ : ∃ t : A3Sink, Nonempty (v ⟶ t) := by
          rcases hstart (q'.cons b) with _ | hex
          · rcases hstart q' with rfl | hex'
            · exact ⟨_, ⟨b⟩⟩
            · exact hex'
          · exact hex
        rcases v with ⟨iv, hv⟩; dsimp at hv1; subst hv1
        rcases t with ⟨it, ht⟩
        have : it = 0 ∨ it = 1 ∨ it = 2 := by omega
        rcases this with rfl | rfl | rfl <;> exact c.elim
    exact hno (p'.cons a)

/-- Classify every path in `A3Sink` (`0 --α--> 1 <--β-- 2`) explicitly! -/
abbrev a3v0 : A3Sink := (0 : Fin 3)
abbrev a3v1 : A3Sink := (1 : Fin 3)
abbrev a3v2 : A3Sink := (2 : Fin 3)
def a3val (x : A3Sink) : ℕ := x.1
@[simp] lemma a3val_v0 : a3val a3v0 = 0 := rfl
@[simp] lemma a3val_v1 : a3val a3v1 = 1 := rfl
@[simp] lemma a3val_v2 : a3val a3v2 = 2 := rfl
def a3SinkArr01 : @Quiver.Hom A3Sink instQuiverA3Sink a3v0 a3v1 := ()
def a3SinkArr21 : @Quiver.Hom A3Sink instQuiverA3Sink a3v2 a3v1 := ()

lemma a3Sink_hom_elim {u v : A3Sink} (a : u ⟶ v) :
    (u = a3v0 ∧ v = a3v1 ∧ HEq a a3SinkArr01) ∨
    (u = a3v2 ∧ v = a3v1 ∧ HEq a a3SinkArr21) := by
  rcases u with ⟨iu, hu⟩; rcases v with ⟨iv, hv⟩
  have h1 : iu = 0 ∨ iu = 1 ∨ iu = 2 := by omega
  have h2 : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact a.elim
  · exact Or.inl ⟨rfl, rfl, heq_of_eq (match a with | () => rfl)⟩
  · exact a.elim
  · exact a.elim
  · exact a.elim
  · exact a.elim
  · exact a.elim
  · exact Or.inr ⟨rfl, rfl, heq_of_eq (match a with | () => rfl)⟩
  · exact a.elim

lemma a3Sink_path_elim {u v : A3Sink} (p : Quiver.Path u v) :
    (∃ h : u = v, p = h ▸ .nil) ∨
    (∃ (_ : u = a3v0) (_ : v = a3v1),
      HEq p (Quiver.Path.nil.cons a3SinkArr01)) ∨
    (∃ (_ : u = a3v2) (_ : v = a3v1),
      HEq p (Quiver.Path.nil.cons a3SinkArr21)) := by
  cases p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons w _ p' a =>
    rcases a3Sink_hom_elim a with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩
    · cases eq_of_heq ha
      cases p' with
      | nil => exact Or.inr (Or.inl ⟨rfl, rfl, HEq.rfl⟩)
      | cons _ b => rcases a3Sink_hom_elim b with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> (have := congrArg Fin.val h; simp at this)
    · cases eq_of_heq ha
      cases p' with
      | nil => exact Or.inr (Or.inr ⟨rfl, rfl, HEq.rfl⟩)
      | cons _ b => rcases a3Sink_hom_elim b with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> (have := congrArg Fin.val h; simp at this)

/-- Explicit 5-dimensional left and right `PAlg k A3Sink`-module isomorphisms
`BarTau k A3Sink ≃+ PAlg k A3Sink` valid over EVERY field `k`! -/
lemma a3Sink_isos (k : Type) [Field k] :
    ∃ (eL eR : BarTau k A3Sink ≃+ PAlg k A3Sink),
      (∀ (x : PAlg k A3Sink) (f g : BarTau k A3Sink), g.1 = barTauLAct x f.1 → eL g = x * eL f) ∧
      (∀ (y : PAlg k A3Sink) (f g : BarTau k A3Sink), g.1 = barTauRAct y f.1 → eR g = eR f * y) := by
  let v0 : A3Sink := a3v0
  let v1 : A3Sink := a3v1
  let v2 : A3Sink := a3v2
  let α : v0 ⟶ v1 := a3SinkArr01
  let β : v2 ⟶ v1 := a3SinkArr21
  let pα : Quiver.Path v0 v1 := Quiver.Path.nil.cons α
  let pβ : Quiver.Path v2 v1 := Quiver.Path.nil.cons β
  -- The 5 basis indices of BarTau k A3Sink:
  let t_e0 : Idx1 A3Sink := ⟨v2, v1, v0, v2, β, pα, .nil⟩
  let t_e1 : Idx1 A3Sink := ⟨v0, v1, v1, v1, α, .nil, pα⟩
  let t_e1' : Idx1 A3Sink := ⟨v2, v1, v1, v1, β, .nil, pβ⟩
  let t_e2 : Idx1 A3Sink := ⟨v0, v1, v2, v0, α, pβ, .nil⟩
  let t_α  : Idx1 A3Sink := ⟨v2, v1, v1, v2, β, .nil, .nil⟩
  let t_β  : Idx1 A3Sink := ⟨v0, v1, v1, v0, α, .nil, .nil⟩
  -- Inverse map: build an element of BarTau k A3Sink from 5 scalars (c0, c1, c2, cα, cβ):
  have a3cases : ∀ x : A3Sink, x = v0 ∨ x = v1 ∨ x = v2 := fun ⟨i, hi⟩ => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have fne : ∀ {x y : A3Sink}, a3val x ≠ a3val y → x ≠ y :=
    fun h heq => h (congrArg a3val heq)
  have ine : ∀ {x y : Idx1 A3Sink},
      a3val x.u ≠ a3val y.u ∨ a3val x.r ≠ a3val y.r ∨ a3val x.q ≠ a3val y.q → x ≠ y := by
    rintro x y (h | h | h) rfl <;> exact h rfl
  let : DecidableEq (Idx1 A3Sink) := Classical.decEq _
  let mkFun : k → k → k → k → k → Idx1 A3Sink → k := fun c0 c1 c2 cα cβ t =>
    if t = t_e0 then c0
    else if t = t_e1 then c1
    else if t = t_e1' then -c1
    else if t = t_e2 then c2
    else if t = t_α then cα
    else if t = t_β then cβ
    else 0
  have hmk_mem : ∀ c0 c1 c2 cα cβ,
      mkFun c0 c1 c2 cα cβ ∈ LinearMap.ker (barDualFunc (k := k) (V := A3Sink)) :=
    fun c0 c1 c2 cα cβ => by
      rw [LinearMap.mem_ker]; ext ⟨si, sr, sq, sp, sπ⟩
      simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hsum_in : ∀ (p : Quiver.Path sr v1) (π : Quiver.Path v1 sq),
          (∑ u : A3Sink, ∑ a : u ⟶ v1,
            mkFun c0 c1 c2 cα cβ ⟨u, v1, sr, sq, a, p, (Quiver.Path.nil.cons a).comp π⟩) =
          mkFun c0 c1 c2 cα cβ ⟨v0, v1, sr, sq, α, p, pα.comp π⟩ +
          mkFun c0 c1 c2 cα cβ ⟨v2, v1, sr, sq, β, p, pβ.comp π⟩ := fun p π => by
        erw [Fin.sum_univ_three]
        have h1 : (∑ a : v1 ⟶ v1,
            mkFun c0 c1 c2 cα cβ ⟨v1, v1, sr, sq, a, p, (Quiver.Path.nil.cons a).comp π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have h0 : (∑ a : v0 ⟶ v1,
            mkFun c0 c1 c2 cα cβ ⟨v0, v1, sr, sq, a, p, (Quiver.Path.nil.cons a).comp π⟩) =
            mkFun c0 c1 c2 cα cβ ⟨v0, v1, sr, sq, α, p, pα.comp π⟩ := by
          change ∑ a : PUnit, _ = _; simp; rfl
        have h2 : (∑ a : v2 ⟶ v1,
            mkFun c0 c1 c2 cα cβ ⟨v2, v1, sr, sq, a, p, (Quiver.Path.nil.cons a).comp π⟩) =
            mkFun c0 c1 c2 cα cβ ⟨v2, v1, sr, sq, β, p, pβ.comp π⟩ := by
          change ∑ a : PUnit, _ = _; simp; rfl
        change (∑ a : v0 ⟶ v1, _) + (∑ a : v1 ⟶ v1, _) + (∑ a : v2 ⟶ v1, _) = _
        rw [h0, h1, h2, add_zero]
      -- Helper to prove distinctness of Idx1 A3Sink tuples by checking (u, r, q):
      have hne_u : ∀ {x y : Idx1 A3Sink}, x.u ≠ y.u → x ≠ y := fun h heq => h (congrArg Idx1.u heq)
      have hne_r : ∀ {x y : Idx1 A3Sink}, x.r ≠ y.r → x ≠ y := fun h heq => h (congrArg Idx1.r heq)
      have hne_q : ∀ {x y : Idx1 A3Sink}, x.q ≠ y.q → x ≠ y := fun h heq => h (congrArg Idx1.q heq)
      rcases a3Sink_path_elim sp with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hsp⟩ | ⟨rfl, rfl, hsp⟩ <;>
        rcases a3Sink_path_elim sπ with ⟨hsq, hsπ⟩ | ⟨hsi, hsq, hsπ⟩ | ⟨hsi, hsq, hsπ⟩
      · subst hsq; subst hsπ
        rcases a3cases sr with rfl | rfl | rfl
        · -- (0, 0, 0, nil, nil): in=0, out = mkFun (v0, v1, v0, v0, α, pα, nil) = 0
          have hin : (∑ u : A3Sink, ∑ a : u ⟶ v0,
              mkFun c0 c1 c2 cα cβ ⟨u, v0, v0, v0, a, .nil, (Quiver.Path.nil.cons a).comp .nil⟩) =
              0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
              by rcases a3Sink_hom_elim a with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
          have hout : (∑ v : A3Sink, ∑ a : v0 ⟶ v,
              mkFun c0 c1 c2 cα cβ ⟨v0, v, v0, v0, a, Quiver.Path.nil.cons a, .nil⟩) =
              mkFun c0 c1 c2 cα cβ ⟨v0, v1, v0, v0, α, pα, .nil⟩ := by
            erw [Fin.sum_univ_three]
            change (∑ a : v0 ⟶ v0, _) + (∑ a : v0 ⟶ v1, _) + (∑ a : v0 ⟶ v2, _) = _
            have z0 : (∑ a : v0 ⟶ v0, mkFun c0 c1 c2 cα cβ
                ⟨v0, v0, v0, v0, a, Quiver.Path.nil.cons a, .nil⟩) = 0 :=
              Finset.sum_eq_zero fun a _ => a.elim
            have z2 : (∑ a : v0 ⟶ v2, mkFun c0 c1 c2 cα cβ
                ⟨v0, v2, v0, v0, a, Quiver.Path.nil.cons a, .nil⟩) = 0 :=
              Finset.sum_eq_zero fun a _ => a.elim
            have z1 : (∑ a : v0 ⟶ v1, mkFun c0 c1 c2 cα cβ
                ⟨v0, v1, v0, v0, a, Quiver.Path.nil.cons a, .nil⟩) =
                mkFun c0 c1 c2 cα cβ ⟨v0, v1, v0, v0, α, pα, .nil⟩ := by
              change ∑ a : PUnit, _ = _; simp; rfl
            rw [z0, z1, z2, zero_add, add_zero]
          change (∑ u : A3Sink, ∑ a : u ⟶ v0, _) - (∑ v : A3Sink, ∑ a : v0 ⟶ v, _) = 0
          rw [hin, hout, zero_sub, neg_eq_zero]
          dsimp only [mkFun]; rw [if_neg (hne_u (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_u (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
            if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_u (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta)))]
        · -- (1, 1, 1, nil, nil): in = c1 + (-c1) = 0, out = 0!
          have hout : (∑ v : A3Sink, ∑ a : v1 ⟶ v,
              mkFun c0 c1 c2 cα cβ ⟨v1, v, v1, v1, a, Quiver.Path.nil.cons a, .nil⟩) = 0 :=
            Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
              by rcases a3Sink_hom_elim a with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
          change (∑ u : A3Sink, ∑ a : u ⟶ v1, _) - (∑ v : A3Sink, ∑ a : v1 ⟶ v, _) = 0
          rw [hsum_in, hout, sub_zero]
          have hA : mkFun c0 c1 c2 cα cβ t_e1 = c1 := by
            simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_e1 ≠ t_e0), ↓reduceIte]
          have hB : mkFun c0 c1 c2 cα cβ t_e1' = -c1 := by
            simp only [mkFun, if_neg (hne_r (fne (by simp +zetaDelta)) : t_e1' ≠ t_e0),
              if_neg (hne_u (fne (by simp +zetaDelta)) : t_e1' ≠ t_e1), ↓reduceIte]
          change mkFun c0 c1 c2 cα cβ t_e1 + mkFun c0 c1 c2 cα cβ t_e1' = 0
          rw [hA, hB, add_neg_cancel]
        · -- (2, 2, 2, nil, nil): in = 0, out = mkFun (v2, v1, v2, v2, β, pβ, nil) = 0
          have hin : (∑ u : A3Sink, ∑ a : u ⟶ v2,
              mkFun c0 c1 c2 cα cβ ⟨u, v2, v2, v2, a, .nil, (Quiver.Path.nil.cons a).comp .nil⟩) =
              0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
              by rcases a3Sink_hom_elim a with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
          have hout : (∑ v : A3Sink, ∑ a : v2 ⟶ v,
              mkFun c0 c1 c2 cα cβ ⟨v2, v, v2, v2, a, Quiver.Path.nil.cons a, .nil⟩) =
              mkFun c0 c1 c2 cα cβ ⟨v2, v1, v2, v2, β, pβ, .nil⟩ := by
            erw [Fin.sum_univ_three]
            change (∑ a : v2 ⟶ v0, _) + (∑ a : v2 ⟶ v1, _) + (∑ a : v2 ⟶ v2, _) = _
            have z0 : (∑ a : v2 ⟶ v0, mkFun c0 c1 c2 cα cβ
                ⟨v2, v0, v2, v2, a, Quiver.Path.nil.cons a, .nil⟩) = 0 :=
              Finset.sum_eq_zero fun a _ => a.elim
            have z2 : (∑ a : v2 ⟶ v2, mkFun c0 c1 c2 cα cβ
                ⟨v2, v2, v2, v2, a, Quiver.Path.nil.cons a, .nil⟩) = 0 :=
              Finset.sum_eq_zero fun a _ => a.elim
            have z1 : (∑ a : v2 ⟶ v1, mkFun c0 c1 c2 cα cβ
                ⟨v2, v1, v2, v2, a, Quiver.Path.nil.cons a, .nil⟩) =
                mkFun c0 c1 c2 cα cβ ⟨v2, v1, v2, v2, β, pβ, .nil⟩ := by
              change ∑ a : PUnit, _ = _; simp; rfl
            rw [z0, z1, z2, zero_add, add_zero]
          change (∑ u : A3Sink, ∑ a : u ⟶ v2, _) - (∑ v : A3Sink, ∑ a : v2 ⟶ v, _) = 0
          rw [hin, hout, zero_sub, neg_eq_zero]
          dsimp only [mkFun]; rw [if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_u (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
            if_neg (hne_u (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_u (fne (by simp +zetaDelta)))]
      · -- (0, 0, 1, nil, pα)
        subst hsi; subst hsq; cases eq_of_heq hsπ
        have hin : (∑ u : A3Sink, ∑ a : u ⟶ v0,
            mkFun c0 c1 c2 cα cβ ⟨u, v0, v0, v1, a, .nil, (Quiver.Path.nil.cons a).comp pα⟩) =
            0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
        rw [hin, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => ?_
        rcases a3Sink_hom_elim a with ⟨_, rfl, ha⟩ | ⟨h, _, _⟩
        · dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
            if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_q (fne (by simp +zetaDelta)))]
        · exact absurd (congrArg a3val h) (by simp +zetaDelta)
      · -- (2, 2, 1, nil, pβ)
        subst hsi; subst hsq; cases eq_of_heq hsπ
        have hin : (∑ u : A3Sink, ∑ a : u ⟶ v2,
            mkFun c0 c1 c2 cα cβ ⟨u, v2, v2, v1, a, .nil, (Quiver.Path.nil.cons a).comp pβ⟩) =
            0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
        rw [hin, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => ?_
        rcases a3Sink_hom_elim a with ⟨h, _, _⟩ | ⟨_, rfl, _⟩
        · exact absurd (congrArg a3val h) (by simp +zetaDelta)
        · dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta))),
            if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
            if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_q (fne (by simp +zetaDelta))),
            if_neg (hne_q (fne (by simp +zetaDelta)))]
      · -- (1, 0, 1, pα, nil)
        subst hsq; subst hsπ; cases eq_of_heq hsp
        have hout : (∑ v : A3Sink, ∑ a : v1 ⟶ v,
            mkFun c0 c1 c2 cα cβ ⟨v1, v, v0, v1, a, pα.cons a, .nil⟩) = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
        rw [hout, sub_zero]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
      · exact absurd (congrArg a3val hsi) (by simp +zetaDelta)
      · exact absurd (congrArg a3val hsi) (by simp +zetaDelta)
      · -- (1, 2, 1, pβ, nil)
        subst hsq; subst hsπ; cases eq_of_heq hsp
        have hout : (∑ v : A3Sink, ∑ a : v1 ⟶ v,
            mkFun c0 c1 c2 cα cβ ⟨v1, v, v2, v1, a, pβ.cons a, .nil⟩) = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd (congrArg a3val h) (by simp +zetaDelta)
        rw [hout, sub_zero]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
      · exact absurd (congrArg a3val hsi) (by simp +zetaDelta)
      · exact absurd (congrArg a3val hsi) (by simp +zetaDelta)
  -- Every f : BarTau k A3Sink equals mkFun (f t_e0) (f t_e1) (f t_e2) (f t_α) (f t_β)!
  have hf_expand : ∀ f : BarTau k A3Sink,
      f.1 = mkFun (f.1 t_e0) (f.1 t_e1) (f.1 t_e2) (f.1 t_α) (f.1 t_β) := fun f => by
    have heq0 := fun s => congrFun (LinearMap.mem_ker.mp f.2) s
    simp only [barDualFunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at heq0
    have hin1 : ∀ {sr sq : A3Sink} (p : Quiver.Path sr v1) (π : Quiver.Path v1 sq),
        f.1 ⟨v0, v1, sr, sq, α, p, pα.comp π⟩ + f.1 ⟨v2, v1, sr, sq, β, p, pβ.comp π⟩ = 0 :=
      fun p π => by
        have h := heq0 ⟨v1, _, _, p, π⟩
        have hout : (∑ v : A3Sink, ∑ a : v1 ⟶ v, f.1 ⟨v1, v, _, _, a, p.cons a, π⟩) = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ <;> exact absurd (congrArg a3val hc) (by simp +zetaDelta)
        rw [hout, sub_zero] at h; erw [Fin.sum_univ_three] at h
        change (∑ a : v0 ⟶ v1, _) + (∑ a : v1 ⟶ v1, _) + (∑ a : v2 ⟶ v1, _) = 0 at h
        have z1 : (∑ a : v1 ⟶ v1, f.1 ⟨v1, v1, _, _, a, p, (Quiver.Path.nil.cons a).comp π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have z0 : (∑ a : v0 ⟶ v1, f.1 ⟨v0, v1, _, _, a, p, (Quiver.Path.nil.cons a).comp π⟩) =
            f.1 ⟨v0, v1, _, _, α, p, pα.comp π⟩ := by change ∑ a : PUnit, _ = _; simp; rfl
        have z2 : (∑ a : v2 ⟶ v1, f.1 ⟨v2, v1, _, _, a, p, (Quiver.Path.nil.cons a).comp π⟩) =
            f.1 ⟨v2, v1, _, _, β, p, pβ.comp π⟩ := by change ∑ a : PUnit, _ = _; simp; rfl
        rw [z0, z1, z2, add_zero] at h; exact h
    have hout0 : ∀ {sq : A3Sink} (π : Quiver.Path v0 sq), f.1 ⟨v0, v1, v0, sq, α, pα, π⟩ = 0 :=
      fun π => by
        have h := heq0 ⟨v0, v0, _, .nil, π⟩
        have hin : (∑ u : A3Sink, ∑ a : u ⟶ v0,
            f.1 ⟨u, v0, v0, _, a, .nil, (Quiver.Path.nil.cons a).comp π⟩) = 0 :=
          Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> exact absurd (congrArg a3val hc) (by simp +zetaDelta)
        rw [hin, zero_sub, neg_eq_zero] at h; erw [Fin.sum_univ_three] at h
        change (∑ a : v0 ⟶ v0, _) + (∑ a : v0 ⟶ v1, _) + (∑ a : v0 ⟶ v2, _) = 0 at h
        have z0 : (∑ a : v0 ⟶ v0, f.1 ⟨v0, v0, v0, _, a, Quiver.Path.nil.cons a, π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have z2 : (∑ a : v0 ⟶ v2, f.1 ⟨v0, v2, v0, _, a, Quiver.Path.nil.cons a, π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have z1 : (∑ a : v0 ⟶ v1, f.1 ⟨v0, v1, v0, _, a, Quiver.Path.nil.cons a, π⟩) =
            f.1 ⟨v0, v1, v0, _, α, pα, π⟩ := by change ∑ a : PUnit, _ = _; simp; rfl
        rw [z0, z1, z2, zero_add, add_zero] at h; exact h
    have hout2 : ∀ {sq : A3Sink} (π : Quiver.Path v2 sq), f.1 ⟨v2, v1, v2, sq, β, pβ, π⟩ = 0 :=
      fun π => by
        have h := heq0 ⟨v2, v2, _, .nil, π⟩
        have hin : (∑ u : A3Sink, ∑ a : u ⟶ v2,
            f.1 ⟨u, v2, v2, _, a, .nil, (Quiver.Path.nil.cons a).comp π⟩) = 0 :=
          Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
            by rcases a3Sink_hom_elim a with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> exact absurd (congrArg a3val hc) (by simp +zetaDelta)
        rw [hin, zero_sub, neg_eq_zero] at h; erw [Fin.sum_univ_three] at h
        change (∑ a : v2 ⟶ v0, _) + (∑ a : v2 ⟶ v1, _) + (∑ a : v2 ⟶ v2, _) = 0 at h
        have z0 : (∑ a : v2 ⟶ v0, f.1 ⟨v2, v0, v2, _, a, Quiver.Path.nil.cons a, π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have z2 : (∑ a : v2 ⟶ v2, f.1 ⟨v2, v2, v2, _, a, Quiver.Path.nil.cons a, π⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => a.elim
        have z1 : (∑ a : v2 ⟶ v1, f.1 ⟨v2, v1, v2, _, a, Quiver.Path.nil.cons a, π⟩) =
            f.1 ⟨v2, v1, v2, _, β, pβ, π⟩ := by change ∑ a : PUnit, _ = _; simp; rfl
        rw [z0, z1, z2, zero_add, add_zero] at h; exact h
    have hne_u : ∀ {x y : Idx1 A3Sink}, x.u ≠ y.u → x ≠ y := fun h heq => h (congrArg Idx1.u heq)
    have hne_r : ∀ {x y : Idx1 A3Sink}, x.r ≠ y.r → x ≠ y := fun h heq => h (congrArg Idx1.r heq)
    have hne_q : ∀ {x y : Idx1 A3Sink}, x.q ≠ y.q → x ≠ y := fun h heq => h (congrArg Idx1.q heq)
    ext ⟨tu, tv, tr, tq, ta, tp, tπ⟩
    rcases a3Sink_hom_elim ta with ⟨rfl, rfl, hta⟩ | ⟨rfl, rfl, hta⟩
    · cases eq_of_heq hta
      rcases a3Sink_path_elim tp with ⟨htr, htp⟩ | ⟨rfl, _, htp⟩ | ⟨rfl, _, htp⟩ <;>
        rcases a3Sink_path_elim tπ with ⟨htq, htπ⟩ | ⟨_, rfl, htπ⟩ | ⟨hc, _, _⟩
      · -- u=0, r=1, q=0: t_β!
        cases htr; cases htq; subst htp; subst htπ
        change f.1 t_β = mkFun _ _ _ _ _ t_β
        simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_e0),
          if_neg (hne_q (fne (by simp +zetaDelta)) : t_β ≠ t_e1),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_e1'),
          if_neg (hne_r (fne (by simp +zetaDelta)) : t_β ≠ t_e2),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_α), ↓reduceIte]
      · -- u=0, r=1, q=1: t_e1!
        cases htr; subst htp; cases eq_of_heq htπ
        change f.1 t_e1 = mkFun _ _ _ _ _ t_e1
        simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_e1 ≠ t_e0), ↓reduceIte]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
      · -- u=0, r=0, q=0: 0
        cases htq; subst htπ; cases eq_of_heq htp
        rw [hout0 .nil]
        dsimp only [mkFun]; rw [if_neg (hne_u (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_u (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_u (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)))]
      · -- u=0, r=0, q=1: 0
        cases eq_of_heq htp; cases eq_of_heq htπ
        rw [hout0 pα]
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
      · -- u=0, r=2, q=0: t_e2!
        cases htq; subst htπ; cases eq_of_heq htp
        change f.1 t_e2 = mkFun _ _ _ _ _ t_e2
        simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_e2 ≠ t_e0),
          if_neg (hne_r (fne (by simp +zetaDelta)) : t_e2 ≠ t_e1),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_e2 ≠ t_e1'), ↓reduceIte]
      · -- u=0, r=2, q=1: 0 by hin1 pβ .nil + hout2 pβ!
        cases eq_of_heq htp; cases eq_of_heq htπ
        have h1 := hin1 pβ .nil; have h2 := hout2 pβ
        have hf0 : f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩ = 0 := by
          change f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩ + f.1 ⟨v2, v1, v2, v1, β, pβ, pβ⟩ = 0 at h1
          rw [h2, add_zero] at h1; exact h1
        rw [hf0]
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
    · cases eq_of_heq hta
      rcases a3Sink_path_elim tp with ⟨htr, htp⟩ | ⟨rfl, _, htp⟩ | ⟨rfl, _, htp⟩ <;>
        rcases a3Sink_path_elim tπ with ⟨htq, htπ⟩ | ⟨hc, _, _⟩ | ⟨_, rfl, htπ⟩
      · -- u=2, r=1, q=2: t_α!
        cases htr; cases htq; subst htp; subst htπ
        change f.1 t_α = mkFun _ _ _ _ _ t_α
        simp only [mkFun, if_neg (hne_r (fne (by simp +zetaDelta)) : t_α ≠ t_e0),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_α ≠ t_e1),
          if_neg (hne_q (fne (by simp +zetaDelta)) : t_α ≠ t_e1'),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_α ≠ t_e2), ↓reduceIte]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
      · -- u=2, r=1, q=1: t_e1' = -f t_e1!
        cases htr; subst htp; cases eq_of_heq htπ
        have h1 := hin1 .nil .nil
        change f.1 t_e1 + f.1 t_e1' = 0 at h1
        change f.1 t_e1' = mkFun _ _ _ _ _ t_e1'
        simp only [mkFun, if_neg (hne_r (fne (by simp +zetaDelta)) : t_e1' ≠ t_e0),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_e1' ≠ t_e1), ↓reduceIte]
        exact eq_neg_of_add_eq_zero_right h1
      · -- u=2, r=0, q=2: t_e0!
        cases htq; subst htπ; cases eq_of_heq htp
        change f.1 t_e0 = mkFun _ _ _ _ _ t_e0; simp [mkFun]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
      · -- u=2, r=0, q=1: 0 by hin1 pα .nil + hout0 pα!
        cases eq_of_heq htp; cases eq_of_heq htπ
        have h1 := hin1 pα .nil; have h2 := hout0 pα
        change f.1 ⟨v0, v1, v0, v1, α, pα, pα⟩ + f.1 ⟨v2, v1, v0, v1, β, pα, pβ⟩ = 0 at h1
        have hf0 : f.1 ⟨v2, v1, v0, v1, β, pα, pβ⟩ = 0 := by rw [h2, zero_add] at h1; exact h1
        rw [hf0]
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
      · -- u=2, r=2, q=2: 0
        cases htq; subst htπ; cases eq_of_heq htp
        rw [hout2 .nil]
        dsimp only [mkFun]; rw [if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_u (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_u (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_u (fne (by simp +zetaDelta)))]
      · exact absurd (congrArg a3val hc) (by simp +zetaDelta)
      · -- u=2, r=2, q=1: 0
        cases eq_of_heq htp; cases eq_of_heq htπ
        rw [hout2 pβ]
        dsimp only [mkFun]; rw [if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta))),
          if_neg (hne_r (fne (by simp +zetaDelta)) : _ ≠ t_e1'),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta))),
          if_neg (hne_q (fne (by simp +zetaDelta)))]
  -- 5 QPath basis elements of PAlg k A3Sink:
  let q0 : QPath A3Sink := ⟨v0, v0, .nil⟩
  let q1 : QPath A3Sink := ⟨v1, v1, .nil⟩
  let q2 : QPath A3Sink := ⟨v2, v2, .nil⟩
  let qα : QPath A3Sink := ⟨v0, v1, pα⟩
  let qβ : QPath A3Sink := ⟨v2, v1, pβ⟩
  have hpalg_exp : ∀ z : PAlg k A3Sink,
      pSingle q0 ((z : QPath A3Sink →₀ k) q0) +
      pSingle q1 ((z : QPath A3Sink →₀ k) q1) +
      pSingle q2 ((z : QPath A3Sink →₀ k) q2) +
      pSingle qα ((z : QPath A3Sink →₀ k) qα) +
      pSingle qβ ((z : QPath A3Sink →₀ k) qβ) = z := fun z => by
    have hne_q : ∀ {a b : QPath A3Sink}, (a.src ≠ b.src ∨ a.tgt ≠ b.tgt) → a ≠ b :=
      fun h heq => by rcases h with h | h <;> exact h (by subst heq; rfl)
    have hadd : ∀ (x y : PAlg k A3Sink) (p : QPath A3Sink), (x + y) p = x p + y p :=
      fun _ _ _ => rfl
    have hps : ∀ (p q : QPath A3Sink) (c : k), pSingle p c q = Finsupp.single p c q :=
      fun _ _ _ => rfl
    apply palg_ext; rintro ⟨su, sv, sp⟩
    simp only [hadd, hps]
    rcases a3Sink_path_elim sp with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hsp⟩ | ⟨rfl, rfl, hsp⟩
    · rcases a3cases su with rfl | rfl | rfl
      ·         rw [Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inr (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta))))]; simp only [add_zero]; rfl
      ·         rw [Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta))))]; simp only [zero_add, add_zero]; rfl
      ·         rw [Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
          Finsupp.single_eq_of_ne (hne_q (Or.inr (fne (by simp +zetaDelta))))]; simp only [zero_add, add_zero]; rfl
    · cases eq_of_heq hsp
      rw [Finsupp.single_eq_of_ne (hne_q (Or.inr (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta))))]; simp only [zero_add, add_zero]; rfl
    · cases eq_of_heq hsp
      rw [Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_of_ne (hne_q (Or.inr (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_of_ne (hne_q (Or.inl (fne (by simp +zetaDelta)))),
        Finsupp.single_eq_same]; simp only [zero_add]; rfl
  have hmk_vals : ∀ c0 c1 c2 cα cβ,
      mkFun c0 c1 c2 cα cβ t_e0 = c0 ∧
      mkFun c0 c1 c2 cα cβ t_e1 = c1 ∧
      mkFun c0 c1 c2 cα cβ t_e2 = c2 ∧
      mkFun c0 c1 c2 cα cβ t_α = cα ∧
      mkFun c0 c1 c2 cα cβ t_β = cβ := fun c0 c1 c2 cα cβ => by
    have hne_u : ∀ {x y : Idx1 A3Sink}, x.u ≠ y.u → x ≠ y := fun h heq => h (congrArg Idx1.u heq)
    have hne_r : ∀ {x y : Idx1 A3Sink}, x.r ≠ y.r → x ≠ y := fun h heq => h (congrArg Idx1.r heq)
    have hne_q : ∀ {x y : Idx1 A3Sink}, x.q ≠ y.q → x ≠ y := fun h heq => h (congrArg Idx1.q heq)
    refine ⟨by simp [mkFun],
      by simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_e1 ≠ t_e0), ↓reduceIte],
      by simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_e2 ≠ t_e0),
          if_neg (hne_r (fne (by simp +zetaDelta)) : t_e2 ≠ t_e1),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_e2 ≠ t_e1'), ↓reduceIte],
      by simp only [mkFun, if_neg (hne_r (fne (by simp +zetaDelta)) : t_α ≠ t_e0),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_α ≠ t_e1),
          if_neg (hne_q (fne (by simp +zetaDelta)) : t_α ≠ t_e1'),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_α ≠ t_e2), ↓reduceIte],
      by simp only [mkFun, if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_e0),
          if_neg (hne_q (fne (by simp +zetaDelta)) : t_β ≠ t_e1),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_e1'),
          if_neg (hne_r (fne (by simp +zetaDelta)) : t_β ≠ t_e2),
          if_neg (hne_u (fne (by simp +zetaDelta)) : t_β ≠ t_α), ↓reduceIte]⟩
  let buildP : k → k → k → k → k → PAlg k A3Sink := fun a0 a1 a2 aα aβ =>
    pSingle q0 a0 + pSingle q1 a1 + pSingle q2 a2 + pSingle qα aα + pSingle qβ aβ
  have hbuild_add : ∀ a0 a1 a2 aα aβ b0 b1 b2 bα bβ,
      buildP (a0 + b0) (a1 + b1) (a2 + b2) (aα + bα) (aβ + bβ) =
        buildP a0 a1 a2 aα aβ + buildP b0 b1 b2 bα bβ := fun _ _ _ _ _ _ _ _ _ _ => by
    simp only [buildP, pSingle_add]; abel
  have hbuild_smul : ∀ c a0 a1 a2 aα aβ,
      buildP (c * a0) (c * a1) (c * a2) (c * aα) (c * aβ) = c • buildP a0 a1 a2 aα aβ :=
    fun _ _ _ _ _ _ => by simp only [buildP, smul_add, smul_pSingle]
  have hbuild_vals : ∀ a0 a1 a2 aα aβ,
      (buildP a0 a1 a2 aα aβ) q0 = a0 ∧
      (buildP a0 a1 a2 aα aβ) q1 = a1 ∧
      (buildP a0 a1 a2 aα aβ) q2 = a2 ∧
      (buildP a0 a1 a2 aα aβ) qα = aα ∧
      (buildP a0 a1 a2 aα aβ) qβ = aβ := fun a0 a1 a2 aα aβ => by
    have hadd : ∀ (x y : PAlg k A3Sink) (p : QPath A3Sink), (x + y) p = x p + y p :=
      fun _ _ _ => rfl
    have hps : ∀ (p q : QPath A3Sink) (c : k), pSingle p c q = Finsupp.single p c q :=
      fun _ _ _ => rfl
    have hne_q : ∀ {a b : QPath A3Sink}, (a.src ≠ b.src ∨ a.tgt ≠ b.tgt) → a ≠ b :=
      fun h heq => by rcases h with h | h <;> exact h (by subst heq; rfl)
    have h1 := hne_q (a := q0) (b := q1) (Or.inl (fne (by simp +zetaDelta)))
    have h2 := hne_q (a := q0) (b := q2) (Or.inl (fne (by simp +zetaDelta)))
    have h3 := hne_q (a := q0) (b := qα) (Or.inr (fne (by simp +zetaDelta)))
    have h4 := hne_q (a := q0) (b := qβ) (Or.inl (fne (by simp +zetaDelta)))
    have h5 := hne_q (a := q1) (b := q2) (Or.inl (fne (by simp +zetaDelta)))
    have h6 := hne_q (a := q1) (b := qα) (Or.inl (fne (by simp +zetaDelta)))
    have h7 := hne_q (a := q1) (b := qβ) (Or.inl (fne (by simp +zetaDelta)))
    have h8 := hne_q (a := q2) (b := qα) (Or.inl (fne (by simp +zetaDelta)))
    have h9 := hne_q (a := q2) (b := qβ) (Or.inr (fne (by simp +zetaDelta)))
    have h10 := hne_q (a := qα) (b := qβ) (Or.inl (fne (by simp +zetaDelta)))
    dsimp only [buildP]; simp only [hadd, hps]
    exact ⟨by simp [h1.symm, h2.symm, h3.symm, h4.symm], by simp [h1, h5.symm, h6.symm, h7.symm], by simp [h2, h5, h8.symm, h9.symm], by simp [h3, h6, h8, h10.symm], by simp [h4, h7, h9, h10]⟩
  let eL : BarTau k A3Sink ≃+ PAlg k A3Sink :=
    { toFun := fun f => buildP (f.1 t_e0) (f.1 t_e1) (f.1 t_e2) (f.1 t_α) (f.1 t_β)
      invFun := fun z =>
        ⟨mkFun (z q0) (z q1) (z q2) (z qα) (z qβ), hmk_mem _ _ _ _ _⟩
      map_add' := fun f g => hbuild_add _ _ _ _ _ _ _ _ _ _
      left_inv := fun f => Subtype.ext (by
        obtain ⟨v0', v1', v2', vα', vβ'⟩ := hbuild_vals (f.1 t_e0) (f.1 t_e1) (f.1 t_e2)
          (f.1 t_α) (f.1 t_β)
        change mkFun ((buildP _ _ _ _ _) q0) ((buildP _ _ _ _ _) q1) ((buildP _ _ _ _ _) q2) ((buildP _ _ _ _ _) qα) ((buildP _ _ _ _ _) qβ) = f.1
        rw [v0', v1', v2', vα', vβ']; exact (hf_expand f).symm)
      right_inv := fun z => by
        obtain ⟨v0', v1', v2', vα', vβ'⟩ := hmk_vals ((z : QPath A3Sink →₀ k) q0)
          ((z : QPath A3Sink →₀ k) q1) ((z : QPath A3Sink →₀ k) q2)
          ((z : QPath A3Sink →₀ k) qα) ((z : QPath A3Sink →₀ k) qβ)
        dsimp only; rw [v0', v1', v2', vα', vβ']; exact hpalg_exp z }
  let eR : BarTau k A3Sink ≃+ PAlg k A3Sink :=
    { toFun := fun f => buildP (f.1 t_e2) (f.1 t_e1) (f.1 t_e0) (f.1 t_β) (-f.1 t_α)
      invFun := fun z =>
        ⟨mkFun (z q2) (z q1) (z q0) (-z qβ) (z qα), hmk_mem _ _ _ _ _⟩
      map_add' := fun f g => by
        change buildP (f.1 t_e2 + g.1 t_e2) (f.1 t_e1 + g.1 t_e1) (f.1 t_e0 + g.1 t_e0)
          (f.1 t_β + g.1 t_β) (-(f.1 t_α + g.1 t_α)) = _
        rw [neg_add, hbuild_add]
      left_inv := fun f => Subtype.ext (by
        obtain ⟨v0', v1', v2', vα', vβ'⟩ := hbuild_vals (f.1 t_e2) (f.1 t_e1) (f.1 t_e0)
          (f.1 t_β) (-f.1 t_α)
        change mkFun ((buildP _ _ _ _ _) q2) ((buildP _ _ _ _ _) q1) ((buildP _ _ _ _ _) q0) (-((buildP _ _ _ _ _) qβ)) ((buildP _ _ _ _ _) qα) = f.1
        rw [v0', v1', v2', vα', vβ', neg_neg]; exact (hf_expand f).symm)
      right_inv := fun z => by
        obtain ⟨v0', v1', v2', vα', vβ'⟩ := hmk_vals ((z : QPath A3Sink →₀ k) q2)
          ((z : QPath A3Sink →₀ k) q1) ((z : QPath A3Sink →₀ k) q0)
          (-((z : QPath A3Sink →₀ k) qβ)) ((z : QPath A3Sink →₀ k) qα)
        dsimp only; rw [v0', v1', v2', vα', vβ', neg_neg]; exact hpalg_exp z }
  have hmul_s : ∀ (p q : QPath A3Sink) (c : k),
      pSingle (k := k) p 1 * pSingle q c =
        if h : q.tgt = p.src then pSingle ⟨q.src, p.tgt, (h ▸ q.path).comp p.path⟩ c else 0 :=
    fun p q c => by
      change palgMul _ _ = _; rw [palgMul_single_single, one_mul]
      by_cases h : q.tgt = p.src <;> simp [qpathMul, h, smul_pSingle]
  have hmul_s' : ∀ (q p : QPath A3Sink) (c : k),
      pSingle (k := k) q c * pSingle p 1 =
        if h : p.tgt = q.src then pSingle ⟨p.src, q.tgt, (h ▸ p.path).comp q.path⟩ c else 0 :=
    fun q p c => by
      change palgMul _ _ = _; rw [palgMul_single_single, mul_one]
      by_cases h : p.tgt = q.src <;> simp [qpathMul, h, smul_pSingle]
  refine ⟨eL, eR, ?_, ?_⟩
  · intro x f g hg
    change buildP (g.1 t_e0) (g.1 t_e1) (g.1 t_e2) (g.1 t_α) (g.1 t_β) = x * eL f
    rw [hg]
    refine palg_ind (motive := fun x =>
        buildP (barTauLAct x f.1 t_e0) (barTauLAct x f.1 t_e1) (barTauLAct x f.1 t_e2)
          (barTauLAct x f.1 t_α) (barTauLAct x f.1 t_β) = x * eL f)
      (by simp [buildP, pSingle_zero])
      (fun a b h₁ h₂ => by
        simp only [barTauLAct_add, Pi.add_apply]
        rw [hbuild_add, add_mul, h₁, h₂])
      (fun ⟨ru, rv, rp⟩ c => by
        change buildP _ _ _ _ _ = pSingle ⟨ru, rv, rp⟩ c * buildP _ _ _ _ _
        simp only [barTauLAct_single, Pi.smul_apply, smul_eq_mul]
        rw [hbuild_smul, show pSingle (k := k) ⟨ru, rv, rp⟩ c = c • pSingle ⟨ru, rv, rp⟩ 1 from by rw [smul_pSingle, mul_one], smul_mul_assoc]
        congr 1
        simp only [buildP, mul_add, hmul_s, barTauLActPath]
        rcases a3Sink_path_elim rp with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hrp⟩ | ⟨rfl, rfl, hrp⟩
        · rcases a3cases ru with rfl | rfl | rfl
          · have h10 : v1 ≠ v0 := fne (by simp +zetaDelta)
            have h20 : v2 ≠ v0 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ, h10, h20, pSingle_zero]
          · have h01 : v0 ≠ v1 := fne (by simp +zetaDelta)
            have h21 : v2 ≠ v1 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ, h01, h21, pSingle_zero]
          · have h02 : v0 ≠ v2 := fne (by simp +zetaDelta)
            have h12 : v1 ≠ v2 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ, h02, h12, pSingle_zero]
        · cases eq_of_heq hrp
          have h01 : a3v0 ≠ a3v1 := fne (by simp +zetaDelta)
          have h21 : a3v2 ≠ a3v1 := fne (by simp +zetaDelta)
          have h10 : a3v1 ≠ a3v0 := fne (by simp +zetaDelta)
          have h20 : a3v2 ≠ a3v0 := fne (by simp +zetaDelta)
          simp only [v0, v1, v2, t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
            h01, h21, h10, h20, dite_false, dite_true, pSingle_zero, add_zero, zero_add]
          have h0 : f.1 ⟨v0, v1, v0, v1, α, pα, pα⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v1, α, pα, pα⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          have hβ0 : f.1 ⟨v0, v1, v0, v0, α, pα, .nil⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v0, v1, v0, v0, α, pα, .nil⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          change pSingle q1 (f.1 ⟨v0, v1, v0, v1, α, pα, pα⟩) + pSingle qα (f.1 t_e0) +
            pSingle qβ (f.1 ⟨v0, v1, v0, v0, α, pα, .nil⟩) =
            pSingle qα (f.1 t_e0)
          rw [h0, hβ0, pSingle_zero, pSingle_zero, zero_add, add_zero]
        · cases eq_of_heq hrp
          have h01 : a3v0 ≠ a3v1 := fne (by simp +zetaDelta)
          have h21 : a3v2 ≠ a3v1 := fne (by simp +zetaDelta)
          have h02 : a3v0 ≠ a3v2 := fne (by simp +zetaDelta)
          have h12 : a3v1 ≠ a3v2 := fne (by simp +zetaDelta)
          simp only [v0, v1, v2, t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
            h01, h21, h02, h12, dite_false, dite_true, pSingle_zero, add_zero, zero_add]
          have h1z : f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          have hαz : f.1 ⟨v2, v1, v2, v2, β, pβ, .nil⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v2, v1, v2, v2, β, pβ, .nil⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          change pSingle q1 (f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩) +
            pSingle qα (f.1 ⟨v2, v1, v2, v2, β, pβ, .nil⟩) + pSingle qβ (f.1 t_e2) =
            pSingle qβ (f.1 t_e2)
          rw [h1z, hαz, pSingle_zero, pSingle_zero, zero_add, zero_add]) x
  · intro y f g hg
    change buildP (g.1 t_e2) (g.1 t_e1) (g.1 t_e0) (g.1 t_β) (-g.1 t_α) = eR f * y
    rw [hg]
    refine palg_ind (motive := fun y =>
        buildP (barTauRAct y f.1 t_e2) (barTauRAct y f.1 t_e1) (barTauRAct y f.1 t_e0)
          (barTauRAct y f.1 t_β) (-barTauRAct y f.1 t_α) = eR f * y)
      (by simp [buildP, pSingle_zero])
      (fun a b h₁ h₂ => by
        simp only [barTauRAct_add, Pi.add_apply, neg_add]
        rw [hbuild_add, mul_add, h₁, h₂])
      (fun ⟨qu, qv, qp⟩ c => by
        change buildP _ _ _ _ _ = buildP _ _ _ _ _ * pSingle ⟨qu, qv, qp⟩ c
        simp only [barTauRAct_single, Pi.smul_apply, smul_eq_mul]
        rw [show -(c * barTauRActPath qp f.1 t_α) = c * (-barTauRActPath qp f.1 t_α) from by ring,
          hbuild_smul, show pSingle (k := k) ⟨qu, qv, qp⟩ c = c • pSingle ⟨qu, qv, qp⟩ 1 from by rw [smul_pSingle, mul_one], mul_smul_comm]
        congr 1
        simp only [buildP, add_mul, hmul_s', barTauRActPath]
        rcases a3Sink_path_elim qp with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hqp⟩ | ⟨rfl, rfl, hqp⟩
        · rcases a3cases qu with rfl | rfl | rfl
          · have h10 : v1 ≠ v0 := fne (by simp +zetaDelta)
            have h20 : v2 ≠ v0 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
              h10, h20, h10.symm, h20.symm, pSingle_zero]
          · have h01 : v0 ≠ v1 := fne (by simp +zetaDelta)
            have h21 : v2 ≠ v1 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
              h01, h21, h01.symm, h21.symm, pSingle_zero]
          · have h02 : v0 ≠ v2 := fne (by simp +zetaDelta)
            have h12 : v1 ≠ v2 := fne (by simp +zetaDelta)
            simp [t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
              h02, h12, h02.symm, h12.symm, pSingle_zero]
        · cases eq_of_heq hqp
          have h10 : a3v1 ≠ a3v0 := fne (by simp +zetaDelta)
          have h20 : a3v2 ≠ a3v0 := fne (by simp +zetaDelta)
          have h12 : a3v1 ≠ a3v2 := fne (by simp +zetaDelta)
          simp only [v0, v1, v2, t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
            h10, h20, h12, dite_false, dite_true, neg_zero, pSingle_zero, add_zero, zero_add]
          have h2z : f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v0, v1, v2, v1, α, pβ, pα⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          change pSingle q0 (f.1 ⟨v0, v1, v2, v1, α, pβ, pα⟩) + pSingle qα (f.1 t_e1) =
            pSingle qα (f.1 t_e1)
          rw [h2z, pSingle_zero, zero_add]
        · cases eq_of_heq hqp
          have h02 : a3v0 ≠ a3v2 := fne (by simp +zetaDelta)
          have h12 : a3v1 ≠ a3v2 := fne (by simp +zetaDelta)
          have h10 : a3v1 ≠ a3v0 := fne (by simp +zetaDelta)
          simp only [v0, v1, v2, t_e0, t_e1, t_e2, t_α, t_β, q0, q1, q2, qα, qβ,
            h02, h12, h10, dite_false, dite_true, pSingle_zero, add_zero, zero_add]
          have h0z : f.1 ⟨v2, v1, v0, v1, β, pα, pβ⟩ = 0 := by
            rw [hf_expand f]; simp [mkFun,
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_e0 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_e1 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_e1' from ine (by simp +zetaDelta),
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_e2 from ine (by simp +zetaDelta),
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_α from ine (by simp +zetaDelta),
              show (⟨v2, v1, v0, v1, β, pα, pβ⟩ : Idx1 A3Sink) ≠ t_β from ine (by simp +zetaDelta)]
          have he1' : f.1 t_e1' = -f.1 t_e1 := by
            conv_lhs => rw [hf_expand f]
            simp [mkFun,
              show t_e1' ≠ t_e0 from ine (by simp +zetaDelta),
              show t_e1' ≠ t_e1 from ine (by simp +zetaDelta)]
          change pSingle q2 (f.1 ⟨v2, v1, v0, v1, β, pα, pβ⟩) + pSingle qβ (-f.1 t_e1') =
            pSingle qβ (f.1 t_e1)
          rw [h0z, he1', neg_neg, pSingle_zero, zero_add]) y

/-- Transport left/right `BarTau` isomorphisms along a quiver isomorphism `IsQuiverIso U Q`! -/
lemma quiverIso_transport_isos {k U Q : Type} [Field k] [Fintype U] [DecidableEq U]
    [Quiver.{0, 0} U] [∀ u v : U, Fintype (u ⟶ v)] [∀ u v : U, DecidableEq (u ⟶ v)]
    [Fintype Q] [DecidableEq Q] [Quiver.{0, 0} Q] [∀ u v : Q, Fintype (u ⟶ v)]
    [∀ u v : Q, DecidableEq (u ⟶ v)]
    (hAcycU : IsAcyclic U) (hAcycQ : IsAcyclic Q) (hiso : IsQuiverIso U Q)
    (hQ : ∃ (eL eR : BarTau k Q ≃+ PAlg k Q),
      (∀ (x : PAlg k Q) (f g : BarTau k Q), g.1 = barTauLAct x f.1 → eL g = x * eL f) ∧
      (∀ (y : PAlg k Q) (f g : BarTau k Q), g.1 = barTauRAct y f.1 → eR g = eR f * y)) :
    ∃ (eL eR : BarTau k U ≃+ PAlg k U),
      (∀ (x : PAlg k U) (f g : BarTau k U), g.1 = barTauLAct x f.1 → eL g = x * eL f) ∧
      (∀ (y : PAlg k U) (f g : BarTau k U), g.1 = barTauRAct y f.1 → eR g = eR f * y) := by
  obtain ⟨ev, eh'⟩ := hiso
  let eh : ∀ u v : U, (u ⟶ v) ≃ (ev u ⟶ ev v) := fun u v => Classical.choice (eh' u v)
  -- Induce a k-algebra isomorphism PathAlg k U ≃ₐ[k] PathAlg k Q → PAlg k U ≃ₐ[k] PAlg k Q!
  let mapP : ∀ {u v : U}, Quiver.Path u v → Quiver.Path (ev u) (ev v) := by
    intro u v p; induction p with
    | nil => exact .nil
    | cons _ a ih => exact ih.cons (eh _ _ a)
  have hcast_eq : ∀ (w z : Q), (w ⟶ z) = (ev (ev.symm w) ⟶ ev (ev.symm z)) :=
    fun w z => by rw [ev.apply_symm_apply, ev.apply_symm_apply]
  let unmapP : ∀ {u v : Q}, Quiver.Path u v → Quiver.Path (ev.symm u) (ev.symm v) := by
    intro u v p; induction p with
    | nil => exact .nil
    | @cons w z _ b ih =>
      exact ih.cons ((eh (ev.symm w) (ev.symm z)).symm (cast (hcast_eq w z) b))
  have hmap_comp : ∀ {a b c : U} (p : Quiver.Path a b) (q : Quiver.Path b c),
      mapP (p.comp q) = (mapP p).comp (mapP q) := by
    intro a b c p q; induction q with
    | nil => rfl
    | cons _ _ ih => simp [mapP, ih]
  let qpEq : QPath U ≃ QPath Q :=
    { toFun := fun ⟨u, v, p⟩ => ⟨ev u, ev v, mapP p⟩
      invFun := fun ⟨u, v, p⟩ => ⟨ev.symm u, ev.symm v, unmapP p⟩
      left_inv := fun ⟨u, v, p⟩ => by
        have : ∀ {a b : U} (q : Quiver.Path a b),
            (⟨ev.symm (ev a), ev.symm (ev b), unmapP (mapP q)⟩ : QPath U) = ⟨a, b, q⟩ := by
          intro a b q; induction q with
          | nil =>
            have ha : ev.symm (ev a) = a := ev.symm_apply_apply a
            dsimp [mapP, unmapP]
            exact (by
              revert ha
              generalize ev.symm (ev a) = a'
              intro ha; subst ha; rfl)
          | @cons w z q' e ih =>
            dsimp only [mapP, unmapP]
            have hw : ev.symm (ev w) = w := ev.symm_apply_apply w
            have hz : ev.symm (ev z) = z := ev.symm_apply_apply z
            have hq : HEq (unmapP (mapP q')) q' := (QPath.mk.inj ih).2.2
            have he : HEq ((eh (ev.symm (ev w)) (ev.symm (ev z))).symm
                (cast (hcast_eq (ev w) (ev z)) (eh w z e))) e := by
              have : ∀ (w' z' : U) (_ : w' = w) (_ : z' = z)
                  (hc : (ev w ⟶ ev z) = (ev w' ⟶ ev z')),
                  HEq ((eh w' z').symm (cast hc (eh w z e))) e := by
                rintro _ _ rfl rfl _; exact heq_of_eq (by rw [cast_eq, Equiv.symm_apply_apply])
              exact this _ _ hw hz (hcast_eq (ev w) (ev z))
            have hcons : ∀ (a' w' z' : U) (ha' : a' = a) (hw' : w' = w) (hz' : z' = z)
                (r : Quiver.Path a' w') (f : w' ⟶ z'),
                HEq r q' → HEq f e →
                (⟨a', z', r.cons f⟩ : QPath U) = ⟨a, z, q'.cons e⟩ := by
              rintro _ _ _ rfl rfl rfl r f hr hf
              cases eq_of_heq hr; cases eq_of_heq hf; rfl
            exact hcons _ _ _ (ev.symm_apply_apply a) hw hz _ _ hq he
        exact this p
      right_inv := fun ⟨u, v, p⟩ => by
        have : ∀ {a b : Q} (q : Quiver.Path a b),
            (⟨ev (ev.symm a), ev (ev.symm b), mapP (unmapP q)⟩ : QPath Q) = ⟨a, b, q⟩ := by
          intro a b q; induction q with
          | nil =>
            dsimp [mapP, unmapP]
            generalize ha : ev (ev.symm a) = a'
            have : a' = a := ha.symm.trans (ev.apply_symm_apply a)
            subst this; rfl
          | @cons w z q' e ih =>
            dsimp only [mapP, unmapP]
            have hq : HEq (mapP (unmapP q')) q' := (QPath.mk.inj ih).2.2
            have he : HEq ((eh (ev.symm w) (ev.symm z)) ((eh (ev.symm w) (ev.symm z)).symm
                (cast (hcast_eq w z) e))) e := by
              rw [(eh (ev.symm w) (ev.symm z)).apply_symm_apply]
              exact cast_heq (hcast_eq w z) e
            have hcons : ∀ (a' w' z' : Q) (ha' : a' = a) (hw' : w' = w) (hz' : z' = z)
                (r : Quiver.Path a' w') (f : w' ⟶ z'),
                HEq r q' → HEq f e →
                (⟨a', z', r.cons f⟩ : QPath Q) = ⟨a, z, q'.cons e⟩ := by
              rintro _ _ _ rfl rfl rfl r f hr hf
              cases eq_of_heq hr; cases eq_of_heq hf; rfl
            exact hcons _ _ _ (ev.apply_symm_apply a) (ev.apply_symm_apply w)
              (ev.apply_symm_apply z) _ _ hq he
        exact this p }
  let φ : PAlg k U ≃ₐ[k] PAlg k Q := by
    let lin : PAlg k U ≃ₗ[k] PAlg k Q := Finsupp.domLCongr qpEq
    have hs : ∀ p c, lin (pSingle p c) = pSingle (qpEq p) c := Finsupp.domLCongr_single qpEq
    refine AlgEquiv.ofLinearEquiv lin ?_ ?_
    · change lin (∑ u : U, pVert u) = ∑ v : Q, pVert v
      rw [map_sum]; simp_rw [pVert, hs]
      exact Fintype.sum_equiv ev _ _ fun _ => rfl
    · intro x y
      refine palg_ind (motive := fun x => lin (x * y) = lin x * lin y)
        (by simp only [zero_mul, map_zero])
        (fun a b h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) (fun p₁ c₁ => ?_) x
      refine palg_ind (motive := fun y => lin (pSingle p₁ c₁ * y) = lin (pSingle p₁ c₁) * lin y)
        (by simp only [mul_zero, map_zero])
        (fun a b h₁ h₂ => by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) (fun p₂ c₂ => ?_) y
      rcases p₁ with ⟨u₁, v₁, α₁⟩; rcases p₂ with ⟨u₂, v₂, α₂⟩
      change lin (palgMul _ _) = palgMul (lin _) (lin _)
      rw [palgMul_single_single, map_smul, hs, hs, palgMul_single_single]
      congr 1
      by_cases h : v₂ = u₁
      · subst h; simp [qpathMul, hs, qpEq, hmap_comp]
      · have h' : ev v₂ ≠ ev u₁ := fun heq => h (ev.injective heq)
        simp [qpathMul, qpEq, h, h']
  -- Transport via envIso_congr φ and barTauEquiv!
  obtain ⟨eLQ, eRQ, heLQ, heRQ⟩ := hQ
  obtain ⟨bQ, hbQL, hbQR⟩ := barTauEquiv (k := k) (V := Q) hAcycQ
  let toRegQ : PAlg k Q ≃+ EnvRegular k (PAlg k Q) :=
    { toFun := EnvRegular.mk, invFun := EnvRegular.val,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl, map_add' := fun _ _ => rfl }
  have hexQ : ∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k (PAlg k Q)) T),
      IsAuslanderReitenTranslate k (EnvAlg k (PAlg k Q)) (EnvRegular k (PAlg k Q)) T ∧
      IsoAsLeftMod k (PAlg k Q) T (EnvRegular k (PAlg k Q)) ∧
      IsoAsRightMod k (PAlg k Q) T (EnvRegular k (PAlg k Q)) :=
    ⟨KDual k _ (TransposeOfMap _ (barF (k := k) (V := Q))), inferInstance, inferInstance,
     ⟨_, _, _, _, _, _, barF, barG, bar_isMinProjPresentation hAcycQ, ⟨LinearEquiv.refl _ _⟩⟩,
     ⟨(bQ.trans eLQ).trans toRegQ, fun x ψ => congrArg EnvRegular.mk
          ((heLQ x (bQ ψ) (bQ ((x ⊗ₜ[k] (1 : (PAlg k Q)ᵐᵒᵖ)) • ψ)) (hbQL x ψ)).trans (mul_one _).symm)⟩,
     ⟨(bQ.trans eRQ).trans toRegQ, fun y ψ => congrArg EnvRegular.mk
          ((heRQ y (bQ ψ) (bQ (((1 : PAlg k Q) ⊗ₜ[k] MulOpposite.op y) • ψ)) (hbQR y ψ)).trans (congrArg (· * y) (one_mul _)).symm)⟩⟩
  obtain ⟨T, iG, iM, hAR, ⟨isoL, hisoL⟩, ⟨isoR, hisoR⟩⟩ := (envIso_congr φ).mpr hexQ
  let := iG; let := iM
  rcases hAR with ⟨_, _, iG1, iM1, iG0, iM0, _, _, hminU, ⟨eT'⟩⟩
  let := iG1; let := iM1; let := iG0; let := iM0
  obtain ⟨e0U⟩ := arTranslate_unique (k := k) (bar_isMinProjPresentation hAcycU) hminU
  let eTU := e0U.trans eT'.symm
  obtain ⟨bU, hbUL, hbUR⟩ := barTauEquiv (k := k) (V := U) hAcycU
  let unReg : EnvRegular k (PAlg k U) ≃+ PAlg k U :=
    { toFun := EnvRegular.val, invFun := EnvRegular.mk,
      left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  let eLU : BarTau k U ≃+ PAlg k U :=
    bU.symm.trans (eTU.toAddEquiv.trans (isoL.trans unReg))
  let eRU : BarTau k U ≃+ PAlg k U :=
    bU.symm.trans (eTU.toAddEquiv.trans (isoR.trans unReg))
  refine ⟨eLU, eRU, fun x f g hg => ?_, fun y f g hg => ?_⟩
  · have h1 : bU.symm g = (x ⊗ₜ[k] (1 : (PAlg k U)ᵐᵒᵖ)) • bU.symm f :=
      bU.injective (Subtype.ext (by
        rw [bU.apply_symm_apply, hg, hbUL, bU.apply_symm_apply]))
    change (isoL (eTU (bU.symm g))).val = x * (isoL (eTU (bU.symm f))).val
    rw [h1, eTU.map_smul, hisoL]; exact mul_one _
  · have h1 : bU.symm g = ((1 : PAlg k U) ⊗ₜ[k] MulOpposite.op y) • bU.symm f :=
      bU.injective (Subtype.ext (by
        rw [bU.apply_symm_apply, hg, hbUR, bU.apply_symm_apply]))
    change (isoR (eTU (bU.symm g))).val = (isoR (eTU (bU.symm f))).val * y
    rw [h1, eTU.map_smul, hisoR]; exact congrArg (· * y) (one_mul _)

/-- `A3Source` is acyclic. -/
lemma isAcyclic_a3Source : IsAcyclic A3Source := by
  -- A3Source is quiver-isomorphic to QOpp A3Sink!
  intro v p
  let toSink : A3Source → A3Sink := fun a => ⟨a.1, a.2⟩
  let toOp : ∀ {a b : A3Source}, (a ⟶ b) →
      (@QOpp.op A3Sink (toSink a) ⟶ @QOpp.op A3Sink (toSink b)) := fun {a b} e => by
    exact match a, b, e with
    | ⟨1, _⟩, ⟨0, _⟩, _ => @QOppHom.op A3Sink instQuiverA3Sink _ _ a3SinkArr01
    | ⟨1, _⟩, ⟨2, _⟩, _ => @QOppHom.op A3Sink instQuiverA3Sink _ _ a3SinkArr21
    | ⟨0, _⟩, ⟨0, _⟩, e => e.elim
    | ⟨0, _⟩, ⟨1, _⟩, e => e.elim
    | ⟨0, _⟩, ⟨2, _⟩, e => e.elim
    | ⟨1, _⟩, ⟨1, _⟩, e => e.elim
    | ⟨2, _⟩, ⟨0, _⟩, e => e.elim
    | ⟨2, _⟩, ⟨1, _⟩, e => e.elim
    | ⟨2, _⟩, ⟨2, _⟩, e => e.elim
    | ⟨_ + 3, ha⟩, _, _ => absurd ha (by omega)
    | _, ⟨_ + 3, hb⟩, _ => absurd hb (by omega)
  let mapP : ∀ {a b : A3Source}, Quiver.Path a b →
      Quiver.Path (@QOpp.op A3Sink (toSink a)) (@QOpp.op A3Sink (toSink b)) := by
    intro a b q; induction q with
    | nil => exact .nil
    | cons _ e ih => exact ih.cons (toOp e)
  have hlen : ∀ {a b : A3Source} (q : Quiver.Path a b), (mapP q).length = q.length := by
    intro a b q; induction q with
    | nil => rfl
    | cons _ _ ih => simp [mapP, ih]
  exact (hlen p).symm.trans
    (@isAcyclic_opposite A3Sink instQuiverA3Sink isAcyclic_a3Sink (QOpp.op (toSink v)) (mapP p))

/-- `A3Source` sufficiency follows instantly from `a3Sink_isos` via `barTauOpEquiv`! -/
lemma a3Source_isos (k : Type) [Field k] :
    ∃ (eL eR : BarTau k A3Source ≃+ PAlg k A3Source),
      (∀ (x : PAlg k A3Source) (f g : BarTau k A3Source), g.1 = barTauLAct x f.1 → eL g = x * eL f) ∧
      (∀ (y : PAlg k A3Source) (f g : BarTau k A3Source), g.1 = barTauRAct y f.1 → eR g = eR f * y) := by
  have hAcycOp : IsAcyclic (QOpp A3Sink) := isAcyclic_opposite isAcyclic_a3Sink
  obtain ⟨eL, eR, heL, heR⟩ := a3Sink_isos k
  obtain ⟨eOp, hOpRL, hOpLR⟩ := barTauOpEquiv (k := k) (W := A3Sink)
  let eL_op : BarTau k (QOpp A3Sink) ≃+ PAlg k (QOpp A3Sink) :=
    eOp.symm.trans (eR.trans (MulOpposite.opAddEquiv.trans opPAlgEquiv.toAddEquiv))
  let eR_op : BarTau k (QOpp A3Sink) ≃+ PAlg k (QOpp A3Sink) :=
    eOp.symm.trans (eL.trans (MulOpposite.opAddEquiv.trans opPAlgEquiv.toAddEquiv))
  have hOp : ∃ (fL fR : BarTau k (QOpp A3Sink) ≃+ PAlg k (QOpp A3Sink)),
      (∀ (z : PAlg k (QOpp A3Sink)) (g g' : BarTau k (QOpp A3Sink)),
        g'.1 = barTauLAct z g.1 → fL g' = z * fL g) ∧
      (∀ (z : PAlg k (QOpp A3Sink)) (g g' : BarTau k (QOpp A3Sink)),
        g'.1 = barTauRAct z g.1 → fR g' = fR g * z) := by
    refine ⟨eL_op, eR_op, fun z g g' hg' => ?_, fun z g g' hg' => ?_⟩
    · obtain ⟨y, rfl⟩ : ∃ y : PAlg k A3Sink, opPAlgEquiv (MulOpposite.op y) = z :=
        ⟨MulOpposite.unop (opPAlgEquiv.symm z), by simp⟩
      obtain ⟨f, rfl⟩ : ∃ f : BarTau k A3Sink, eOp f = g := ⟨eOp.symm g, eOp.apply_symm_apply g⟩
      have hact : (eOp.symm g').1 = barTauRAct y f.1 := by
        funext t
        have h1 := congrFun (hg'.trans (hOpRL y f).2) (idx1ToOp t)
        have h2 : (eOp.symm g').1 t = g'.1 (idx1ToOp t) := by have h0 := congrFun (hOpRL 0 (eOp.symm g')).1 t; rw [eOp.apply_symm_apply] at h0; exact h0.symm
        have h3 : idx1OpTo (idx1ToOp t) = t := by rcases t with ⟨_, _, _, _, _, _, _⟩; simp [idx1OpTo, idx1ToOp]
        rw [h2, h1]; exact congrArg (barTauRAct y f.1) h3
      change opPAlgEquiv (MulOpposite.op (eR (eOp.symm g'))) =
        opPAlgEquiv (MulOpposite.op y) * opPAlgEquiv (MulOpposite.op (eR (eOp.symm (eOp f))))
      rw [heR y f (eOp.symm g') hact, eOp.symm_apply_apply, ← map_mul, ← MulOpposite.op_mul]
    · obtain ⟨x, rfl⟩ : ∃ x : PAlg k A3Sink, opPAlgEquiv (MulOpposite.op x) = z :=
        ⟨MulOpposite.unop (opPAlgEquiv.symm z), by simp⟩
      obtain ⟨f, rfl⟩ : ∃ f : BarTau k A3Sink, eOp f = g := ⟨eOp.symm g, eOp.apply_symm_apply g⟩
      have hact : (eOp.symm g').1 = barTauLAct x f.1 := by
        funext t
        have h1 := congrFun (hg'.trans (hOpLR x f)) (idx1ToOp t)
        have h2 : (eOp.symm g').1 t = g'.1 (idx1ToOp t) := by have h0 := congrFun (hOpRL 0 (eOp.symm g')).1 t; rw [eOp.apply_symm_apply] at h0; exact h0.symm
        have h3 : idx1OpTo (idx1ToOp t) = t := by rcases t with ⟨_, _, _, _, _, _, _⟩; simp [idx1OpTo, idx1ToOp]
        rw [h2, h1]; exact congrArg (barTauLAct x f.1) h3
      change opPAlgEquiv (MulOpposite.op (eL (eOp.symm g'))) =
        opPAlgEquiv (MulOpposite.op (eL (eOp.symm (eOp f)))) * opPAlgEquiv (MulOpposite.op x)
      rw [heL x f (eOp.symm g') hact, eOp.symm_apply_apply, ← map_mul, ← MulOpposite.op_mul]
  have hiso : IsQuiverIso A3Source (QOpp A3Sink) :=
    ⟨{ toFun := fun v => @QOpp.op A3Sink ⟨v.1, v.2⟩
       invFun := fun v => (⟨v.unop.1, v.unop.2⟩ : A3Source)
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨⟨_, _⟩⟩ => rfl },
     fun u v => ⟨(show @Quiver.Hom A3Source instQuiverA3Source u v ≃
         @Quiver.Hom A3Sink instQuiverA3Sink ⟨v.1, v.2⟩ ⟨u.1, u.2⟩ from by
         rcases u with ⟨iu, hu⟩; rcases v with ⟨iv, hv⟩
         dsimp only [Quiver.Hom]
         have hiff : ((iu = 1 ∧ iv = 0) ∨ (iu = 1 ∧ iv = 2)) ↔
             ((iv = 0 ∧ iu = 1) ∨ (iv = 2 ∧ iu = 1)) := by tauto
         by_cases h : (iu = 1 ∧ iv = 0) ∨ (iu = 1 ∧ iv = 2)
         · rw [if_pos h, if_pos (hiff.mp h)]
         · rw [if_neg h, if_neg (mt hiff.mpr h)]).trans
       (@qoppHomEquiv A3Sink instQuiverA3Sink ⟨u.1, u.2⟩ ⟨v.1, v.2⟩)⟩⟩
  have : ∀ a b : A3Source, DecidableEq (a ⟶ b) := fun _ _ => Classical.decEq _
  have : ∀ a b : A3Sink, DecidableEq (a ⟶ b) := fun _ _ => Classical.decEq _
  exact quiverIso_transport_isos isAcyclic_a3Source hAcycOp hiso hOp

/-- Global sufficiency across all weakly connected components of an acyclic finite quiver `V`. -/
lemma main_sufficiency (k : Type) [Field k]
    (V : Type) [Fintype V] [DecidableEq V] [Quiver.{0, 0} V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (hAcyc : IsAcyclic V)
    (hall : ∀ c : Quiver.WeaklyConnectedComponent V,
      IsQuiverIso (ComponentVertex V c) A3Sink ∨
      IsQuiverIso (ComponentVertex V c) A3Source) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k (PAlg k V)) T),
      IsAuslanderReitenTranslate k (EnvAlg k (PAlg k V)) (EnvRegular k (PAlg k V)) T ∧
      IsoAsLeftMod k (PAlg k V) T (EnvRegular k (PAlg k V)) ∧
      IsoAsRightMod k (PAlg k V) T (EnvRegular k (PAlg k V)) := by
  let : DecidableEq (Quiver.WeaklyConnectedComponent V) := Classical.decEq _
  obtain ⟨bV, hbVL, hbVR⟩ := barTauEquiv (k := k) (V := V) hAcyc
  obtain ⟨cEq, hcVal, hcL, hcR⟩ := barTauCompEquiv (k := k) (V := V)
  have hAR_bar : IsAuslanderReitenTranslate k (EnvAlg k (PAlg k V)) (EnvRegular k (PAlg k V))
      (KDual k _ (TransposeOfMap _ (barF (k := k) (V := V)))) :=
    ⟨_, _, _, _, _, _, barF, barG, bar_isMinProjPresentation hAcyc, ⟨LinearEquiv.refl _ _⟩⟩
  let : ∀ (c : Quiver.WeaklyConnectedComponent V) (u v : ComponentVertex V c),
      DecidableEq (u ⟶ v) := fun _ u v => inferInstanceAs (DecidableEq (u.1 ⟶ v.1))
  have hcomp : ∀ c : Quiver.WeaklyConnectedComponent V,
      ∃ (eL eR : BarTau k (ComponentVertex V c) ≃+ PAlg k (ComponentVertex V c)),
        (∀ (x : PAlg k (ComponentVertex V c)) (f g : BarTau k (ComponentVertex V c)),
          g.1 = barTauLAct x f.1 → eL g = x * eL f) ∧
        (∀ (y : PAlg k (ComponentVertex V c)) (f g : BarTau k (ComponentVertex V c)),
          g.1 = barTauRAct y f.1 → eR g = eR f * y) := fun c => by
    rcases hall c with hSink | hSrc
    · exact quiverIso_transport_isos (isAcyclic_component hAcyc c) isAcyclic_a3Sink
        hSink (a3Sink_isos k)
    · exact quiverIso_transport_isos (isAcyclic_component hAcyc c) isAcyclic_a3Source
        hSrc (a3Source_isos k)
  choose eLc eRc heLc heRc using hcomp
  let eLV : BarTau k V ≃+ PAlg k V :=
    { toFun := fun f => ∑ c, compPAlgIncl c (eLc c (cEq f c))
      invFun := fun x => cEq.symm fun c => (eLc c).symm (compPAlgProj c x)
      map_add' := fun f g => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [map_add, Pi.add_apply, map_add, map_add]
      left_inv := fun f => cEq.injective (funext fun c₀ => by
        simp only [AddEquiv.apply_symm_apply, map_sum]
        rw [Finset.sum_eq_single c₀]
        · rw [compPAlgProj_incl, AddEquiv.symm_apply_apply]
        · intro c _ hne; rw [compPAlgProj_incl_ne hne, map_zero]
        · simp)
      right_inv := fun x => by
        simp only [AddEquiv.apply_symm_apply]
        exact compPAlg_sum x }
  let eRV : BarTau k V ≃+ PAlg k V :=
    { toFun := fun f => ∑ c, compPAlgIncl c (eRc c (cEq f c))
      invFun := fun y => cEq.symm fun c => (eRc c).symm (compPAlgProj c y)
      map_add' := fun f g => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [map_add, Pi.add_apply, map_add, map_add]
      left_inv := fun f => cEq.injective (funext fun c₀ => by
        simp only [AddEquiv.apply_symm_apply, map_sum]
        rw [Finset.sum_eq_single c₀]
        · rw [compPAlgProj_incl, AddEquiv.symm_apply_apply]
        · intro c _ hne; rw [compPAlgProj_incl_ne hne, map_zero]
        · simp)
      right_inv := fun y => by
        simp only [AddEquiv.apply_symm_apply]
        exact compPAlg_sum y }
  let toReg : PAlg k V ≃+ EnvRegular k (PAlg k V) :=
    { toFun := EnvRegular.mk, invFun := EnvRegular.val,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl, map_add' := fun _ _ => rfl }
  refine ⟨KDual k _ (TransposeOfMap _ (barF (k := k) (V := V))), inferInstance, inferInstance,
    hAR_bar, ?_, ?_⟩
  · refine ⟨bV.trans (eLV.trans toReg), fun x ψ => congrArg EnvRegular.mk (Eq.trans ?_ (mul_one _).symm)⟩
    change ∑ c, compPAlgIncl c (eLc c (cEq (bV ((x ⊗ₜ[k] 1) • ψ)) c)) =
      x * ∑ c, compPAlgIncl c (eLc c (cEq (bV ψ) c))
    conv_rhs => rw [← compPAlg_sum x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single c]
    · rw [← compPAlgIncl_mul]
      exact congrArg (compPAlgIncl c) (heLc c (compPAlgProj c x) (cEq (bV ψ) c)
        (cEq (bV ((x ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) • ψ)) c) (funext fun t => by
          rw [hcVal, hbVL x ψ]; exact hcL x (bV ψ) c t))
    · intro c' _ hne; exact compPAlgIncl_orth hne _ _
    · simp
  · refine ⟨bV.trans (eRV.trans toReg), fun y ψ => congrArg EnvRegular.mk (Eq.trans ?_ (congrArg (· * y) (one_mul _)).symm)⟩
    change ∑ c, compPAlgIncl c (eRc c (cEq (bV ((1 ⊗ₜ[k] MulOpposite.op y) • ψ)) c)) =
      (∑ c, compPAlgIncl c (eRc c (cEq (bV ψ) c))) * y
    conv_rhs => rw [← compPAlg_sum y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · rw [← compPAlgIncl_mul]
      exact congrArg (compPAlgIncl c) (heRc c (compPAlgProj c y) (cEq (bV ψ) c)
        (cEq (bV (((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y) • ψ)) c) (funext fun t => by
          rw [hcVal, hbVR y ψ]; exact hcR y (bV ψ) c t))
    · intro c' _ hne; exact compPAlgIncl_orth hne.symm _ _
    · simp

/-- Restrict global left and right `BarTau k V ≃+ PAlg k V` isomorphisms to component `c`. -/
lemma main_necessity_comp {k V : Type} [Field k] [Fintype V] [DecidableEq V]
    [Quiver.{0, 0} V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (hAcyc : IsAcyclic V)
    (eLV : BarTau k V ≃+ PAlg k V)
    (heLV : ∀ (x : PAlg k V) (f : BarTau k V),
      eLV ⟨barTauLAct x f.1, barTauLAct_mem hAcyc x f⟩ = x * eLV f)
    (eRV : BarTau k V ≃+ PAlg k V)
    (heRV : ∀ (y : PAlg k V) (f : BarTau k V),
      eRV ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩ = eRV f * y)
    (c : Quiver.WeaklyConnectedComponent V) :
    IsQuiverIso (ComponentVertex V c) A3Sink ∨
    IsQuiverIso (ComponentVertex V c) A3Source := by
  let : DecidableEq (Quiver.WeaklyConnectedComponent V) := Classical.decEq _
  obtain ⟨cEq, hcVal, hcL, hcR⟩ := barTauCompEquiv (k := k) (V := V)
  let W := ComponentVertex V c
  have hAcycW : IsAcyclic W := isAcyclic_component hAcyc c
  have : Nonempty W := component_nonempty c
  let : ∀ u v : W, DecidableEq (u ⟶ v) := fun u v => inferInstanceAs (DecidableEq (u.1 ⟶ v.1))
  let btIncl : BarTau k W →+ BarTau k V :=
    { toFun := fun g => cEq.symm (Pi.single c g)
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by rw [Pi.single_add, map_add] }
  have hbtIncl_L : ∀ (x : PAlg k W) (g : BarTau k W),
      ⟨barTauLAct (compPAlgIncl c x) (btIncl g).1,
        barTauLAct_mem hAcyc (compPAlgIncl c x) (btIncl g)⟩ =
      btIncl ⟨barTauLAct x g.1, barTauLAct_mem hAcycW x g⟩ := fun x g => by
    apply cEq.injective; funext c'
    have h1 : cEq ⟨barTauLAct (compPAlgIncl c x) (btIncl g).1,
        barTauLAct_mem hAcyc _ _⟩ c' =
        ⟨barTauLAct (compPAlgProj c' (compPAlgIncl c x)) (cEq (btIncl g) c').1,
          barTauLAct_mem (isAcyclic_component hAcyc c') _ _⟩ :=
      Subtype.ext (funext fun t => (hcVal _ _ t).trans (hcL _ _ c' t))
    rw [h1]; change _ = cEq (cEq.symm (Pi.single c _)) c'; rw [cEq.apply_symm_apply]
    by_cases hcc : c' = c
    · cases hcc; rw [Pi.single_eq_same, compPAlgProj_incl]
      have hbg : cEq (btIncl g) c = g := by change cEq (cEq.symm (Pi.single c g)) c = g; rw [cEq.apply_symm_apply, Pi.single_eq_same]
      simp only [hbg]
    · rw [compPAlgProj_incl_ne (Ne.symm hcc), Pi.single_eq_of_ne hcc]; apply Subtype.ext; exact barTauLAct_zero (cEq (btIncl g) c').1
  have hbtIncl_R : ∀ (y : PAlg k W) (g : BarTau k W),
      ⟨barTauRAct (compPAlgIncl c y) (btIncl g).1,
        barTauRAct_mem hAcyc (compPAlgIncl c y) (btIncl g)⟩ =
      btIncl ⟨barTauRAct y g.1, barTauRAct_mem hAcycW y g⟩ := fun y g => by
    apply cEq.injective; funext c'
    have h1 : cEq ⟨barTauRAct (compPAlgIncl c y) (btIncl g).1,
        barTauRAct_mem hAcyc _ _⟩ c' =
        ⟨barTauRAct (compPAlgProj c' (compPAlgIncl c y)) (cEq (btIncl g) c').1,
          barTauRAct_mem (isAcyclic_component hAcyc c') _ _⟩ :=
      Subtype.ext (funext fun t => (hcVal _ _ t).trans (hcR _ _ c' t))
    rw [h1]; change _ = cEq (cEq.symm (Pi.single c _)) c'; rw [cEq.apply_symm_apply]
    by_cases hcc : c' = c
    · cases hcc; rw [Pi.single_eq_same, compPAlgProj_incl]
      have hbg : cEq (btIncl g) c = g := by change cEq (cEq.symm (Pi.single c g)) c = g; rw [cEq.apply_symm_apply, Pi.single_eq_same]
      simp only [hbg]
    · rw [compPAlgProj_incl_ne (Ne.symm hcc), Pi.single_eq_of_ne hcc]; apply Subtype.ext; exact barTauRAct_zero (cEq (btIncl g) c').1
  have hact1_L : ∀ g : BarTau k W,
      (⟨barTauLAct (1 : PAlg k W) g.1, barTauLAct_mem hAcycW 1 g⟩ : BarTau k W) = g := fun g => by
    let : Module (PAlg k W) (BarTau k W) := barTauLeftModule (k := k) hAcycW
    exact one_smul (PAlg k W) g
  have hact1_R : ∀ g : BarTau k W,
      ⟨barTauRAct (1 : PAlg k W) g.1, barTauRAct_mem hAcycW 1 g⟩ = g := fun g => by
    obtain ⟨bW, _, hbWR⟩ := barTauEquiv (k := k) (V := W) hAcycW
    apply Subtype.ext
    have h1w := hbWR 1 (bW.symm g); rw [bW.apply_symm_apply] at h1w; dsimp only; rw [← h1w]
    change (bW ((1 : EnvAlg k (PAlg k W)) • bW.symm g)).1 = g.1
    rw [one_smul, bW.apply_symm_apply]
  let eLW : BarTau k W ≃+ PAlg k W :=
    { toFun := fun g => compPAlgProj c (eLV (btIncl g))
      invFun := fun x => cEq (eLV.symm (compPAlgIncl c x)) c
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      left_inv := fun g => by
        have h1 : compPAlgIncl c (compPAlgProj c (eLV (btIncl g))) = eLV (btIncl g) := by
          rw [← (compPAlg_mul_incl_one c _).1, ← heLV, hbtIncl_L, hact1_L]
        change cEq (eLV.symm (compPAlgIncl c (compPAlgProj c (eLV (btIncl g))))) c = g
        rw [h1, eLV.symm_apply_apply]; change cEq (cEq.symm (Pi.single c g)) c = g
        rw [cEq.apply_symm_apply, Pi.single_eq_same]
      right_inv := fun x => by
        set f := eLV.symm (compPAlgIncl c x)
        have hbt : btIncl (cEq f c) =
            ⟨barTauLAct (compPAlgIncl c 1) f.1, barTauLAct_mem hAcyc _ f⟩ := by
          apply cEq.injective; funext c'
          have h1 : cEq ⟨barTauLAct (compPAlgIncl c 1) f.1, barTauLAct_mem hAcyc _ f⟩ c' =
              ⟨barTauLAct (compPAlgProj c' (compPAlgIncl c 1)) (cEq f c').1,
                barTauLAct_mem (isAcyclic_component hAcyc c') _ _⟩ :=
            Subtype.ext (funext fun t => (hcVal _ _ t).trans (hcL _ _ c' t))
          rw [h1]; change cEq (cEq.symm (Pi.single c _)) c' = _; rw [cEq.apply_symm_apply]
          by_cases hcc : c' = c
          · cases hcc; rw [Pi.single_eq_same, compPAlgProj_incl, hact1_L]
          · rw [Pi.single_eq_of_ne hcc, compPAlgProj_incl_ne (Ne.symm hcc)]; apply Subtype.ext; exact (barTauLAct_zero (cEq f c').1).symm
        change compPAlgProj c (eLV (btIncl (cEq f c))) = x
        rw [hbt, heLV, show eLV f = compPAlgIncl c x from eLV.apply_symm_apply _,
          (compPAlg_mul_incl_one c _).1, compPAlgProj_incl, compPAlgProj_incl] }
  let eRW : BarTau k W ≃+ PAlg k W :=
    { toFun := fun g => compPAlgProj c (eRV (btIncl g))
      invFun := fun y => cEq (eRV.symm (compPAlgIncl c y)) c
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      left_inv := fun g => by
        have h1 : compPAlgIncl c (compPAlgProj c (eRV (btIncl g))) = eRV (btIncl g) := by
          rw [← (compPAlg_mul_incl_one c _).2, ← heRV, hbtIncl_R, hact1_R]
        change cEq (eRV.symm (compPAlgIncl c (compPAlgProj c (eRV (btIncl g))))) c = g
        rw [h1, eRV.symm_apply_apply]; change cEq (cEq.symm (Pi.single c g)) c = g
        rw [cEq.apply_symm_apply, Pi.single_eq_same]
      right_inv := fun y => by
        set f := eRV.symm (compPAlgIncl c y)
        have hbt : btIncl (cEq f c) =
            ⟨barTauRAct (compPAlgIncl c 1) f.1, barTauRAct_mem hAcyc _ f⟩ := by
          apply cEq.injective; funext c'
          have h1 : cEq ⟨barTauRAct (compPAlgIncl c 1) f.1, barTauRAct_mem hAcyc _ f⟩ c' =
              ⟨barTauRAct (compPAlgProj c' (compPAlgIncl c 1)) (cEq f c').1,
                barTauRAct_mem (isAcyclic_component hAcyc c') _ _⟩ :=
            Subtype.ext (funext fun t => (hcVal _ _ t).trans (hcR _ _ c' t))
          rw [h1]; change cEq (cEq.symm (Pi.single c _)) c' = _; rw [cEq.apply_symm_apply]
          by_cases hcc : c' = c
          · cases hcc; rw [Pi.single_eq_same, compPAlgProj_incl, hact1_R]
          · rw [Pi.single_eq_of_ne hcc, compPAlgProj_incl_ne (Ne.symm hcc)]; apply Subtype.ext; exact (barTauRAct_zero (cEq f c').1).symm
        change compPAlgProj c (eRV (btIncl (cEq f c))) = y
        rw [hbt, heRV, show eRV f = compPAlgIncl c y from eRV.apply_symm_apply _,
          (compPAlg_mul_incl_one c _).2, compPAlgProj_incl, compPAlgProj_incl] }
  exact connected_necessity hAcycW (component_connected c) eLW
    (fun x g => by
      change compPAlgProj c (eLV (btIncl _)) = x * compPAlgProj c (eLV (btIncl g))
      rw [← hbtIncl_L, heLV, map_mul, compPAlgProj_incl])
    eRW
    (fun y g => by
      change compPAlgProj c (eRV (btIncl _)) = compPAlgProj c (eRV (btIncl g)) * y
      rw [← hbtIncl_R, heRV, map_mul, compPAlgProj_incl])

/-- Complete proof of the classification theorem for `mo-364303`! -/
theorem main_proof :
    ∀ (k : Type) [Field k]
      (V : Type) [Fintype V] [Quiver.{0, 0} V] [∀ u v : V, Fintype (u ⟶ v)],
      IsAcyclic V →
      ((∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k (PathAlg k V)) T),
          IsAuslanderReitenTranslate k (EnvAlg k (PathAlg k V))
            (EnvRegular k (PathAlg k V)) T ∧
          IsoAsLeftMod k (PathAlg k V) T (EnvRegular k (PathAlg k V)) ∧
          IsoAsRightMod k (PathAlg k V) T (EnvRegular k (PathAlg k V))) ↔
        ∀ c : Quiver.WeaklyConnectedComponent V,
          IsQuiverIso (ComponentVertex V c) A3Sink ∨
          IsQuiverIso (ComponentVertex V c) A3Source) := by
  intro k _ V _ _ _ hAcyc
  let : DecidableEq V := Classical.decEq V
  let : ∀ u v : V, DecidableEq (u ⟶ v) := fun _ _ => Classical.decEq _
  rw [envIso_congr (pathAlgEquiv (k := k) (V := V))]
  obtain ⟨bV, hbVL, hbVR⟩ := barTauEquiv (k := k) (V := V) hAcyc
  constructor
  · -- Necessity (`→`): restrict left/right isomorphisms to each component `c`!
    rintro ⟨T, iG, iM, hAR, ⟨isoL, hisoL⟩, ⟨isoR, hisoR⟩⟩ c
    let := iG; let := iM
    rcases hAR with ⟨_, _, iG1, iM1, iG0, iM0, _, _, hminV, ⟨eT'⟩⟩
    let := iG1; let := iM1; let := iG0; let := iM0
    obtain ⟨e0V⟩ := arTranslate_unique (k := k) (bar_isMinProjPresentation hAcyc) hminV
    let eTV := e0V.trans eT'.symm
    let unReg : EnvRegular k (PAlg k V) ≃+ PAlg k V :=
      { toFun := EnvRegular.val, invFun := EnvRegular.mk,
        left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    let eLV : BarTau k V ≃+ PAlg k V :=
      bV.symm.trans (eTV.toAddEquiv.trans (isoL.trans unReg))
    let eRV : BarTau k V ≃+ PAlg k V :=
      bV.symm.trans (eTV.toAddEquiv.trans (isoR.trans unReg))
    have heLV : ∀ (x : PAlg k V) (f : BarTau k V),
        eLV ⟨barTauLAct x f.1, barTauLAct_mem hAcyc x f⟩ = x * eLV f := fun x f => by
      have h1 : bV.symm ⟨barTauLAct x f.1, barTauLAct_mem hAcyc x f⟩ =
          (x ⊗ₜ[k] (1 : (PAlg k V)ᵐᵒᵖ)) • bV.symm f :=
        bV.injective (Subtype.ext (by rw [bV.apply_symm_apply, hbVL, bV.apply_symm_apply]))
      change (isoL (eTV (bV.symm _))).val = x * (isoL (eTV (bV.symm f))).val
      rw [h1, eTV.map_smul]; exact (congrArg EnvRegular.val (hisoL x _)).trans (mul_one _)
    have heRV : ∀ (y : PAlg k V) (f : BarTau k V),
        eRV ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩ = eRV f * y := fun y f => by
      have h1 : bV.symm ⟨barTauRAct y f.1, barTauRAct_mem hAcyc y f⟩ =
          ((1 : PAlg k V) ⊗ₜ[k] MulOpposite.op y) • bV.symm f :=
        bV.injective (Subtype.ext (by rw [bV.apply_symm_apply, hbVR, bV.apply_symm_apply]))
      change (isoR (eTV (bV.symm _))).val = (isoR (eTV (bV.symm f))).val * y
      rw [h1, eTV.map_smul]
      exact (congrArg EnvRegular.val (hisoR y _)).trans (congrArg (· * y) (one_mul _))
    exact main_necessity_comp hAcyc eLV heLV eRV heRV c
  · exact main_sufficiency k V hAcyc
end ComponentsAndSufficiency

end Mo364303Part2

theorem OMA.solution : type_of% @OMA.S_mo_364303.main :=
  Mo364303Part2.main_proof
