import OMAStatements.S_mo_291812
import Mathlib

/-!
# Proof of MathOverflow 291812: Facets of the convex hull of well-separated convex bodies

We give a completely self-contained proof in four modular sections:
1. Combinatorial Sperner's lemma on the Kuhn triangulation of the standard d-simplex,
   proved by induction on d via the explicit Kuhn pivot involution.
2. Brouwer's fixed point theorem on the standard simplex (from Sperner's lemma),
   extended to any nonempty compact convex subset of EuclideanSpace ℝ (Fin D) via
   affine embedding into a simplex and nearest-point projection.
3. Well-separated geometry: affine independence of every transversal selection
   (yielding m ≤ n + 1), continuous cofactor normal vector to aff(x₀, …, x_{n-1}),
   and Lipschitz regularized support-point maximizers argmax_{x ∈ K} (⟪u, x⟫ - ε ‖x‖²).
4. Fixed point of the regularized normal-support map F_ε on ∏ i, K (e i), followed by
   compactness passage as ε → 0, yielding the supporting hyperplane L, c and affinely
   independent contact points q i ∈ K (e i) spanning an (n-1)-dimensional exposed face.
-/

open scoped BigOperators RealInnerProductSpace
open Filter Topology Set

namespace OMA_Proof_mo_291812

/-! ## Section 1: Kuhn-Triangulation Sperner's Lemma -/

section KuhnSperner

private lemma even_card_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) :
    s.card % 2 = 0 := by
  suffices ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → t.card % 2 = 0 from
    this s.card s rfl hf_mem hf_inv hf_ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hmem hinv hne
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ t := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let t' := (t.erase x).erase (f x)
      have hfx' : f x ∈ t.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard' : t'.card + 2 = t.card := by
        have h1 : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hfx'
        have h2 : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ z ∈ t', f z ∈ t' := by
        intro z hz
        have hz1 : z ≠ f x := (Finset.mem_erase.mp hz).1
        have hz2 : z ∈ t.erase x := (Finset.mem_erase.mp hz).2
        have hz3 : z ≠ x := (Finset.mem_erase.mp hz2).1
        have hz4 : z ∈ t := (Finset.mem_erase.mp hz2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hz4⟩⟩
        · intro heq
          apply hz3
          have := congrArg f heq
          rw [hinv z hz4, hinv x hx] at this
          exact this
        · intro heq
          apply hz1
          have := congrArg f heq
          rw [hinv z hz4] at this
          exact this
      have hsub : t' ⊆ t := fun z hz =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      have hmod' : t'.card % 2 = 0 :=
        ih t'.card (by omega) t' rfl hmem'
          (fun z hz => hinv z (hsub hz)) (fun z hz => hne z (hsub hz))
      omega

private lemma card_filter_mod_two_eq_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (P B : α → Prop) [DecidablePred P] [DecidablePred B]
    (f : α → α)
    (hf : ∀ x, P x → ¬ B x → P (f x) ∧ ¬ B (f x) ∧ f (f x) = x ∧ f x ≠ x) :
    (Finset.univ.filter P).card % 2 = (Finset.univ.filter (fun x => P x ∧ B x)).card % 2 := by
  have hsplit : (Finset.univ.filter (fun x => P x ∧ B x)).card +
      (Finset.univ.filter (fun x => P x ∧ ¬ B x)).card = (Finset.univ.filter P).card := by
    have hdisj : Disjoint (Finset.univ.filter (fun x => P x ∧ B x))
        (Finset.univ.filter (fun x => P x ∧ ¬ B x)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.2 (Finset.mem_filter.mp hx1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have heven : (Finset.univ.filter (fun x => P x ∧ ¬ B x)).card % 2 = 0 := by
    refine even_card_of_involution _ f ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (hf x hx.2.1 hx.2.2).1, (hf x hx.2.1 hx.2.2).2.1⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (hf x hx.2.1 hx.2.2).2.2.1
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (hf x hx.2.1 hx.2.2).2.2.2
  omega

/-- Extended cumulative coordinates: extVal N z 0 = 0, extVal N z (i+1) = z i, extVal N z (d+1) = N+1. -/
private def extVal (N : ℕ) {d : ℕ} (z : Fin d → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if h : k - 1 < d then z ⟨k - 1, h⟩ else N + 1

private def bary (N : ℕ) {d : ℕ} (z : Fin d → ℕ) (j : Fin (d + 1)) : ℕ :=
  extVal N z (j.val + 1) - extVal N z j.val

private lemma extVal_mono (N : ℕ) {d : ℕ} {z : Fin d → ℕ}
    (hmono : Monotone z) (hle : ∀ i, z i ≤ N + 1) :
    Monotone (extVal N z) := by
  intro k₁ k₂ hk
  unfold extVal
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact hmono (Fin.le_def.mpr (by dsimp; omega))
  · exact hle _
  · omega
  · omega
  · exact le_rfl

private lemma sum_bary (N : ℕ) {d : ℕ} {z : Fin d → ℕ}
    (hmono : Monotone z) (hle : ∀ i, z i ≤ N + 1) :
    ∑ j : Fin (d + 1), bary N z j = N + 1 := by
  have hm := extVal_mono N hmono hle
  have htel : ∀ k : ℕ, k ≤ d + 1 →
      ∑ j : Fin k, (extVal N z (j.val + 1) - extVal N z j.val) = extVal N z k := by
    intro k hk
    induction k with
    | zero => simp [extVal]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ih (by omega)]
      have hle' : extVal N z k ≤ extVal N z (k + 1) := hm (Nat.le_succ k)
      omega
  have h := htel (d + 1) le_rfl
  have hend : extVal N z (d + 1) = N + 1 := by
    unfold extVal
    simp
  simpa [bary, hend] using h

private lemma bary_pos_iff (N : ℕ) {d : ℕ} (z : Fin d → ℕ) (j : Fin (d + 1)) :
    0 < bary N z j ↔ extVal N z j.val < extVal N z (j.val + 1) :=
  Nat.sub_pos_iff_lt

/-- Kuhn d-simplices in the grid {0, …, N+1}^d restricted to monotone tuples. -/
private abbrev KSimplex (d N : ℕ) :=
  { p : (Fin d → Fin (N + 1)) × Equiv.Perm (Fin d) //
    Monotone p.1 ∧ ∀ i j : Fin d, i < j → p.1 i = p.1 j → p.2.symm j < p.2.symm i }

private def kVert {d N : ℕ} (s : KSimplex d N) (k : Fin (d + 1)) : Fin d → ℕ :=
  fun i => (s.1.1 i).val + if (s.1.2.symm i).val < k.val then 1 else 0

private lemma kVert_mono {d N : ℕ} (s : KSimplex d N) (k : Fin (d + 1)) :
    Monotone (kVert s k) := by
  intro i j hij
  dsimp [kVert]
  have hle : s.1.1 i ≤ s.1.1 j := s.2.1 hij
  by_cases heq : s.1.1 i = s.1.1 j
  · have hij' : i < j ∨ i = j := lt_or_eq_of_le hij
    rcases hij' with hlt | rfl
    · have hord : (s.1.2.symm j).val < (s.1.2.symm i).val := s.2.2 i j hlt heq
      rw [heq]
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · omega
      · exact le_rfl
    · exact le_rfl
  · have hlt : (s.1.1 i).val < (s.1.1 j).val := lt_of_le_of_ne hle (fun h => heq (Fin.ext h))
    split_ifs <;> omega

private lemma kVert_le {d N : ℕ} (s : KSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    kVert s k i ≤ N + 1 := by
  dsimp [kVert]
  have := (s.1.1 i).isLt
  split_ifs <;> omega

private lemma kVert_bary_diff_le_two {d N : ℕ} (s : KSimplex d N) (k₁ k₂ : Fin (d + 1))
    (j : Fin (d + 1)) :
    |(bary N (kVert s k₁) j : ℝ) - (bary N (kVert s k₂) j : ℝ)| ≤ 2 := by
  have hext : ∀ m : ℕ, |(extVal N (kVert s k₁) m : ℝ) - (extVal N (kVert s k₂) m : ℝ)| ≤ 1 := by
    intro m
    unfold extVal
    split_ifs with h1 h2
    · simp
    · dsimp [kVert]
      split_ifs <;> norm_num
    · simp
  have h1 : (bary N (kVert s k₁) j : ℝ) =
      (extVal N (kVert s k₁) (j.val + 1) : ℝ) - (extVal N (kVert s k₁) j.val : ℝ) := by
    unfold bary
    rw [Nat.cast_sub (extVal_mono N (kVert_mono s k₁) (kVert_le s k₁) (Nat.le_succ j.val))]
  have h2 : (bary N (kVert s k₂) j : ℝ) =
      (extVal N (kVert s k₂) (j.val + 1) : ℝ) - (extVal N (kVert s k₂) j.val : ℝ) := by
    unfold bary
    rw [Nat.cast_sub (extVal_mono N (kVert_mono s k₂) (kVert_le s k₂) (Nat.le_succ j.val))]
  rw [h1, h2]
  have e1 := hext (j.val + 1)
  have e2 := hext j.val
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith

/-- Cyclic left shift on Fin (d' + 1): k ↦ (k + 1) mod (d' + 1). -/
private def rotLeft (d' : ℕ) : Equiv.Perm (Fin (d' + 1)) where
  toFun k := ⟨(k.val + 1) % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
  invFun k := ⟨(k.val + d') % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    have hk := k.isLt
    by_cases h : k.val + 1 < d' + 1
    · rw [Nat.mod_eq_of_lt h]
      have : k.val + 1 + d' = k.val + (d' + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hk' : k.val = d' := by omega
      rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self d')]
  right_inv k := by
    apply Fin.ext
    dsimp
    have hk := k.isLt
    by_cases h : k.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self d'), Nat.mod_self]
    · have h1 : k.val + d' = (k.val - 1) + (d' + 1) := by omega
      have hlt' : k.val - 1 < d' + 1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt hk]

private lemma rotLeft_apply_last (d' : ℕ) : rotLeft d' (Fin.last d') = 0 := by
  apply Fin.ext; simp [rotLeft]

private lemma rotLeft_symm_zero (d' : ℕ) : (rotLeft d').symm 0 = Fin.last d' := by
  apply Fin.ext; simp [rotLeft]

private lemma rotLeft_symm_pos (d' : ℕ) (k : Fin (d' + 1)) (hk : 0 < k.val) :
    ((rotLeft d').symm k).val = k.val - 1 := by
  dsimp [rotLeft]
  have hlt := k.isLt
  have h1 : k.val + d' = (k.val - 1) + (d' + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma rotLeft_apply_lt (d' : ℕ) (k : Fin (d' + 1)) (hk : k.val < d') :
    (rotLeft d' k).val = k.val + 1 := by
  dsimp [rotLeft]
  exact Nat.mod_eq_of_lt (by omega)

private def isBdy {d' N : ℕ} (s : KSimplex (d' + 1) N) (r : Fin (d' + 2)) : Prop :=
  (r.val = 0 ∧ (s.1.2 0).val = d' ∧ (s.1.1 (Fin.last d')).val = N) ∨
  (r.val = d' + 1 ∧ (s.1.2 (Fin.last d')).val = 0 ∧ (s.1.1 0).val = 0) ∨
  (∃ hr0 : 0 < r.val, ∃ hrd : r.val < d' + 1,
    (s.1.2 ⟨r.val - 1, by omega⟩).val = (s.1.2 ⟨r.val, hrd⟩).val + 1 ∧
    s.1.1 (s.1.2 ⟨r.val, hrd⟩) = s.1.1 (s.1.2 ⟨r.val - 1, by omega⟩))

private instance instDecidableIsBdy {d' N : ℕ} (s : KSimplex (d' + 1) N) (r : Fin (d' + 2)) :
    Decidable (isBdy s r) := by
  unfold isBdy
  infer_instance

/-- Kuhn pivot on non-boundary pairs (s, r). On boundary pairs, returns (s, r). -/
private def kPivot {d' N : ℕ} (x : KSimplex (d' + 1) N × Fin (d' + 2)) :
    KSimplex (d' + 1) N × Fin (d' + 2) :=
  let s := x.1
  let r := x.2
  if hb : isBdy s r then x
  else if hr0 : r.val = 0 then
    let p := s.1.2 0
    have hp_lt : (s.1.1 p).val + 1 < N + 1 := by
      by_cases hpd : p.val = d'
      · have hpeq : p = Fin.last d' := Fin.ext hpd
        have hne : (s.1.1 (Fin.last d')).val ≠ N := by
          intro hN; exact hb (Or.inl ⟨hr0, hpd, hN⟩)
        have := (s.1.1 (Fin.last d')).isLt
        rw [hpeq]; omega
      · have hlt_p : p < Fin.last d' := Fin.lt_def.mpr (by have := p.isLt; simp [Fin.last]; omega)
        have hle : s.1.1 p ≤ s.1.1 (Fin.last d') := s.2.1 (le_of_lt hlt_p)
        have hne_a : s.1.1 p ≠ s.1.1 (Fin.last d') := by
          intro heq
          have hord := s.2.2 p (Fin.last d') hlt_p heq
          have hp0 : s.1.2.symm p = 0 := s.1.2.symm_apply_apply 0
          rw [hp0] at hord
          exact Nat.not_lt_zero _ hord
        have hlt_a : (s.1.1 p).val < (s.1.1 (Fin.last d')).val :=
          lt_of_le_of_ne hle (fun h => hne_a (Fin.ext h))
        have := (s.1.1 (Fin.last d')).isLt
        omega
    let a' : Fin (d' + 1) → Fin (N + 1) := fun i =>
      if hi : i = p then ⟨(s.1.1 p).val + 1, hp_lt⟩ else s.1.1 i
    let π' : Equiv.Perm (Fin (d' + 1)) := (rotLeft d').trans s.1.2
    have hmono' : Monotone a' := by
      intro i j hij
      dsimp only [a']
      by_cases hi : i = p <;> by_cases hj : j = p
      · simp only [hi, hj, ↓reduceDIte]; exact le_rfl
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : p < j := lt_of_le_of_ne (hi ▸ hij) (fun h => hj h.symm)
        have hle : s.1.1 p ≤ s.1.1 j := s.2.1 (le_of_lt hlt)
        have hne_a : s.1.1 p ≠ s.1.1 j := by
          intro heq
          have hord := s.2.2 p j hlt heq
          have hp0 : s.1.2.symm p = 0 := s.1.2.symm_apply_apply 0
          rw [hp0] at hord
          exact Nat.not_lt_zero _ hord
        have hlt_a : (s.1.1 p).val < (s.1.1 j).val := lt_of_le_of_ne hle (fun h => hne_a (Fin.ext h))
        exact Fin.le_def.mpr (by dsimp; omega)
      · simp only [hi, hj, ↓reduceDIte]
        have hle : (s.1.1 i).val ≤ (s.1.1 p).val := s.2.1 (hj ▸ hij)
        exact Fin.le_def.mpr (by dsimp; omega)
      · simp only [hi, hj, ↓reduceDIte]; exact s.2.1 hij
    have hord' : ∀ i j : Fin (d' + 1), i < j → a' i = a' j → π'.symm j < π'.symm i := by
      intro i j hij heq
      have hsymm : ∀ z, π'.symm z = (rotLeft d').symm (s.1.2.symm z) := fun _ => rfl
      rw [hsymm, hsymm]
      dsimp only [a'] at heq
      by_cases hi : i = p <;> by_cases hj : j = p
      · exact absurd (hi.trans hj.symm) (ne_of_lt hij)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hp0 : s.1.2.symm i = 0 := hi ▸ s.1.2.symm_apply_apply 0
        rw [hp0, rotLeft_symm_zero]
        have hj0 : s.1.2.symm j ≠ 0 := by
          intro h0
          have : j = p := by rw [← s.1.2.apply_symm_apply j, h0]
          exact hj this
        have hpos : 0 < (s.1.2.symm j).val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        exact Fin.lt_def.mpr (by
          rw [rotLeft_symm_pos d' _ hpos, Fin.val_last]
          have := (s.1.2.symm j).isLt; omega)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hle : (s.1.1 i).val ≤ (s.1.1 p).val := s.2.1 (le_of_lt (hj ▸ hij))
        have hval : (s.1.1 i).val = (s.1.1 p).val + 1 := congrArg Fin.val heq
        omega
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hord : (s.1.2.symm j).val < (s.1.2.symm i).val := s.2.2 i j hij heq
        have hi0 : 0 < (s.1.2.symm i).val := by
          have : s.1.2.symm i ≠ 0 := fun h0 => hi (by rw [← s.1.2.apply_symm_apply i, h0])
          exact Nat.pos_of_ne_zero (fun h => this (Fin.ext h))
        have hj0 : 0 < (s.1.2.symm j).val := by
          have : s.1.2.symm j ≠ 0 := fun h0 => hj (by rw [← s.1.2.apply_symm_apply j, h0])
          exact Nat.pos_of_ne_zero (fun h => this (Fin.ext h))
        exact Fin.lt_def.mpr (by
          rw [rotLeft_symm_pos d' _ hj0, rotLeft_symm_pos d' _ hi0]
          omega)
    (⟨(a', π'), hmono', hord'⟩, Fin.last (d' + 1))
  else if hrd : r.val = d' + 1 then
    let q := s.1.2 (Fin.last d')
    have hq_pos : 0 < (s.1.1 q).val := by
      by_cases hq0 : q.val = 0
      · have hqeq : q = 0 := Fin.ext hq0
        have hne : (s.1.1 0).val ≠ 0 := fun h0 => hb (Or.inr (Or.inl ⟨hrd, hq0, h0⟩))
        rw [hqeq]; omega
      · have hlt_q : (0 : Fin (d' + 1)) < q := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
        have hle : s.1.1 0 ≤ s.1.1 q := s.2.1 (le_of_lt hlt_q)
        have hne_a : s.1.1 0 ≠ s.1.1 q := by
          intro heq
          have hord := s.2.2 0 q hlt_q heq
          have hql : s.1.2.symm q = Fin.last d' := s.1.2.symm_apply_apply (Fin.last d')
          rw [hql] at hord
          have := (s.1.2.symm 0).isLt
          exact absurd hord (not_lt.mpr (Nat.le_of_lt_succ this))
        have hlt_a : (s.1.1 0).val < (s.1.1 q).val :=
          lt_of_le_of_ne hle (fun h => hne_a (Fin.ext h))
        omega
    let a' : Fin (d' + 1) → Fin (N + 1) := fun i =>
      if hi : i = q then ⟨(s.1.1 q).val - 1, by have := (s.1.1 q).isLt; omega⟩ else s.1.1 i
    let π' : Equiv.Perm (Fin (d' + 1)) := (rotLeft d').symm.trans s.1.2
    have hmono' : Monotone a' := by
      intro i j hij
      dsimp only [a']
      by_cases hi : i = q <;> by_cases hj : j = q
      · simp only [hi, hj, ↓reduceDIte]; exact le_rfl
      · simp only [hi, hj, ↓reduceDIte]
        have hle : (s.1.1 q).val ≤ (s.1.1 j).val := s.2.1 (hi ▸ hij)
        exact Fin.le_def.mpr (by dsimp; omega)
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : i < q := lt_of_le_of_ne (hj ▸ hij) hi
        have hle : s.1.1 i ≤ s.1.1 q := s.2.1 (le_of_lt hlt)
        have hne_a : s.1.1 i ≠ s.1.1 q := by
          intro heq
          have hord := s.2.2 i q hlt heq
          have hql : s.1.2.symm q = Fin.last d' := s.1.2.symm_apply_apply (Fin.last d')
          rw [hql] at hord
          have := (s.1.2.symm i).isLt
          exact absurd hord (not_lt.mpr (Nat.le_of_lt_succ this))
        have hlt_a : (s.1.1 i).val < (s.1.1 q).val := lt_of_le_of_ne hle (fun h => hne_a (Fin.ext h))
        exact Fin.le_def.mpr (by dsimp; omega)
      · simp only [hi, hj, ↓reduceDIte]; exact s.2.1 hij
    have hord' : ∀ i j : Fin (d' + 1), i < j → a' i = a' j → π'.symm j < π'.symm i := by
      intro i j hij heq
      have hsymm : ∀ z, π'.symm z = rotLeft d' (s.1.2.symm z) := fun _ => rfl
      rw [hsymm, hsymm]
      dsimp only [a'] at heq
      by_cases hi : i = q <;> by_cases hj : j = q
      · exact absurd (hi.trans hj.symm) (ne_of_lt hij)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hle : (s.1.1 q).val ≤ (s.1.1 j).val := s.2.1 (le_of_lt (hi ▸ hij))
        have hval : (s.1.1 q).val - 1 = (s.1.1 j).val := congrArg Fin.val heq
        omega
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hql : s.1.2.symm j = Fin.last d' := hj ▸ s.1.2.symm_apply_apply (Fin.last d')
        rw [hql, rotLeft_apply_last]
        have hil : s.1.2.symm i ≠ Fin.last d' := fun h =>
          hi (by rw [← s.1.2.apply_symm_apply i, h])
        have hilt : (s.1.2.symm i).val < d' := by
          have := (s.1.2.symm i).isLt
          have hne' : (s.1.2.symm i).val ≠ d' := fun h => hil (Fin.ext h)
          omega
        exact Fin.lt_def.mpr (by rw [rotLeft_apply_lt d' _ hilt]; simp)
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hord : (s.1.2.symm j).val < (s.1.2.symm i).val := s.2.2 i j hij heq
        have hil : (s.1.2.symm i).val < d' := by
          have hne' : s.1.2.symm i ≠ Fin.last d' := fun h =>
            hi (by rw [← s.1.2.apply_symm_apply i, h])
          have := (s.1.2.symm i).isLt
          have hne'' : (s.1.2.symm i).val ≠ d' := fun h => hne' (Fin.ext h)
          omega
        have hjl : (s.1.2.symm j).val < d' := by omega
        exact Fin.lt_def.mpr (by
          rw [rotLeft_apply_lt d' _ hjl, rotLeft_apply_lt d' _ hil]
          omega)
    (⟨(a', π'), hmono', hord'⟩, 0)
  else
    have hr0' : 0 < r.val := Nat.pos_of_ne_zero hr0
    have hrd' : r.val < d' + 1 := by have := r.isLt; omega
    let r1 : Fin (d' + 1) := ⟨r.val - 1, by omega⟩
    let r2 : Fin (d' + 1) := ⟨r.val, hrd'⟩
    let π' : Equiv.Perm (Fin (d' + 1)) := (Equiv.swap r1 r2).trans s.1.2
    have hord' : ∀ i j : Fin (d' + 1), i < j → s.1.1 i = s.1.1 j → π'.symm j < π'.symm i := by
      intro i j hij heq
      have hord : (s.1.2.symm j).val < (s.1.2.symm i).val := s.2.2 i j hij heq
      have hsymm : ∀ z, π'.symm z = Equiv.swap r1 r2 (s.1.2.symm z) := fun _ => rfl
      rw [hsymm, hsymm]
      by_cases hj1 : s.1.2.symm j = r1
      · by_cases hi2 : s.1.2.symm i = r2
        · exfalso
          have hp : j = s.1.2 r1 := by rw [← hj1, s.1.2.apply_symm_apply]
          have hq : i = s.1.2 r2 := by rw [← hi2, s.1.2.apply_symm_apply]
          by_cases hadj : j.val = i.val + 1
          · exact hb (Or.inr (Or.inr ⟨hr0', hrd', by rwa [← hp, ← hq], by rwa [← hp, ← hq]⟩))
          · have hmid_lt : i.val + 1 < d' + 1 := by have := j.isLt; omega
            let m : Fin (d' + 1) := ⟨i.val + 1, hmid_lt⟩
            have him : i < m := Fin.lt_def.mpr (Nat.lt_succ_self _)
            have hmj : m < j := Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp [m]; omega)
            have hle1 : s.1.1 i ≤ s.1.1 m := s.2.1 (le_of_lt him)
            have hle2 : s.1.1 m ≤ s.1.1 j := s.2.1 (le_of_lt hmj)
            have hmeq1 : s.1.1 i = s.1.1 m := le_antisymm hle1 (heq ▸ hle2)
            have hmeq2 : s.1.1 m = s.1.1 j := le_antisymm hle2 (heq ▸ hle1)
            have h1 : (s.1.2.symm m).val < (s.1.2.symm i).val := s.2.2 i m him hmeq1
            have h2 : (s.1.2.symm j).val < (s.1.2.symm m).val := s.2.2 m j hmj hmeq2
            rw [hi2] at h1; rw [hj1] at h2
            dsimp [r1, r2] at h1 h2
            omega
        · have hi1 : s.1.2.symm i ≠ r1 := fun h => by rw [hj1, h] at hord; exact lt_irrefl _ hord
          rw [hj1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hne_i : (s.1.2.symm i).val ≠ r.val := fun h => hi2 (Fin.ext h)
          rw [hj1] at hord
          dsimp [r1] at hord
          exact Fin.lt_def.mpr (by dsimp [r2]; omega)
      · by_cases hj2 : s.1.2.symm j = r2
        · have hi1 : s.1.2.symm i ≠ r1 := by
            intro h; rw [hj2, h] at hord; dsimp [r1, r2] at hord; omega
          have hi2 : s.1.2.symm i ≠ r2 := fun h => by rw [hj2, h] at hord; exact lt_irrefl _ hord
          rw [hj2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          rw [hj2] at hord; dsimp [r2] at hord
          exact Fin.lt_def.mpr (by dsimp [r1]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          by_cases hi1 : s.1.2.symm i = r1
          · rw [hi1, Equiv.swap_apply_left]
            rw [hi1] at hord; dsimp [r1] at hord
            exact Fin.lt_def.mpr (by dsimp [r2]; omega)
          · by_cases hi2 : s.1.2.symm i = r2
            · rw [hi2, Equiv.swap_apply_right]
              rw [hi2] at hord; dsimp [r2] at hord
              have hne_j : (s.1.2.symm j).val ≠ r.val - 1 := fun h => hj1 (Fin.ext h)
              exact Fin.lt_def.mpr (by dsimp [r1]; omega)
            · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]; exact Fin.lt_def.mpr hord
    (⟨(s.1.1, π'), s.2.1, hord'⟩, r)

private lemma kPivot_props {d' N : ℕ} (s : KSimplex (d' + 1) N) (r : Fin (d' + 2))
    (hb : ¬ isBdy s r) :
    ¬ isBdy (kPivot (s, r)).1 (kPivot (s, r)).2 ∧
    kPivot (kPivot (s, r)) = (s, r) ∧
    kPivot (s, r) ≠ (s, r) ∧
    (∀ k : Fin (d' + 2), k ≠ r →
      ∃ k' : Fin (d' + 2), k' ≠ (kPivot (s, r)).2 ∧
        kVert (kPivot (s, r)).1 k' = kVert s k) ∧
    (∀ k' : Fin (d' + 2), k' ≠ (kPivot (s, r)).2 →
      ∃ k : Fin (d' + 2), k ≠ r ∧
        kVert (kPivot (s, r)).1 k' = kVert s k) := by
  by_cases hr0 : r.val = 0
  · let s' := (kPivot (s, r)).1
    have hr' : (kPivot (s, r)).2 = Fin.last (d' + 1) := by unfold kPivot; rw [dif_neg hb, dif_pos hr0]
    have hπ' : s'.1.2 = (rotLeft d').trans s.1.2 := by unfold s' kPivot; rw [dif_neg hb, dif_pos hr0]
    have ha' : ∀ i, (s'.1.1 i).val = (s.1.1 i).val + if i = s.1.2 0 then 1 else 0 := by
      intro i; unfold s' kPivot; rw [dif_neg hb, dif_pos hr0]; dsimp
      split_ifs with h
      · rw [h]
      · simp
    have hnb' : ¬ isBdy s' (Fin.last (d' + 1)) := by
      intro hbd
      rcases hbd with ⟨h0, _, _⟩ | ⟨_, hq0, ha0⟩ | ⟨_, hlt, _⟩
      · simp at h0
      · have hq : s'.1.2 (Fin.last d') = s.1.2 0 := by
          rw [hπ', Equiv.trans_apply, rotLeft_apply_last]
        have h0eq : (0 : Fin (d' + 1)) = s.1.2 0 := by rw [← hq]; exact Fin.ext hq0.symm
        have := ha' 0
        rw [← h0eq, if_pos rfl] at this
        omega
      · simp at hlt
    have hinv : kPivot (kPivot (s, r)) = (s, r) := by
      have hkr : kPivot (s, r) = (s', Fin.last (d' + 1)) := Prod.ext rfl hr'
      rw [hkr]
      have h1 : (Fin.last (d' + 1)).val = d' + 1 := rfl
      have hne0 : (Fin.last (d' + 1)).val ≠ 0 := Nat.succ_ne_zero d'
      have hq : s'.1.2 (Fin.last d') = s.1.2 0 := by
        rw [hπ', Equiv.trans_apply, rotLeft_apply_last]
      apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · funext i
          apply Fin.ext
          have hv : ((kPivot (s', Fin.last (d' + 1))).1.1.1 i).val =
              (s'.1.1 i).val - if i = s'.1.2 (Fin.last d') then 1 else 0 := by
            unfold kPivot; rw [dif_neg hnb', dif_neg hne0, dif_pos h1]; dsimp
            split_ifs with h
            · subst h; rfl
            · simp
          change ((kPivot (s', Fin.last (d' + 1))).1.1.1 i).val = (s.1.1 i).val
          rw [hv, ha' i, hq]
          by_cases hi : i = s.1.2 0
          · simp only [hi, ↓reduceIte]; omega
          · simp only [hi, ↓reduceIte]; omega
        · have h2 : (kPivot (s', Fin.last (d' + 1))).1.1.2 = (rotLeft d').symm.trans s'.1.2 := by
            unfold kPivot; rw [dif_neg hnb', dif_neg hne0, dif_pos h1]
          rw [h2, hπ', ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
      · apply Fin.ext
        have h3 : (kPivot (s', Fin.last (d' + 1))).2 = 0 := by
          unfold kPivot; rw [dif_neg hnb', dif_neg hne0, dif_pos h1]
        rw [h3]; exact hr0.symm
    have hne : kPivot (s, r) ≠ (s, r) := by
      intro heq
      have := congrArg (fun p => p.2.val) heq
      rw [hr', hr0] at this; simp at this
    have hverts : ∀ j : Fin (d' + 1), kVert s' j.castSucc = kVert s j.succ := by
      intro j
      funext i
      dsimp [kVert]
      rw [ha' i]
      have hsymm : s'.1.2.symm i = (rotLeft d').symm (s.1.2.symm i) := by rw [hπ']; rfl
      rw [hsymm]
      by_cases hi : i = s.1.2 0
      · subst hi
        have hl : ((rotLeft d').symm (s.1.2.symm (s.1.2 0))).val = d' := by
          rw [s.1.2.symm_apply_apply, rotLeft_symm_zero]; rfl
        have h0' : (s.1.2.symm (s.1.2 0)).val = 0 := by rw [s.1.2.symm_apply_apply]; rfl
        rw [if_pos rfl, hl, h0']
        have hjlt := j.isLt
        split_ifs <;> omega
      · rw [if_neg hi, add_zero]
        have hpos : 0 < (s.1.2.symm i).val := by
          have : s.1.2.symm i ≠ 0 := fun h0 => hi (by rw [← s.1.2.apply_symm_apply i, h0])
          exact Nat.pos_of_ne_zero (fun h => this (Fin.ext h))
        rw [rotLeft_symm_pos d' _ hpos]
        change (s.1.1 i).val + (if (s.1.2.symm i).val - 1 < j.val then 1 else 0) =
          (s.1.1 i).val + (if (s.1.2.symm i).val < j.val + 1 then 1 else 0)
        split_ifs <;> omega
    refine ⟨hr' ▸ hnb', hinv, hne, ?_, ?_⟩
    · intro k hk
      have hk0 : k ≠ 0 := fun h => hk (Fin.ext (by rw [h, hr0]; rfl))
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      exact ⟨j.castSucc, by rw [hr']; exact Fin.castSucc_ne_last j, hverts j⟩
    · intro k' hk'
      rw [hr'] at hk'
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk'
      exact ⟨j.succ, by intro h; have := congrArg Fin.val h; rw [hr0] at this; simp at this, hverts j⟩
  · by_cases hrd : r.val = d' + 1
    · let s' := (kPivot (s, r)).1
      have hr' : (kPivot (s, r)).2 = 0 := by unfold kPivot; rw [dif_neg hb, dif_neg hr0, dif_pos hrd]
      have hπ' : s'.1.2 = (rotLeft d').symm.trans s.1.2 := by
        unfold s' kPivot; rw [dif_neg hb, dif_neg hr0, dif_pos hrd]
      have ha' : ∀ i, (s'.1.1 i).val = (s.1.1 i).val - if i = s.1.2 (Fin.last d') then 1 else 0 := by
        intro i; unfold s' kPivot; rw [dif_neg hb, dif_neg hr0, dif_pos hrd]; dsimp
        split_ifs with h
        · subst h; rfl
        · simp
      have hq_pos : 0 < (s.1.1 (s.1.2 (Fin.last d'))).val := by
        let q := s.1.2 (Fin.last d')
        by_cases hq0 : q.val = 0
        · have hqeq : q = 0 := Fin.ext hq0
          have hne : (s.1.1 0).val ≠ 0 := fun h0 => hb (Or.inr (Or.inl ⟨hrd, hq0, h0⟩))
          show 0 < (s.1.1 q).val; rw [hqeq]; omega
        · have hlt_q : (0 : Fin (d' + 1)) < q := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
          have hle : s.1.1 0 ≤ s.1.1 q := s.2.1 (le_of_lt hlt_q)
          have hne_a : s.1.1 0 ≠ s.1.1 q := by
            intro heq
            have hord := s.2.2 0 q hlt_q heq
            have hql : s.1.2.symm q = Fin.last d' := s.1.2.symm_apply_apply (Fin.last d')
            rw [hql] at hord
            have := (s.1.2.symm 0).isLt
            exact absurd hord (not_lt.mpr (Nat.le_of_lt_succ this))
          have hlt_a : (s.1.1 0).val < (s.1.1 q).val := lt_of_le_of_ne hle (fun h => hne_a (Fin.ext h))
          show 0 < (s.1.1 q).val; omega
      have hnb' : ¬ isBdy s' 0 := by
        intro hbd
        rcases hbd with ⟨_, hp', haN⟩ | ⟨hlast, _, _⟩ | ⟨hpos, _, _⟩
        · have hp : s'.1.2 0 = s.1.2 (Fin.last d') := by
            rw [hπ', Equiv.trans_apply, rotLeft_symm_zero]
          have hdeq : Fin.last d' = s.1.2 (Fin.last d') := by rw [← hp]; exact Fin.ext hp'.symm
          have h1 := ha' (Fin.last d')
          rw [← hdeq, if_pos rfl] at h1
          have h2 := (s.1.1 (Fin.last d')).isLt
          omega
        · simp at hlast
        · simp at hpos
      have hinv : kPivot (kPivot (s, r)) = (s, r) := by
        have hkr : kPivot (s, r) = (s', 0) := Prod.ext rfl hr'
        rw [hkr]
        have h0 : (0 : Fin (d' + 2)).val = 0 := rfl
        have hp : s'.1.2 0 = s.1.2 (Fin.last d') := by
          rw [hπ', Equiv.trans_apply, rotLeft_symm_zero]
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext
          · funext i
            apply Fin.ext
            have hv : ((kPivot (s', (0 : Fin (d' + 2)))).1.1.1 i).val =
                (s'.1.1 i).val + if i = s'.1.2 0 then 1 else 0 := by
              unfold kPivot; rw [dif_neg hnb', dif_pos h0]; dsimp
              split_ifs with h
              · rw [h]
              · simp
            rw [hv, ha' i, hp]
            by_cases hi : i = s.1.2 (Fin.last d')
            · subst hi; simp only [↓reduceIte]; omega
            · simp only [hi, ↓reduceIte]; omega
          · have h2 : (kPivot (s', (0 : Fin (d' + 2)))).1.1.2 = (rotLeft d').trans s'.1.2 := by
              unfold kPivot; rw [dif_neg hnb', dif_pos h0]
            rw [h2, hπ', ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
        · apply Fin.ext
          have h3 : (kPivot (s', (0 : Fin (d' + 2)))).2 = Fin.last (d' + 1) := by
            unfold kPivot; rw [dif_neg hnb', dif_pos h0]
          rw [h3]; exact hrd.symm
      have hne : kPivot (s, r) ≠ (s, r) := by
        intro heq
        have := congrArg (fun p => p.2.val) heq
        rw [hr', hrd] at this; simp at this
      have hverts : ∀ j : Fin (d' + 1), kVert s' j.succ = kVert s j.castSucc := by
        intro j
        funext i
        dsimp [kVert]
        rw [ha' i]
        have hsymm : s'.1.2.symm i = rotLeft d' (s.1.2.symm i) := by rw [hπ']; rfl
        rw [hsymm]
        by_cases hi : i = s.1.2 (Fin.last d')
        · subst hi
          have h0' : (rotLeft d' (s.1.2.symm (s.1.2 (Fin.last d')))).val = 0 := by
            rw [s.1.2.symm_apply_apply, rotLeft_apply_last]; rfl
          have hl' : (s.1.2.symm (s.1.2 (Fin.last d'))).val = d' := by
            rw [s.1.2.symm_apply_apply]; rfl
          rw [if_pos rfl, h0', hl']
          have hjlt := j.isLt
          split_ifs <;> omega
        · rw [if_neg hi, Nat.sub_zero]
          have hlt : (s.1.2.symm i).val < d' := by
            have hne' : s.1.2.symm i ≠ Fin.last d' := fun h =>
              hi (by rw [← s.1.2.apply_symm_apply i, h])
            have := (s.1.2.symm i).isLt
            have hne'' : (s.1.2.symm i).val ≠ d' := fun h => hne' (Fin.ext h)
            omega
          rw [rotLeft_apply_lt d' _ hlt]
          have hiff : (s.1.2.symm i).val + 1 < j.succ.val ↔ (s.1.2.symm i).val < j.castSucc.val := by
            simp
          simp [hiff]
      refine ⟨hr' ▸ hnb', hinv, hne, ?_, ?_⟩
      · intro k hk
        have hkl : k ≠ Fin.last (d' + 1) := fun h => hk (Fin.ext (by rw [h, hrd]; rfl))
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hkl
        exact ⟨j.succ, by rw [hr']; exact Fin.succ_ne_zero j, hverts j⟩
      · intro k' hk'
        rw [hr'] at hk'
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk'
        exact ⟨j.castSucc, by
          intro h
          have hval : j.castSucc.val = r.val := congrArg Fin.val h
          rw [hrd, Fin.val_castSucc] at hval
          have := j.isLt; omega, hverts j⟩
    · have hr0' : 0 < r.val := Nat.pos_of_ne_zero hr0
      have hrd' : r.val < d' + 1 := by have := r.isLt; omega
      let r1 : Fin (d' + 1) := ⟨r.val - 1, by omega⟩
      let r2 : Fin (d' + 1) := ⟨r.val, hrd'⟩
      let s' := (kPivot (s, r)).1
      have hr' : (kPivot (s, r)).2 = r := by
        unfold kPivot; rw [dif_neg hb, dif_neg hr0, dif_neg hrd]
      have ha' : s'.1.1 = s.1.1 := by
        unfold s' kPivot; rw [dif_neg hb, dif_neg hr0, dif_neg hrd]
      have hπ' : s'.1.2 = (Equiv.swap r1 r2).trans s.1.2 := by
        unfold s' kPivot; rw [dif_neg hb, dif_neg hr0, dif_neg hrd]
      have hnb' : ¬ isBdy s' r := by
        intro hbd
        rcases hbd with ⟨h0, _, _⟩ | ⟨hlast, _, _⟩ | ⟨_, _, hval, haeq⟩
        · exact hr0 h0
        · exact hrd hlast
        · rw [hπ'] at hval haeq
          rw [ha'] at haeq
          have h1 : ((Equiv.swap r1 r2).trans s.1.2) r1 = s.1.2 r2 := by
            rw [Equiv.trans_apply, Equiv.swap_apply_left]
          have h2 : ((Equiv.swap r1 r2).trans s.1.2) r2 = s.1.2 r1 := by
            rw [Equiv.trans_apply, Equiv.swap_apply_right]
          have hval' : (s.1.2 r2).val = (s.1.2 r1).val + 1 := by
            simpa only [r1, r2, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hval
          have haeq' : s.1.1 (s.1.2 r1) = s.1.1 (s.1.2 r2) := by
            simpa only [r1, r2, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using haeq
          have hlt : s.1.2 r1 < s.1.2 r2 := Fin.lt_def.mpr (by omega)
          have hord : (s.1.2.symm (s.1.2 r2)).val < (s.1.2.symm (s.1.2 r1)).val :=
            s.2.2 (s.1.2 r1) (s.1.2 r2) hlt haeq'
          rw [s.1.2.symm_apply_apply, s.1.2.symm_apply_apply] at hord
          dsimp [r1, r2] at hord
          omega
      have hinv : kPivot (kPivot (s, r)) = (s, r) := by
        have hkr : kPivot (s, r) = (s', r) := Prod.ext rfl hr'
        rw [hkr]
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext
          · change (kPivot (s', r)).1.1.1 = s.1.1
            unfold kPivot; rw [dif_neg hnb', dif_neg hr0, dif_neg hrd]; exact ha'
          · change (kPivot (s', r)).1.1.2 = s.1.2
            have h2 : (kPivot (s', r)).1.1.2 = (Equiv.swap r1 r2).trans s'.1.2 := by
              unfold kPivot; rw [dif_neg hnb', dif_neg hr0, dif_neg hrd]
            rw [h2, hπ']
            ext x
            simp only [Equiv.trans_apply]
            by_cases h1 : x = r1
            · subst h1; simp
            · by_cases h2' : x = r2
              · subst h2'; simp
              · simp [Equiv.swap_apply_of_ne_of_ne h1 h2']
        · unfold kPivot; rw [dif_neg hnb', dif_neg hr0, dif_neg hrd]
      have hne : kPivot (s, r) ≠ (s, r) := by
        intro heq
        have hπeq : s'.1.2 = s.1.2 := congrArg (fun p => p.1.1.2) heq
        rw [hπ'] at hπeq
        have := congrArg (fun e : Equiv.Perm (Fin (d' + 1)) => e r1) hπeq
        rw [Equiv.trans_apply, Equiv.swap_apply_left] at this
        have h12 : r2 = r1 := s.1.2.injective this
        have := congrArg Fin.val h12
        dsimp [r1, r2] at this
        omega
      have hverts : ∀ k : Fin (d' + 2), k ≠ r → kVert s' k = kVert s k := by
        intro k hk
        funext i
        dsimp [kVert]
        rw [ha']
        have hsymm : s'.1.2.symm i = Equiv.swap r1 r2 (s.1.2.symm i) := by rw [hπ']; rfl
        rw [hsymm]
        have hiff : (Equiv.swap r1 r2 (s.1.2.symm i)).val < k.val ↔ (s.1.2.symm i).val < k.val := by
          have hkval : k.val ≠ r.val := fun h => hk (Fin.ext h)
          by_cases h1 : s.1.2.symm i = r1
          · rw [h1, Equiv.swap_apply_left]; dsimp [r1, r2]; omega
          · by_cases h2 : s.1.2.symm i = r2
            · rw [h2, Equiv.swap_apply_right]; dsimp [r1, r2]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [hiff]
      have hnb_pair : ¬ isBdy (kPivot (s, r)).1 (kPivot (s, r)).2 := by rw [hr']; exact hnb'
      refine ⟨hnb_pair, hinv, hne, ?_, ?_⟩
      · intro k hk; exact ⟨k, hr'.symm ▸ hk, hverts k hk⟩
      · intro k' hk'; exact ⟨k', hr' ▸ hk', hverts k' (hr' ▸ hk')⟩

private def IsDoor {d N : ℕ} (c : (Fin d → ℕ) → Fin (d + 1))
    (s : KSimplex d N) (r : Fin (d + 1)) : Prop :=
  ∀ j : Fin d, ∃ k : Fin (d + 1), k ≠ r ∧ c (kVert s k) = j.castSucc

private instance instDecidableIsDoor {d N : ℕ} (c : (Fin d → ℕ) → Fin (d + 1))
    (s : KSimplex d N) (r : Fin (d + 1)) : Decidable (IsDoor c s r) := by
  unfold IsDoor; infer_instance

private lemma card_doors_mod_two_of_simplex {d : ℕ} (col : Fin (d + 1) → Fin (d + 1)) :
    (Finset.univ.filter (fun r : Fin (d + 1) =>
      ∀ j : Fin d, ∃ k : Fin (d + 1), k ≠ r ∧ col k = j.castSucc)).card % 2 =
    if Function.Bijective col then 1 else 0 := by
  classical
  let D := Finset.univ.filter (fun r : Fin (d + 1) =>
    ∀ j : Fin d, ∃ k : Fin (d + 1), k ≠ r ∧ col k = j.castSucc)
  by_cases hbij : Function.Bijective col
  · rw [if_pos hbij]
    obtain ⟨r₀, hr₀⟩ := hbij.2 (Fin.last d)
    have hDeq : D = {r₀} := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne
        have hne_last : col r ≠ Fin.last d := fun h => hne (hbij.1 (h.trans hr₀.symm))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne_last
        obtain ⟨k, hkr, hk⟩ := hr j
        exact hkr (hbij.1 (hk.trans hj))
      · rintro rfl j
        obtain ⟨k, hk⟩ := hbij.2 j.castSucc
        refine ⟨k, fun h => ?_, hk⟩
        subst h
        exact Fin.castSucc_ne_last j (hk.symm.trans hr₀)
    change D.card % 2 = 1
    rw [hDeq, Finset.card_singleton]
  · rw [if_neg hbij]
    change D.card % 2 = 0
    rcases D.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · rw [hemp]; simp
    · have hr₀' : ∀ j : Fin d, ∃ k : Fin (d + 1), k ≠ r₀ ∧ col k = j.castSucc :=
        (Finset.mem_filter.mp hr₀).2
      have hne_last : col r₀ ≠ Fin.last d := by
        intro hlast
        apply hbij
        refine (Fintype.bijective_iff_surjective_and_card col).mpr ⟨?_, rfl⟩
        intro y
        by_cases hy : y = Fin.last d
        · exact ⟨r₀, hlast.trans hy.symm⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
          obtain ⟨k, _, hk⟩ := hr₀' j
          exact ⟨k, hk⟩
      obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hne_last
      obtain ⟨r₁, hr₁_ne, hr₁_col⟩ := hr₀' j₀
      -- col is injective on {k | k ≠ r₀}, since its image covers all d elements of Fin d
      have hinj_compl : ∀ k₁ k₂ : Fin (d + 1), k₁ ≠ r₀ → k₂ ≠ r₀ → col k₁ = col k₂ → k₁ = k₂ := by
        let S := Finset.univ.erase r₀
        have hScard : S.card = d := by simp [S]
        have hsub : (Finset.univ.image (Fin.castSucc : Fin d → Fin (d + 1))) ⊆ S.image col := by
          intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨k, hkr, hk⟩ := hr₀' j
          exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩, hk⟩
        have himg_card : (S.image col).card = S.card := by
          have h1 : d ≤ (S.image col).card := by
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective d), Finset.card_fin] at h2
            exact h2
          exact le_antisymm Finset.card_image_le (by rw [hScard]; exact h1)
        have hinjS := Finset.injOn_of_card_image_eq himg_card
        intro k₁ k₂ h1 h2 heq
        exact hinjS (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) heq
      have hDeq : D = {r₀, r₁} := by
        ext r
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hr
          by_contra hnot
          push_neg at hnot
          obtain ⟨hrr0, hrr1⟩ := hnot
          have hcol_ne : col r ≠ Fin.last d := by
            intro hl
            -- r ∈ S, so col r ∈ image of S, wait: S.image col has card d and contains all castSucc
            let S := Finset.univ.erase r₀
            have hsub : (Finset.univ.image (Fin.castSucc : Fin d → Fin (d + 1))) ⊆ S.image col := by
              intro y hy
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨k, hkr, hk⟩ := hr₀' j
              exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩, hk⟩
            have heq_img : S.image col = Finset.univ.image (Fin.castSucc : Fin d → Fin (d + 1)) := by
              refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective d), Finset.card_fin]
              calc (S.image col).card ≤ S.card := Finset.card_image_le
                _ = d := by simp [S]
            have hmem : Fin.last d ∈ S.image col :=
              Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrr0, Finset.mem_univ _⟩, hl⟩
            rw [heq_img] at hmem
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            exact Fin.castSucc_ne_last j hj
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hcol_ne
          obtain ⟨k, hkr, hk⟩ := hr j
          by_cases hkr0 : k = r₀
          · subst hkr0
            have : j = j₀ := Fin.castSucc_injective d (hk.symm.trans hj₀.symm)
            subst this
            exact hrr1 (hinj_compl r r₁ hrr0 hr₁_ne (hj.symm.trans hr₁_col.symm))
          · exact hkr (hinj_compl k r hkr0 hrr0 (hk.trans hj))
        · rintro (rfl | rfl)
          · exact hr₀'
          · intro j
            by_cases hj : j = j₀
            · subst hj; exact ⟨r₀, hr₁_ne.symm, hj₀.symm⟩
            · obtain ⟨k, hkr0, hk⟩ := hr₀' j
              refine ⟨k, fun hkr1 => ?_, hk⟩
              subst hkr1
              exact hj (Fin.castSucc_injective d (hk.symm.trans hr₁_col))
      rw [hDeq, Finset.card_pair hr₁_ne.symm]

private theorem kuhn_sperner (d N : ℕ) (c : (Fin d → ℕ) → Fin (d + 1))
    (hc : ∀ z : Fin d → ℕ, Monotone z → (∀ i, z i ≤ N + 1) → 0 < bary N z (c z)) :
    (Finset.univ.filter (fun s : KSimplex d N =>
      Function.Bijective (fun k => c (kVert s k)))).card % 2 = 1 := by
  classical
  induction d with
  | zero =>
    have huniq : ∀ s : KSimplex 0 N, s = ⟨(Fin.elim0, Equiv.refl _),
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ := by
      intro s
      apply Subtype.ext; apply Prod.ext
      · funext i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
    have hcard1 : (Finset.univ.filter (fun s : KSimplex 0 N =>
        Function.Bijective (fun k => c (kVert s k)))).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨(Fin.elim0, Equiv.refl _), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; exact huniq s
      · intro _
        refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
          fun y => ⟨0, Fin.ext (by have := (c (kVert s 0)).isLt; have := y.isLt; omega)⟩⟩
    rw [hcard1]
  | succ d' ih =>
    -- Step 1: rainbow simplices ≡ doors (mod 2)
    have hstep1 :
        (Finset.univ.filter (fun s : KSimplex (d' + 1) N =>
          Function.Bijective (fun k => c (kVert s k)))).card % 2 =
        (Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2)).card % 2 := by
      have hsum_doors :
          (Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
            IsDoor c p.1 p.2)).card =
          ∑ s : KSimplex (d' + 1) N,
            (Finset.univ.filter (fun r : Fin (d' + 2) => IsDoor c s r)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Sigma.fst h) (by cases p₁; cases p₂; cases h; rfl)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
          exact ⟨(q.1, q.2), by simp [hq], rfl⟩
      have hsum_rb :
          (Finset.univ.filter (fun s : KSimplex (d' + 1) N =>
            Function.Bijective (fun k => c (kVert s k)))).card =
          ∑ s : KSimplex (d' + 1) N,
            if Function.Bijective (fun k => c (kVert s k)) then 1 else 0 := by
        simp [Finset.sum_boole]
      rw [hsum_doors, hsum_rb, Finset.sum_nat_mod]
      symm
      rw [Finset.sum_nat_mod]
      symm
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have hmod := card_doors_mod_two_of_simplex (fun k => c (kVert s k))
      have hcard_eq : (Finset.univ.filter (fun r : Fin (d' + 2) => IsDoor c s r)).card =
          (Finset.univ.filter (fun r : Fin (d' + 2) =>
            ∀ j : Fin (d' + 1), ∃ k, k ≠ r ∧ c (kVert s k) = j.castSucc)).card :=
        congrArg Finset.card (by ext r; rw [Finset.mem_filter, Finset.mem_filter]; rfl)
      have hif : (if Function.Bijective (fun k => c (kVert s k)) then 1 else 0) % 2 =
          if Function.Bijective (fun k => c (kVert s k)) then 1 else 0 := by split_ifs <;> rfl
      rw [hcard_eq, hif, ← hmod]
    -- Step 2: doors ≡ boundary doors (mod 2) via kPivot involution
    have hstep2 :
        (Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2)).card % 2 =
        (Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2 ∧ isBdy p.1 p.2)).card % 2 := by
      refine card_filter_mod_two_eq_of_involution
        (fun p => IsDoor c p.1 p.2) (fun p => isBdy p.1 p.2) kPivot ?_
      intro ⟨s, r⟩ hdoor hnb
      obtain ⟨hnb', hinv, hne, hfwd, _⟩ := kPivot_props s r hnb
      refine ⟨?_, hnb', hinv, hne⟩
      intro j
      obtain ⟨k, hkr, hk⟩ := hdoor j
      obtain ⟨k', hk'r, hvk⟩ := hfwd k hkr
      exact ⟨k', hk'r, by rw [hvk]; exact hk⟩
    -- Step 3: Only the r = 0 (bary (d'+1) = 0) boundary can be a door
    have hstep3 :
        Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2 ∧ isBdy p.1 p.2) =
        Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2 ∧ p.2 = 0 ∧ p.1.1.2 0 = Fin.last d' ∧
          (p.1.1.1 (Fin.last d')).val = N) := by
      ext ⟨s, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hdoor, hbdy⟩
        rcases hbdy with ⟨hr0, hp, haN⟩ | ⟨hrd, hq, ha0⟩ | ⟨hr0, hrd, hval, haeq⟩
        · exact ⟨hdoor, Fin.ext hr0, Fin.ext hp, haN⟩
        · exfalso
          obtain ⟨k, hkr, hk⟩ := hdoor 0
          have hpos := hc (kVert s k) (kVert_mono s k) (kVert_le s k)
          rw [hk, bary_pos_iff] at hpos
          have hklt : k.val < d' + 1 := by
            have := k.isLt; have : k.val ≠ d' + 1 := fun h => hkr (Fin.ext (h.trans hrd.symm)); omega
          have hsymm0 : s.1.2.symm 0 = Fin.last d' := by
            have hqeq : s.1.2 (Fin.last d') = 0 := Fin.ext hq
            rw [← hqeq, s.1.2.symm_apply_apply]
          have hkv0 : kVert s k 0 = 0 := by
            dsimp [kVert]
            rw [hsymm0, ha0]
            have : ¬ ((Fin.last d').val < k.val) := by simp; omega
            rw [if_neg this]
          have he0 : extVal N (kVert s k) 0 = 0 := by simp [extVal]
          have he1 : extVal N (kVert s k) 1 = 0 := by
            unfold extVal; simp [hkv0]
          change extVal N (kVert s k) 0 < extVal N (kVert s k) 1 at hpos
          omega
        · exfalso
          let r1 : Fin (d' + 1) := ⟨r.val - 1, by omega⟩
          let r2 : Fin (d' + 1) := ⟨r.val, hrd⟩
          let p := s.1.2 r1
          let q := s.1.2 r2
          have hq1_lt : q.val + 1 < d' + 1 := by
            have := p.isLt; change p.val = q.val + 1 at hval; omega
          let j : Fin (d' + 1) := ⟨q.val + 1, hq1_lt⟩
          obtain ⟨k, hkr, hk⟩ := hdoor j
          have hpos := hc (kVert s k) (kVert_mono s k) (kVert_le s k)
          rw [hk, bary_pos_iff] at hpos
          have hkv_eq : kVert s k q = kVert s k p := by
            dsimp [kVert]
            have haeq' : (s.1.1 q).val = (s.1.1 p).val := congrArg Fin.val haeq
            rw [haeq']
            have hsp : s.1.2.symm p = r1 := s.1.2.symm_apply_apply r1
            have hsq : s.1.2.symm q = r2 := s.1.2.symm_apply_apply r2
            rw [hsp, hsq]
            have hkr' : k.val ≠ r.val := fun h => hkr (Fin.ext h)
            have hiff : r2.val < k.val ↔ r1.val < k.val := by dsimp [r1, r2]; omega
            simp [hiff]
          have he1 : extVal N (kVert s k) (q.val + 1) = kVert s k q := by
            unfold extVal
            have h1 : q.val + 1 ≠ 0 := Nat.succ_ne_zero _
            have h2 : q.val + 1 - 1 < d' + 1 := by have := q.isLt; omega
            have hqeq : (⟨q.val + 1 - 1, h2⟩ : Fin (d' + 1)) = q := Fin.ext (by simp)
            rw [if_neg h1, dif_pos h2, hqeq]
          have he2 : extVal N (kVert s k) (q.val + 2) = kVert s k p := by
            unfold extVal
            have h1 : q.val + 2 ≠ 0 := Nat.succ_ne_zero _
            have h2 : q.val + 2 - 1 < d' + 1 := by omega
            have hval' : p.val = q.val + 1 := hval
            have hpeq : (⟨q.val + 2 - 1, h2⟩ : Fin (d' + 1)) = p := Fin.ext (by dsimp; omega)
            rw [if_neg h1, dif_pos h2, hpeq]
          change extVal N (kVert s k) (q.val + 1) < extVal N (kVert s k) (q.val + 2) at hpos
          rw [he1, he2, hkv_eq] at hpos
          exact lt_irrefl _ hpos
      · rintro ⟨hdoor, hr0, hp, haN⟩
        exact ⟨hdoor, Or.inl ⟨congrArg Fin.val hr0, congrArg Fin.val hp, haN⟩⟩
    -- Step 4: Bijection with d'-dimensional rainbow simplices for restricted coloring c'
    let snocTop : (Fin d' → ℕ) → (Fin (d' + 1) → ℕ) := fun z => Fin.snoc z (N + 1)
    have hsnoc_mono : ∀ z : Fin d' → ℕ, Monotone z → (∀ i, z i ≤ N + 1) → Monotone (snocTop z) := by
      intro z hz hle i j
      dsimp [snocTop]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        rw [Fin.snoc_last]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact hle i'
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exfalso; exact not_lt.mpr hij (Fin.castSucc_lt_last j')
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hz (Fin.castSucc_le_castSucc_iff.mp hij)
    have hsnoc_le : ∀ z : Fin d' → ℕ, (∀ i, z i ≤ N + 1) → ∀ i, snocTop z i ≤ N + 1 := by
      intro z hle i
      dsimp [snocTop]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact hle i'
    have hsnoc_bary_last : ∀ z : Fin d' → ℕ, bary N (snocTop z) (Fin.last (d' + 1)) = 0 := by
      intro z
      unfold bary
      have h1 : extVal N (snocTop z) ((Fin.last (d' + 1)).val + 1) = N + 1 := by
        unfold extVal; simp
      have h2 : extVal N (snocTop z) (Fin.last (d' + 1)).val = N + 1 := by
        unfold extVal snocTop
        have hne : (Fin.last (d' + 1)).val ≠ 0 := Nat.succ_ne_zero _
        have hlt : (Fin.last (d' + 1)).val - 1 < d' + 1 := by simp
        have hlast : (⟨(Fin.last (d' + 1)).val - 1, hlt⟩ : Fin (d' + 1)) = Fin.last d' := Fin.ext (by simp)
        rw [if_neg hne, dif_pos hlt, hlast, Fin.snoc_last]
      rw [h1, h2, Nat.sub_self]
    have hsnoc_bary_cast : ∀ (z : Fin d' → ℕ) (j : Fin (d' + 1)),
        bary N (snocTop z) j.castSucc = bary N z j := by
      intro z j
      unfold bary
      have he : ∀ k : ℕ, k ≤ d' + 1 → extVal N (snocTop z) k = extVal N z k := by
        intro k hk
        unfold extVal snocTop
        by_cases hk0 : k = 0
        · simp [hk0]
        · by_cases hkd : k - 1 < d'
          · have hkd1 : k - 1 < d' + 1 := by omega
            have hcs : (⟨k - 1, hkd1⟩ : Fin (d' + 1)) = (⟨k - 1, hkd⟩ : Fin d').castSucc := rfl
            rw [if_neg hk0, if_neg hk0, dif_pos hkd1, dif_pos hkd, hcs, Fin.snoc_castSucc]
          · have hk_eq : k = d' + 1 := by omega
            subst hk_eq
            have hne0 : d' + 1 ≠ 0 := Nat.succ_ne_zero d'
            have hlt1 : d' + 1 - 1 < d' + 1 := by omega
            have hlt0 : ¬ (d' + 1 - 1 < d') := by omega
            rw [if_neg hne0, if_neg hne0, dif_pos hlt1, dif_neg hlt0]
            have hlast' : (⟨d' + 1 - 1, hlt1⟩ : Fin (d' + 1)) = Fin.last d' := Fin.ext rfl
            rw [hlast', Fin.snoc_last]
      simp only [Fin.val_castSucc]
      rw [he (j.val + 1) (by have := j.isLt; omega), he j.val (by have := j.isLt; omega)]
    let c' : (Fin d' → ℕ) → Fin (d' + 1) := fun z =>
      if h : c (snocTop z) = Fin.last (d' + 1) then 0 else (c (snocTop z)).castPred h
    have hc'_eq : ∀ z : Fin d' → ℕ, Monotone z → (∀ i, z i ≤ N + 1) →
        (c' z).castSucc = c (snocTop z) := by
      intro z hz hle
      have hne : c (snocTop z) ≠ Fin.last (d' + 1) := by
        intro heq
        have hpos := hc (snocTop z) (hsnoc_mono z hz hle) (hsnoc_le z hle)
        rw [heq, hsnoc_bary_last] at hpos
        exact lt_irrefl 0 hpos
      dsimp [c']
      rw [dif_neg hne, Fin.castSucc_castPred]
    have hc' : ∀ z : Fin d' → ℕ, Monotone z → (∀ i, z i ≤ N + 1) → 0 < bary N z (c' z) := by
      intro z hz hle
      rw [← hsnoc_bary_cast z (c' z), hc'_eq z hz hle]
      exact hc (snocTop z) (hsnoc_mono z hz hle) (hsnoc_le z hle)
    -- Map t : KSimplex d' N ↦ (s, 0) on the boundary
    let liftS : KSimplex d' N → KSimplex (d' + 1) N := fun t =>
      let a' : Fin (d' + 1) → Fin (N + 1) := Fin.snoc t.1.1 (Fin.last N)
      let π' : Equiv.Perm (Fin (d' + 1)) :=
        { toFun := Fin.cases (Fin.last d') (fun j => (t.1.2 j).castSucc)
          invFun := Fin.lastCases 0 (fun j => (t.1.2.symm j).succ)
          left_inv := fun k => by
            refine Fin.cases ?_ (fun j => ?_) k
            · simp
            · simp
          right_inv := fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp
            · simp }
      have hmono' : Monotone a' := by
        intro i j
        dsimp [a']
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rw [Fin.snoc_last]; exact Fin.le_last _
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exfalso; exact not_lt.mpr hij (Fin.castSucc_lt_last j')
          · intro hij
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact t.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
      have hord' : ∀ i j : Fin (d' + 1), i < j → a' i = a' j → π'.symm j < π'.symm i := by
        intro i j
        dsimp [a', π']
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij _; exact absurd hij (lt_irrefl _)
          · intro _ _; simp
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij _; exfalso; exact not_lt.mpr (le_of_lt hij) (Fin.castSucc_lt_last j')
          · intro hij heq
            simp only [Fin.snoc_castSucc, Fin.lastCases_castSucc] at heq ⊢
            exact Fin.succ_lt_succ_iff.mpr (t.2.2 i' j' (Fin.castSucc_lt_castSucc_iff.mp hij) heq)
      ⟨(a', π'), hmono', hord'⟩
    have hlift_vert : ∀ (t : KSimplex d' N) (k : Fin (d' + 1)),
        kVert (liftS t) k.succ = snocTop (kVert t k) := by
      intro t k
      funext i
      dsimp [kVert, liftS, snocTop]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc, Fin.lastCases_castSucc, Fin.val_succ, Nat.succ_lt_succ_iff]
        rfl
    have hstep4 :
        (Finset.univ.filter (fun p : KSimplex (d' + 1) N × Fin (d' + 2) =>
          IsDoor c p.1 p.2 ∧ p.2 = 0 ∧ p.1.1.2 0 = Fin.last d' ∧
          (p.1.1.1 (Fin.last d')).val = N)).card =
        (Finset.univ.filter (fun t : KSimplex d' N =>
          Function.Bijective (fun k => c' (kVert t k)))).card := by
      symm
      refine Finset.card_bij (fun t _ => (liftS t, (0 : Fin (d' + 2)))) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        refine ⟨?_, by simp [liftS], by simp [liftS]⟩
        intro j
        obtain ⟨k, hk⟩ := ht.2 j
        change c' (kVert t k) = j at hk
        refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
        rw [hlift_vert t k, ← hc'_eq (kVert t k) (kVert_mono t k) (kVert_le t k), hk]
      · intro t₁ _ t₂ _ heq
        have hs : liftS t₁ = liftS t₂ := congrArg Prod.fst heq
        apply Subtype.ext; apply Prod.ext
        · funext i
          have := congrArg (fun s : KSimplex (d' + 1) N => s.1.1 i.castSucc) hs
          simpa [liftS] using this
        · ext j
          have h1 := congrArg (fun s : KSimplex (d' + 1) N => s.1.2 j.succ) hs
          have h2 : (t₁.1.2 j).castSucc = (t₂.1.2 j).castSucc := by simpa [liftS] using h1
          exact congrArg Fin.val (Fin.castSucc_injective d' h2)
      · intro ⟨s, r⟩ hsr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsr
        obtain ⟨hdoor, rfl, hp0, haN⟩ := hsr
        let a0 : Fin d' → Fin (N + 1) := fun i => s.1.1 i.castSucc
        have hne_last_to : ∀ j : Fin d', s.1.2 j.succ ≠ Fin.last d' := fun j h =>
          Fin.succ_ne_zero j (s.1.2.injective (h.trans hp0.symm))
        have hne_zero_inv : ∀ j : Fin d', s.1.2.symm j.castSucc ≠ 0 := fun j h =>
          Fin.castSucc_ne_last j (by rw [← s.1.2.apply_symm_apply j.castSucc, h, hp0])
        let π0 : Equiv.Perm (Fin d') :=
          { toFun := fun j => (s.1.2 j.succ).castPred (hne_last_to j)
            invFun := fun j => (s.1.2.symm j.castSucc).pred (hne_zero_inv j)
            left_inv := fun j => by
              apply Fin.ext
              have h1 : ((s.1.2 j.succ).castPred (hne_last_to j)).castSucc = s.1.2 j.succ :=
                Fin.castSucc_castPred _ _
              simp [h1]
            right_inv := fun j => by
              apply Fin.ext
              have h1 : ((s.1.2.symm j.castSucc).pred (hne_zero_inv j)).succ = s.1.2.symm j.castSucc :=
                Fin.succ_pred _ _
              simp [h1] }
        let t : KSimplex d' N :=
          ⟨(a0, π0),
           fun i j hij => s.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
           fun i j hij heq => by
             have hord := s.2.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) heq
             dsimp [π0]
             exact Fin.pred_lt_pred_iff.mpr hord⟩
        have hlift_eq : liftS t = s := by
          apply Subtype.ext; apply Prod.ext
          · funext i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp only [liftS, Fin.snoc_last]; exact Fin.ext haN.symm
            · simp [liftS, t, a0]
          · ext j
            refine Fin.cases ?_ (fun j' => ?_) j
            · simp [liftS, hp0]
            · simp [liftS, t, π0]
        refine ⟨t, ?_, Prod.ext hlift_eq rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
        intro j
        obtain ⟨k, hk0, hk⟩ := hdoor j
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
        rw [← hlift_eq, hlift_vert t k',
          ← hc'_eq (kVert t k') (kVert_mono t k') (kVert_le t k')] at hk
        exact ⟨k', Fin.castSucc_injective (d' + 1) hk⟩
    rw [hstep1, hstep2, hstep3, hstep4]
    exact ih c' hc'

end KuhnSperner

/-! ## Section 2: Brouwer's Fixed Point Theorem -/

section Brouwer

private def stdSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

private lemma isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) := by
  have hsub : stdSimplex d ⊆ Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x ⟨h0, hsum⟩ i _
    refine ⟨h0 i, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hclosed : IsClosed (stdSimplex d) := by
    have h1 : IsClosed { x : Fin (d + 1) → ℝ | ∀ i, 0 ≤ x i } := by
      have : { x : Fin (d + 1) → ℝ | ∀ i, 0 ≤ x i } = ⋂ i, { x | 0 ≤ x i } := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { x : Fin (d + 1) → ℝ | ∑ i, x i = 1 } :=
      isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private theorem brouwer_stdSimplex (d : ℕ)
    (f : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hf_cont : ContinuousOn f (stdSimplex d))
    (hf_maps : Set.MapsTo f (stdSimplex d) (stdSimplex d)) :
    ∃ x ∈ stdSimplex d, f x = x := by
  classical
  by_contra hno
  push_neg at hno
  -- For each N, construct a Sperner coloring and extract a rainbow simplex
  have hpt : ∀ N : ℕ, ∃ (s : KSimplex d N),
      ∀ i : Fin (d + 1), ∃ k : Fin (d + 1),
        let x : Fin (d + 1) → ℝ := fun j => (bary N (kVert s k) j : ℝ) / ((N : ℝ) + 1)
        f x i < x i := by
    intro N
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let toSimp : (Fin d → ℕ) → (Fin (d + 1) → ℝ) :=
      fun z j => (bary N z j : ℝ) / ((N : ℝ) + 1)
    have htoSimp_mem : ∀ z : Fin d → ℕ, Monotone z → (∀ i, z i ≤ N + 1) →
        toSimp z ∈ stdSimplex d := by
      intro z hmono hle
      refine ⟨fun j => by positivity, ?_⟩
      dsimp [toSimp]
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_bary N hmono hle]
      push_cast
      exact div_self (ne_of_gt hNpos)
    have hex_col : ∀ z : Fin d → ℕ, Monotone z → (∀ i, z i ≤ N + 1) →
        ∃ i : Fin (d + 1), f (toSimp z) i < toSimp z i := by
      intro z hmono hle
      have hx : toSimp z ∈ stdSimplex d := htoSimp_mem z hmono hle
      have hfx : f (toSimp z) ∈ stdSimplex d := hf_maps hx
      have hne : f (toSimp z) ≠ toSimp z := hno (toSimp z) hx
      by_contra hall
      push_neg at hall
      have hsum_eq : ∑ i, toSimp z i = ∑ i, f (toSimp z) i := hx.2.trans hfx.2.symm
      have heq_all : ∀ i ∈ Finset.univ, toSimp z i = f (toSimp z) i :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp hsum_eq
      exact hne (funext fun i => (heq_all i (Finset.mem_univ i)).symm)
    let c : (Fin d → ℕ) → Fin (d + 1) := fun z =>
      if h : Monotone z ∧ ∀ i, z i ≤ N + 1 then (hex_col z h.1 h.2).choose else 0
    have hc_spec : ∀ z : Fin d → ℕ, Monotone z → (∀ i, z i ≤ N + 1) →
        f (toSimp z) (c z) < toSimp z (c z) := by
      intro z hmono hle
      dsimp [c]
      rw [dif_pos ⟨hmono, hle⟩]
      exact (hex_col z hmono hle).choose_spec
    have hc_bary : ∀ z : Fin d → ℕ, Monotone z → (∀ i, z i ≤ N + 1) → 0 < bary N z (c z) := by
      intro z hmono hle
      have hlt := hc_spec z hmono hle
      have hf0 : 0 ≤ f (toSimp z) (c z) := (hf_maps (htoSimp_mem z hmono hle)).1 (c z)
      have hpos : (0 : ℝ) < (bary N z (c z) : ℝ) / ((N : ℝ) + 1) := lt_of_le_of_lt hf0 hlt
      have hpos' : (0 : ℝ) < (bary N z (c z) : ℝ) := (div_pos_iff_of_pos_right hNpos).mp hpos
      exact_mod_cast hpos'
    have hodd := kuhn_sperner d N c hc_bary
    have hne_rb : (Finset.univ.filter (fun s : KSimplex d N =>
        Function.Bijective (fun k => c (kVert s k)))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp] at hodd; simp at hodd
    obtain ⟨s, hs⟩ := hne_rb
    have hbij : Function.Bijective (fun k => c (kVert s k)) := (Finset.mem_filter.mp hs).2
    refine ⟨s, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hbij.2 i
    refine ⟨k, ?_⟩
    have hlt := hc_spec (kVert s k) (kVert_mono s k) (kVert_le s k)
    change c (kVert s k) = i at hk
    rw [hk] at hlt
    exact hlt
  choose s hs using hpt
  let x₀ : ℕ → (Fin (d + 1) → ℝ) := fun N j => (bary N (kVert (s N) 0) j : ℝ) / ((N : ℝ) + 1)
  have hx₀_mem : ∀ N, x₀ N ∈ stdSimplex d := by
    intro N
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨fun j => by positivity, ?_⟩
    dsimp [x₀]
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_bary N (kVert_mono (s N) 0) (kVert_le (s N) 0)]
    push_cast
    exact div_self (ne_of_gt hNpos)
  obtain ⟨xstar, hxstar, φ, hφ_mono, hφ_lim⟩ := (isCompact_stdSimplex d).tendsto_subseq hx₀_mem
  have hle_all : ∀ i : Fin (d + 1), f xstar i ≤ xstar i := by
    intro i
    choose k hk using fun N => hs (φ N) i
    let q : ℕ → (Fin (d + 1) → ℝ) :=
      fun N j => (bary (φ N) (kVert (s (φ N)) (k N)) j : ℝ) / ((φ N : ℝ) + 1)
    have hq_mem : ∀ N, q N ∈ stdSimplex d := by
      intro N
      have hNpos : (0 : ℝ) < (φ N : ℝ) + 1 := by positivity
      refine ⟨fun j => by positivity, ?_⟩
      dsimp [q]
      rw [← Finset.sum_div, ← Nat.cast_sum,
        sum_bary (φ N) (kVert_mono (s (φ N)) (k N)) (kVert_le (s (φ N)) (k N))]
      push_cast
      exact div_self (ne_of_gt hNpos)
    have hq_lim : Tendsto q atTop (𝓝 xstar) := by
      rw [tendsto_pi_nhds]
      intro j
      have hx₀j : Tendsto (fun N => x₀ (φ N) j) atTop (𝓝 (xstar j)) :=
        (tendsto_pi_nhds.mp hφ_lim) j
      have hdiff_zero : Tendsto (fun N => q N j - x₀ (φ N) j) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N => (2 : ℝ) / ((φ N : ℝ) + 1)) ?_ ?_
        · intro N
          rw [Real.norm_eq_abs]
          dsimp [q, x₀]
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (φ N : ℝ) + 1)]
          exact div_le_div_of_nonneg_right
            (kVert_bary_diff_le_two (s (φ N)) (k N) 0 j) (by positivity)
        · have h1 : Tendsto (fun N : ℕ => ((φ N : ℝ) + 1)) atTop atTop :=
            Filter.tendsto_atTop_add_const_right _ 1
              (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
          simpa using tendsto_const_nhds.div_atTop h1
      have hadd := hdiff_zero.add hx₀j
      simpa using hadd
    have hfq_lim : Tendsto (fun N => f (q N) i) atTop (𝓝 (f xstar i)) := by
      have hf_at := (hf_cont xstar hxstar).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
          (Filter.Eventually.of_forall hq_mem))
      exact (tendsto_pi_nhds.mp hf_at) i
    have hqi_lim : Tendsto (fun N => q N i) atTop (𝓝 (xstar i)) := (tendsto_pi_nhds.mp hq_lim) i
    exact le_of_tendsto_of_tendsto hfq_lim hqi_lim (Filter.Eventually.of_forall fun N => le_of_lt (hk N))
  have hfx : f xstar ∈ stdSimplex d := hf_maps hxstar
  have hsum_eq : ∑ i, f xstar i = ∑ i, xstar i := hfx.2.trans hxstar.2.symm
  have heq : ∀ i ∈ Finset.univ, f xstar i = xstar i :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle_all i)).mp hsum_eq
  exact hno xstar hxstar (funext fun i => heq i (Finset.mem_univ i))

/-- Variational inequality and 1-Lipschitzness of nearest-point projection onto a compact convex set. -/
private lemma exists_proj_compact_convex {D : ℕ} {K : Set (EuclideanSpace ℝ (Fin D))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ proj : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      Continuous proj ∧ (∀ x, proj x ∈ K) ∧ (∀ x ∈ K, proj x = x) := by
  classical
  have hmin : ∀ x : EuclideanSpace ℝ (Fin D),
      ∃ p ∈ K, ∀ y ∈ K, ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    intro x
    have hcont : ContinuousOn (fun y => ‖x - y‖ ^ 2) K :=
      ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
    obtain ⟨p, hpK, hpmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    exact ⟨p, hpK, fun y hy => hpmin hy⟩
  choose proj hproj_mem hproj_min using hmin
  have hvar : ∀ x (y : EuclideanSpace ℝ (Fin D)), y ∈ K → ⟪x - proj x, y - proj x⟫ ≤ 0 := by
    intro x y hy
    by_contra hpos
    push_neg at hpos
    have hne : y - proj x ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    have hn2 : 0 < ‖y - proj x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := min 1 (⟪x - proj x, y - proj x⟫ / ‖y - proj x‖ ^ 2)
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos hn2)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hcomb : (1 - t) • proj x + t • y ∈ K :=
      hK_conv (hproj_mem x) hy (by linarith) (le_of_lt ht0) (by ring)
    have hcomb_eq : x - ((1 - t) • proj x + t • y) = (x - proj x) - t • (y - proj x) := by
      ext j; simp; ring
    have hle := hproj_min x _ hcomb
    conv_rhs at hle =>
      rw [hcomb_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht0), mul_pow,
        inner_smul_right]
    have ht_le : t * ‖y - proj x‖ ^ 2 ≤ ⟪x - proj x, y - proj x⟫ :=
      (le_div_iff₀ hn2).mp (min_le_right _ _)
    nlinarith
  have hlip : ∀ x₁ x₂, ‖proj x₁ - proj x₂‖ ≤ ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have h1 := hvar x₁ (proj x₂) (hproj_mem x₂)
    have h2 := hvar x₂ (proj x₁) (hproj_mem x₁)
    have hsum : ‖proj x₁ - proj x₂‖ ^ 2 ≤ ⟪x₁ - x₂, proj x₁ - proj x₂⟫ := by
      have hid : ⟪x₁ - proj x₁, proj x₂ - proj x₁⟫ + ⟪x₂ - proj x₂, proj x₁ - proj x₂⟫ =
          ‖proj x₁ - proj x₂‖ ^ 2 - ⟪x₁ - x₂, proj x₁ - proj x₂⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        have hneg : proj x₂ - proj x₁ = -(proj x₁ - proj x₂) := by abel
        rw [hneg, inner_neg_right, add_comm, ← sub_eq_add_neg, ← inner_sub_left]
        have : (x₂ - proj x₂) - (x₁ - proj x₁) = (proj x₁ - proj x₂) - (x₁ - x₂) := by abel
        rw [this, inner_sub_left]
      linarith
    have hcs : ⟪x₁ - x₂, proj x₁ - proj x₂⟫ ≤ ‖x₁ - x₂‖ * ‖proj x₁ - proj x₂‖ :=
      real_inner_le_norm _ _
    have hsq : ‖proj x₁ - proj x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖proj x₁ - proj x₂‖ := le_trans hsum hcs
    by_cases h0 : ‖proj x₁ - proj x₂‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖proj x₁ - proj x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hcont : Continuous proj :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ => by
      simpa [dist_eq_norm] using hlip x₁ x₂).continuous
  have hfix : ∀ x ∈ K, proj x = x := by
    intro x hx
    have hle := hproj_min x x hx
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    have h0 : ‖x - proj x‖ = 0 := by nlinarith [sq_nonneg ‖x - proj x‖, norm_nonneg (x - proj x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  exact ⟨proj, hcont, hproj_mem, hfix⟩

private theorem brouwer_compact_convex {D : ℕ} {K : Set (EuclideanSpace ℝ (Fin D))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin D))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_bd : ∀ x ∈ K, ∀ j : Fin D, |x j| ≤ R := by
    intro x hx j
    have hnorm : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    have hj : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at hj
    exact le_trans hj (le_trans hnorm (le_max_left _ _))
  let M : ℝ := 2 * (D : ℝ) * R + 1
  have hM_pos : 0 < M := by positivity
  let ι : EuclideanSpace ℝ (Fin D) → (Fin (D + 1) → ℝ) := fun x j =>
    if h : j.val < D then (x ⟨j.val, h⟩ + R) / M
    else 1 - ∑ k : Fin D, (x k + R) / M
  let π : (Fin (D + 1) → ℝ) → EuclideanSpace ℝ (Fin D) := fun y =>
    (WithLp.equiv 2 (Fin D → ℝ)).symm (fun k => M * y k.castSucc - R)
  have hπ_ι : ∀ x, π (ι x) = x := by
    intro x
    ext k
    dsimp [π, ι]
    rw [if_pos k.isLt]
    field_simp [ne_of_gt hM_pos]
    ring
  have hι_mem : ∀ x ∈ K, ι x ∈ stdSimplex D := by
    intro x hx
    have hterm : ∀ k : Fin D, 0 ≤ (x k + R) / M ∧ (x k + R) / M ≤ 2 * R / M := by
      intro k
      have hbd := abs_le.mp (hK_bd x hx k)
      constructor
      · exact div_nonneg (by linarith) (le_of_lt hM_pos)
      · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
    have hsum_le : ∑ k : Fin D, (x k + R) / M ≤ 1 := by
      calc ∑ k : Fin D, (x k + R) / M
          ≤ ∑ _k : Fin D, (2 * R / M) := Finset.sum_le_sum fun k _ => (hterm k).2
        _ = (D : ℝ) * (2 * R / M) := by simp
        _ = (2 * (D : ℝ) * R) / M := by ring
        _ ≤ M / M := div_le_div_of_nonneg_right (by dsimp [M]; linarith) (le_of_lt hM_pos)
        _ = 1 := div_self (ne_of_gt hM_pos)
    refine ⟨fun j => ?_, ?_⟩
    · dsimp [ι]
      split_ifs with h
      · exact (hterm ⟨j.val, h⟩).1
      · linarith
    · rw [Fin.sum_univ_castSucc]
      have h1 : ∑ k : Fin D, ι x k.castSucc = ∑ k : Fin D, (x k + R) / M := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [ι]; rw [if_pos k.isLt]
      have h2 : ι x (Fin.last D) = 1 - ∑ k : Fin D, (x k + R) / M := by
        dsimp [ι]; rw [dif_neg (lt_irrefl D)]
      rw [h1, h2]; ring
  have hι_cont : Continuous ι := by
    refine continuous_pi fun j => ?_
    dsimp [ι]
    split_ifs with h
    · exact (((PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) ⟨j.val, h⟩).add
        continuous_const).div_const M)
    · exact continuous_const.sub (continuous_finset_sum _ fun k _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) k).add continuous_const).div_const M)
  have hπ_cont : Continuous π := by
    have h1 : Continuous (fun y : Fin (D + 1) → ℝ => fun k : Fin D => M * y k.castSucc - R) :=
      continuous_pi fun k => (continuous_const.mul (continuous_apply k.castSucc)).sub continuous_const
    exact (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp h1
  obtain ⟨proj, hproj_cont, hproj_mem, hproj_fix⟩ :=
    exists_proj_compact_convex hK_ne hK_comp hK_conv
  let G : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ) := fun y => ι (f (proj (π y)))
  have hG_cont : ContinuousOn G (stdSimplex D) := by
    have h1 : ContinuousOn (fun y => proj (π y)) (stdSimplex D) :=
      (hproj_cont.comp hπ_cont).continuousOn
    have h2 : ContinuousOn (fun y => f (proj (π y))) (stdSimplex D) :=
      hf_cont.comp h1 (fun y _ => hproj_mem (π y))
    exact hι_cont.comp_continuousOn h2
  have hG_maps : Set.MapsTo G (stdSimplex D) (stdSimplex D) :=
    fun y _ => hι_mem _ (hf_maps (hproj_mem (π y)))
  obtain ⟨ystar, _, hGfix⟩ := brouwer_stdSimplex D G hG_cont hG_maps
  let xstar := f (proj (π ystar))
  have hxstar_mem : xstar ∈ K := hf_maps (hproj_mem (π ystar))
  have hπy : π ystar = xstar := by rw [← hGfix, hπ_ι]
  have hfx : f xstar = xstar := by
    calc f xstar = f (proj xstar) := by rw [hproj_fix xstar hxstar_mem]
      _ = f (proj (π ystar)) := by rw [hπy]
      _ = xstar := rfl
  exact ⟨xstar, hxstar_mem, hfx⟩

end Brouwer

/-! ## Section 3: Well-Separated Geometry, Cofactor Normal, and Regularized Support Map -/

section WellSeparated

open OMA.S_mo_291812

private lemma affineIndependent_of_wellSeparated {n m : ℕ}
    {K : Fin m → Set (Space n)} (hws : IsWellSeparated K)
    {x : Fin m → Space n} (hx : ∀ i, x i ∈ K i) :
    AffineIndependent ℝ x := by
  classical
  rw [affineIndependent_iff]
  intro s w hw0 hsum i₀ hi₀
  by_contra hne
  let sPos := s.filter (fun i => 0 < w i)
  let sNeg := s.filter (fun i => ¬ (0 < w i))
  let SPos := ∑ i ∈ sPos, w i
  let SNeg := ∑ i ∈ sNeg, (-w i)
  have hSPos_eq_SNeg : SPos = SNeg := by
    have hsplit : ∑ i ∈ sPos, w i + ∑ i ∈ sNeg, w i = ∑ i ∈ s, w i :=
      Finset.sum_filter_add_sum_filter_not s (fun i => 0 < w i) w
    have hneg : ∑ i ∈ sNeg, (-w i) = -(∑ i ∈ sNeg, w i) := Finset.sum_neg_distrib (f := w)
    linarith
  have hSPos_pos : 0 < SPos := by
    by_cases hpos : 0 < w i₀
    · exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
        (Finset.mem_filter.mpr ⟨hi₀, hpos⟩))
    · have hneg_i : 0 < -w i₀ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith
        · exact absurd hgt hpos
      rw [hSPos_eq_SNeg]
      exact lt_of_lt_of_le hneg_i (Finset.single_le_sum (f := fun i => -w i)
        (fun i hi => by linarith [not_lt.mp (Finset.mem_filter.mp hi).2])
        (Finset.mem_filter.mpr ⟨hi₀, hpos⟩))
  have hSNeg_pos : 0 < SNeg := hSPos_eq_SNeg ▸ hSPos_pos
  let I : Set (Fin m) := { i | i ∈ s ∧ 0 < w i }
  let pPos : Space n := ∑ i ∈ sPos, (w i / SPos) • x i
  let pNeg : Space n := ∑ i ∈ sNeg, ((-w i) / SNeg) • x i
  have hp_eq : pPos = pNeg := by
    have h1 : SPos • pPos = ∑ i ∈ sPos, w i • x i := by
      dsimp [pPos]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hSPos_pos)]
    have h2 : SNeg • pNeg = -(∑ i ∈ sNeg, w i • x i) := by
      dsimp [pNeg]
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hSNeg_pos), neg_smul]
    have hsplit : ∑ i ∈ sPos, w i • x i + ∑ i ∈ sNeg, w i • x i = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum]
    have hsmul_eq : SPos • pPos = SPos • pNeg := by
      rw [h1, hSPos_eq_SNeg, h2]
      exact eq_neg_of_add_eq_zero_left hsplit
    exact smul_right_injective (Space n) (ne_of_gt hSPos_pos) hsmul_eq
  have hpPos_mem : pPos ∈ hullOf K I := by
    refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro i hi
      exact div_nonneg (le_of_lt (Finset.mem_filter.mp hi).2) (le_of_lt hSPos_pos)
    · rw [← Finset.sum_div, div_self (ne_of_gt hSPos_pos)]
    · intro i hi
      refine subset_convexHull ℝ _ ?_
      have hiI : i ∈ I := Finset.mem_filter.mp hi
      exact Set.mem_iUnion.mpr ⟨⟨i, hiI⟩, hx i⟩
  have hpNeg_mem : pNeg ∈ hullOf K Iᶜ := by
    refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro i hi
      have hle : w i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact div_nonneg (by linarith) (le_of_lt hSNeg_pos)
    · rw [← Finset.sum_div, div_self (ne_of_gt hSNeg_pos)]
    · intro i hi
      refine subset_convexHull ℝ _ ?_
      have hiIc : i ∈ Iᶜ := fun h => (Finset.mem_filter.mp hi).2 h.2
      exact Set.mem_iUnion.mpr ⟨⟨i, hiIc⟩, hx i⟩
  exact Set.disjoint_left.mp (hws I) hpPos_mem (hp_eq ▸ hpNeg_mem)

/-- Matrix with column 0 equal to u, and columns j > 0 equal to x j - x 0. -/
private def colMat {n : ℕ} (hn : 0 < n) (x : Fin n → Space n) (u : Space n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r j => if j.val = 0 then u r else (x j - x ⟨0, hn⟩) r

private noncomputable def cofVec {n : ℕ} (hn : 0 < n) (x : Fin n → Space n) : Space n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm
    (fun k => (colMat hn x (EuclideanSpace.single k 1)).det)

private lemma inner_cofVec {n : ℕ} (hn : 0 < n) (x : Fin n → Space n) (u : Space n) :
    ⟪cofVec hn x, u⟫ = (colMat hn x u).det := by
  have hcol_upd : ∀ v : Space n,
      colMat hn x v = (colMat hn x 0).updateCol ⟨0, hn⟩ (fun r => v r) := by
    intro v
    ext r j
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [colMat, Matrix.updateCol_self]
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [colMat, hj0, Matrix.updateCol_ne hj]
  rw [PiLp.inner_apply]
  have hdet_lin : (colMat hn x u).det =
      ∑ k : Fin n, u k * (colMat hn x (EuclideanSpace.single k 1)).det := by
    rw [hcol_upd u]
    have hfun : (fun r => u r) = fun r => ∑ k : Fin n, u k * (EuclideanSpace.single k (1 : ℝ)) r := by
      funext r
      rw [Finset.sum_eq_single r]
      · simp [EuclideanSpace.single_apply]
      · intro k _ hkr; simp [EuclideanSpace.single_apply, Ne.symm hkr]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hdet_sum : ∀ (s : Finset (Fin n)) (v : Fin n → Fin n → ℝ),
        ((colMat hn x 0).updateCol ⟨0, hn⟩ (fun r => ∑ k ∈ s, v k r)).det =
        ∑ k ∈ s, ((colMat hn x 0).updateCol ⟨0, hn⟩ (v k)).det := by
      intro s v
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ fun r => by simp [Matrix.updateCol_self]
      | insert a s ha ih =>
        have hadd : (fun r => ∑ k ∈ insert a s, v k r) = v a + fun r => ∑ k ∈ s, v k r := by
          funext r; exact Finset.sum_insert ha
        rw [hadd, Matrix.det_updateCol_add, Finset.sum_insert ha, ih]
    rw [hfun, hdet_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : (fun r => u k * (EuclideanSpace.single k (1 : ℝ)) r) =
        u k • (fun r => (EuclideanSpace.single k (1 : ℝ)) r) := rfl
    rw [hsm, Matrix.det_updateCol_smul, ← hcol_upd]
  rw [hdet_lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cofVec, mul_comm]

private lemma inner_cofVec_vsub {n : ℕ} (hn : 0 < n) (x : Fin n → Space n) (j : Fin n) :
    ⟪cofVec hn x, x j - x ⟨0, hn⟩⟫ = 0 := by
  rw [inner_cofVec]
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ fun r => ?_
    simp [colMat]
  · refine Matrix.det_zero_of_column_eq (i := ⟨0, hn⟩) (j := j) (Ne.symm hj) (fun r => ?_)
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [colMat, hj0]

private lemma det_colMat_ne_zero_of_affineIndependent {n : ℕ} (hn : 0 < n)
    {x : Fin n → Space n} {p : Space n}
    (haff : AffineIndependent ℝ (Fin.cons p x)) :
    (colMat hn x (p - x ⟨0, hn⟩)).det ≠ 0 := by
  classical
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hlin : v ⟨0, hn⟩ • (p - x ⟨0, hn⟩) +
      ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j • (x j - x ⟨0, hn⟩) = 0 := by
    ext r
    have hr := congrFun hv_mul r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin n => colMat hn x (p - x ⟨0, hn⟩) r j * v j) (Finset.mem_univ ⟨0, hn⟩)
    rw [← hsplit] at hr
    simp only [colMat, ↓reduceIte] at hr
    have hsum_er : ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
        (if j.val = 0 then (p - x ⟨0, hn⟩) r else (x j - x ⟨0, hn⟩) r) * v j =
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j * (x j - x ⟨0, hn⟩) r := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [if_neg hj0, mul_comm]
    rw [hsum_er, mul_comm] at hr
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply] using hr
  let w : Fin (n + 1) → ℝ := Fin.cons (α := fun _ => ℝ) (v ⟨0, hn⟩)
    (fun j => if j = ⟨0, hn⟩ then -(∑ k : Fin n, v k) else v j)
  have hw_sum : ∑ k : Fin (n + 1), w k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin n => if j = ⟨0, hn⟩ then -(∑ k : Fin n, v k) else v j) (Finset.mem_univ ⟨0, hn⟩)]
    rw [if_pos rfl]
    have hsum_er : ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
        (if j = ⟨0, hn⟩ then -(∑ k : Fin n, v k) else v j) =
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j :=
      Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [hsum_er]
    have htot := Finset.add_sum_erase Finset.univ v (Finset.mem_univ ⟨0, hn⟩)
    linarith
  have hw_vec : ∑ k : Fin (n + 1), w k • Fin.cons (α := fun _ => Space n) p x k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin n => (if j = ⟨0, hn⟩ then -(∑ k : Fin n, v k) else v j) • x j)
      (Finset.mem_univ ⟨0, hn⟩)]
    rw [if_pos rfl]
    have hsum_er : ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
        (if j = ⟨0, hn⟩ then -(∑ k : Fin n, v k) else v j) • x j =
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j • x j :=
      Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [hsum_er]
    have htot := Finset.add_sum_erase Finset.univ v (Finset.mem_univ ⟨0, hn⟩)
    have hcalc : v ⟨0, hn⟩ • p + (-(∑ k : Fin n, v k) • x ⟨0, hn⟩ +
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j • x j) =
        v ⟨0, hn⟩ • (p - x ⟨0, hn⟩) +
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, v j • (x j - x ⟨0, hn⟩) := by
      rw [smul_sub, ← htot, neg_add, add_smul, neg_smul, neg_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      abel
    rw [hcalc, hlin]
  have hw_zero := affineIndependent_iff.mp haff Finset.univ w hw_sum hw_vec
  apply hv_ne
  funext j
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    have h0 := hw_zero 0 (Finset.mem_univ 0)
    simpa [w] using h0
  · have hj' := hw_zero j.succ (Finset.mem_univ j.succ)
    simpa [w, hj] using hj'

private lemma cofVec_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → Space n}
    (haff : AffineIndependent ℝ x) :
    cofVec hn x ≠ 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
  let V : Submodule ℝ (Space n) := Submodule.span ℝ (s.image (fun j => x j - x ⟨0, hn⟩))
  have hfin_lt : Module.finrank ℝ V < Module.finrank ℝ (Space n) := by
    have h1 : Module.finrank ℝ V ≤ s.card := by
      calc Module.finrank ℝ V
          ≤ (s.image (fun j => x j - x ⟨0, hn⟩)).card := by
            simpa using finrank_span_le_card (R := ℝ) (s := (s.image (fun j => x j - x ⟨0, hn⟩) : Set (Space n)))
        _ ≤ s.card := Finset.card_image_le
    have h2 : s.card = n - 1 := by simp [s]
    have h3 : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    omega
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfin_lt
    exact lt_irrefl _ hfin_lt
  obtain ⟨u, hu⟩ : ∃ u : Space n, u ∉ V := by
    by_contra hall
    push_neg at hall
    exact hV_ne_top (Submodule.eq_top_iff'.mpr hall)
  let p : Space n := x ⟨0, hn⟩ + u
  have haff_cons : AffineIndependent ℝ (Fin.cons (α := fun _ => Space n) p x) := by
    rw [affineIndependent_iff]
    intro t w hw0 hsum k hk
    have hsplit : ∑ i ∈ t, w i • (Fin.cons (α := fun _ => Space n) p x i - x ⟨0, hn⟩) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw0, zero_smul, sub_zero]
      exact hsum
    have hw0_eq : (if (0 : Fin (n + 1)) ∈ t then w 0 else 0) = 0 := by
      by_contra hne0
      have h0t : (0 : Fin (n + 1)) ∈ t := by
        by_contra hnot; rw [if_neg hnot] at hne0; exact hne0 rfl
      rw [if_pos h0t] at hne0
      have h1 := Finset.add_sum_erase t (fun i => w i • (Fin.cons (α := fun _ => Space n) p x i - x ⟨0, hn⟩)) h0t
      rw [hsplit] at h1
      simp only [Fin.cons_zero, p, add_sub_cancel_left] at h1
      have hu_eq : u = (w 0)⁻¹ • -(∑ i ∈ t.erase 0, w i • (Fin.cons (α := fun _ => Space n) p x i - x ⟨0, hn⟩)) := by
        have hwu : w 0 • u = -(∑ i ∈ t.erase 0, w i • (Fin.cons (α := fun _ => Space n) p x i - x ⟨0, hn⟩)) :=
          eq_neg_of_add_eq_zero_left h1
        rw [← hwu, inv_smul_smul₀ hne0]
      apply hu
      rw [hu_eq]
      refine V.smul_mem _ (V.neg_mem (V.sum_mem fun i hi => ?_))
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      simp only [Fin.cons_succ]
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp
      · refine V.smul_mem _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    by_cases hk0 : k = 0
    · subst hk0; rwa [if_pos hk] at hw0_eq
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      let w' : Fin n → ℝ := fun i => if i.succ ∈ t then w i.succ else 0
      have hw'_sum : ∑ i : Fin n, w' i = 0 := by
        have h1 : ∑ i : Fin (n + 1), (if i ∈ t then w i else 0) = 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hw0
        rw [Fin.sum_univ_succ, hw0_eq, zero_add] at h1
        exact h1
      have hw'_vec : ∑ i : Fin n, w' i • x i = 0 := by
        have h1 : ∑ i : Fin (n + 1), (if i ∈ t then w i else 0) • Fin.cons (α := fun _ => Space n) p x i = 0 := by
          have : ∑ i : Fin (n + 1), (if i ∈ t then w i else 0) • Fin.cons (α := fun _ => Space n) p x i =
              ∑ i ∈ Finset.univ.filter (· ∈ t), w i • Fin.cons (α := fun _ => Space n) p x i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
          rw [this, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact hsum
        rw [Fin.sum_univ_succ, hw0_eq, zero_smul, zero_add] at h1
        exact h1
      have := affineIndependent_iff.mp haff Finset.univ w' hw'_sum hw'_vec j (Finset.mem_univ j)
      simpa [w', hk] using this
  have hdet := det_colMat_ne_zero_of_affineIndependent hn haff_cons
  intro h0
  have := inner_cofVec hn x (p - x ⟨0, hn⟩)
  rw [h0, inner_zero_left] at this
  exact hdet this.symm

private lemma continuous_cofVec {n : ℕ} (hn : 0 < n) :
    Continuous (cofVec hn) := by
  have h1 : Continuous (fun x : Fin n → Space n =>
      fun k : Fin n => (colMat hn x (EuclideanSpace.single k 1)).det) := by
    refine continuous_pi fun k => ?_
    refine Continuous.matrix_det ?_
    refine continuous_pi fun r => continuous_pi fun j => ?_
    dsimp [colMat]
    split_ifs
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) r).comp
        ((continuous_apply j : Continuous (fun p : Fin n → Space n => p j)).sub
          (continuous_apply (⟨0, hn⟩ : Fin n)))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp h1

/-- Regularized maximizer argmax_{y ∈ C} (⟪u, y⟫ - ε ‖y‖²): unique, Lipschitz, almost-supporting. -/
private lemma exists_regMax {n : ℕ} {C : Set (Space n)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Space n → Space n,
      Continuous s ∧
      (∀ u, s u ∈ C) ∧
      (∀ u, ∀ y ∈ C, ⟪u, y⟫ - ε * ‖y‖ ^ 2 ≤ ⟪u, s u⟫ - ε * ‖s u‖ ^ 2) := by
  classical
  have hmin : ∀ u : Space n,
      ∃ p ∈ C, ∀ y ∈ C, ε * ‖p‖ ^ 2 - ⟪u, p⟫ ≤ ε * ‖y‖ ^ 2 - ⟪u, y⟫ := by
    intro u
    have hcont : ContinuousOn (fun y : Space n => ε * ‖y‖ ^ 2 - ⟪u, y⟫) C :=
      ((continuous_const.mul (continuous_norm.pow 2)).sub
        (continuous_const.inner continuous_id)).continuousOn
    obtain ⟨p, hpC, hpmin⟩ := hC_comp.exists_isMinOn hC_ne hcont
    exact ⟨p, hpC, fun y hy => hpmin hy⟩
  choose s hs_mem hs_min using hmin
  have hvar : ∀ u (y : Space n), y ∈ C → ⟪u - (2 * ε) • s u, y - s u⟫ ≤ 0 := by
    intro u y hy
    by_contra hpos
    push_neg at hpos
    have hne : y - s u ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    have hn2 : 0 < ε * ‖y - s u‖ ^ 2 := mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hne))
    let t : ℝ := min 1 (⟪u - (2 * ε) • s u, y - s u⟫ / (2 * ε * ‖y - s u‖ ^ 2))
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hcomb : (1 - t) • s u + t • y ∈ C :=
      hC_conv (hs_mem u) hy (by linarith) (le_of_lt ht0) (by ring)
    have hcomb_eq : (1 - t) • s u + t • y = s u + t • (y - s u) := by
      ext j; simp; ring
    have hle := hs_min u _ hcomb
    rw [hcomb_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht0), mul_pow,
      inner_add_right, inner_smul_right, inner_smul_right] at hle
    have hinner : ⟪u - (2 * ε) • s u, y - s u⟫ =
        ⟪u, y - s u⟫ - 2 * ε * ⟪s u, y - s u⟫ := by
      rw [inner_sub_left, inner_smul_left]; simp
    have ht_le : t * (2 * ε * ‖y - s u‖ ^ 2) ≤ ⟪u - (2 * ε) • s u, y - s u⟫ :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  have hlip : ∀ u₁ u₂ : Space n, ‖s u₁ - s u₂‖ ≤ (1 / (2 * ε)) * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have h1 := hvar u₁ (s u₂) (hs_mem u₂)
    have h2 := hvar u₂ (s u₁) (hs_mem u₁)
    have hsum : (2 * ε) * ‖s u₁ - s u₂‖ ^ 2 ≤ ⟪u₁ - u₂, s u₁ - s u₂⟫ := by
      have hneg : s u₂ - s u₁ = -(s u₁ - s u₂) := by abel
      rw [hneg, inner_neg_right] at h1
      have hcomb : ⟪(u₂ - (2 * ε) • s u₂) - (u₁ - (2 * ε) • s u₁), s u₁ - s u₂⟫ ≤ 0 := by
        rw [inner_sub_left]; linarith
      have hrew : (u₂ - (2 * ε) • s u₂) - (u₁ - (2 * ε) • s u₁) =
          (2 * ε) • (s u₁ - s u₂) - (u₁ - u₂) := by
        rw [smul_sub]; abel
      rw [hrew, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at hcomb
      simp only [conj_trivial] at hcomb
      linarith
    have hcs : ⟪u₁ - u₂, s u₁ - s u₂⟫ ≤ ‖u₁ - u₂‖ * ‖s u₁ - s u₂‖ :=
      real_inner_le_norm _ _
    have hsq : (2 * ε) * ‖s u₁ - s u₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖s u₁ - s u₂‖ := le_trans hsum hcs
    by_cases h0 : ‖s u₁ - s u₂‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖s u₁ - s u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2ε : 0 < 2 * ε := by linarith
      have hbound : (2 * ε) * ‖s u₁ - s u₂‖ ≤ ‖u₁ - u₂‖ := by nlinarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h2ε]
      linarith
  have hcont : Continuous s := by
    let K_lip : NNReal := ⟨1 / (2 * ε), by positivity⟩
    exact (LipschitzWith.of_dist_le_mul (K := K_lip) fun u₁ u₂ => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip u₁ u₂).continuous
  refine ⟨s, hcont, hs_mem, fun u y hy => ?_⟩
  linarith [hs_min u y hy]

/-- Continuous linear equivalence identifying (Fin n → Space n) with EuclideanSpace ℝ (Fin (n * n)). -/
private noncomputable def prodSpaceEquiv (n : ℕ) :
    (Fin n → Space n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n * n)) :=
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let toF : (Fin n → Space n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n * n)) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin (n * n) → ℝ)).symm (fun idx => x (e.symm idx).1 (e.symm idx).2)
      map_add' := fun x y => by ext idx; simp
      map_smul' := fun c x => by ext idx; simp }
  let invF : EuclideanSpace ℝ (Fin (n * n)) →ₗ[ℝ] (Fin n → Space n) :=
    { toFun := fun y i => (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j => y (e (i, j)))
      map_add' := fun y₁ y₂ => by funext i; ext j; simp
      map_smul' := fun c y => by funext i; ext j; simp }
  { toLinearMap := toF
    invFun := invF
    left_inv := fun x => by funext i; ext j; simp [toF, invF]
    right_inv := fun y => by ext idx; simp [toF, invF]
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (n * n) => ℝ)).comp ?_
      exact continuous_pi fun idx =>
        (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (e.symm idx).2).comp
          (continuous_apply (e.symm idx).1)
    continuous_invFun := by
      refine continuous_pi fun i => ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
      exact continuous_pi fun j =>
        PiLp.continuous_apply 2 (fun _ : Fin (n * n) => ℝ) (e (i, j)) }

private theorem brouwer_prod_space {n : ℕ} {P : Set (Fin n → Space n)}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (f : (Fin n → Space n) → (Fin n → Space n))
    (hf_cont : ContinuousOn f P) (hf_maps : Set.MapsTo f P P) :
    ∃ x ∈ P, f x = x := by
  let E := prodSpaceEquiv n
  let K' : Set (EuclideanSpace ℝ (Fin (n * n))) := E '' P
  have hK'_ne : K'.Nonempty := hP_ne.image E
  have hK'_comp : IsCompact K' := hP_comp.image E.continuous
  have hK'_conv : Convex ℝ K' := hP_conv.linear_image E.toLinearMap
  let f' : EuclideanSpace ℝ (Fin (n * n)) → EuclideanSpace ℝ (Fin (n * n)) :=
    fun y => E (f (E.symm y))
  have hf'_cont : ContinuousOn f' K' := by
    have h1 : ContinuousOn (fun y => E.symm y) K' := E.symm.continuous.continuousOn
    have h2 : ContinuousOn (fun y => f (E.symm y)) K' :=
      hf_cont.comp h1 (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
    exact E.continuous.comp_continuousOn h2
  have hf'_maps : Set.MapsTo f' K' K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf_maps hx, by simp [f']⟩
  obtain ⟨ystar, ⟨xstar, hxstar, rfl⟩, hfix⟩ :=
    brouwer_compact_convex hK'_ne hK'_comp hK'_conv f' hf'_cont hf'_maps
  refine ⟨xstar, hxstar, ?_⟩
  have h1 : E (f xstar) = E xstar := by simpa [f'] using hfix
  exact E.injective h1

end WellSeparated

/-! ## Section 4: Proof of MathOverflow 291812 -/

section MainProof

open OMA.S_mo_291812

private theorem main_proof :
    ∀ (n m : ℕ) (K : Fin m → Set (Space n)), 0 < n → n ≤ m →
      (∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (interior (K i)).Nonempty) →
      IsWellSeparated K →
      m ≤ n + 1 ∧
      ∀ e : Fin n ↪ Fin m,
        ∃ (L : Space n →L[ℝ] ℝ) (c : ℝ) (q : Fin n → Space n), L ≠ 0 ∧
          (∀ x ∈ hullOf K Set.univ, L x ≤ c) ∧
          (∀ i : Fin n, q i ∈ K (e i) ∧ L (q i) = c) ∧
          AffineIndependent ℝ q ∧
          Module.finrank ℝ
            (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction = n - 1 := by
  classical
  intro n m K hn hnm hK hws
  have hKne : ∀ i : Fin m, (K i).Nonempty := fun i => (hK i).2.2.mono interior_subset
  -- Part 1: m ≤ n + 1
  have hm_le : m ≤ n + 1 := by
    choose pt hpt using hKne
    have haff : AffineIndependent ℝ pt := affineIndependent_of_wellSeparated hws hpt
    have hm0 : 0 < m := lt_of_lt_of_le hn hnm
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ pt ⟨0, hm0⟩).mp haff
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
      finrank_euclideanSpace_fin] at hcard
    omega
  refine ⟨hm_le, fun e => ?_⟩
  -- Product of the n selected bodies
  let P : Set (Fin n → Space n) := Set.pi Set.univ (fun i => K (e i))
  have hP_ne : P.Nonempty := by
    choose pt hpt using fun i : Fin n => hKne (e i)
    exact ⟨pt, fun i _ => hpt i⟩
  have hP_comp : IsCompact P := isCompact_univ_pi fun i => (hK (e i)).2.1
  have hP_conv : Convex ℝ P := convex_pi fun i _ => (hK (e i)).1
  -- Every tuple in P is affinely independent
  have hP_aff : ∀ x ∈ P, AffineIndependent ℝ x := by
    intro x hx
    choose base hbase using hKne
    let y : Fin m → Space n := fun j =>
      if h : j ∈ Set.range e then x h.choose else base j
    have hy : ∀ j : Fin m, y j ∈ K j := by
      intro j
      dsimp [y]
      split_ifs with h
      · have hx' : x h.choose ∈ K (e h.choose) := hx h.choose (Set.mem_univ _)
        rwa [h.choose_spec] at hx'
      · exact hbase j
    have hye : y ∘ e = x := by
      funext i
      dsimp [y]
      have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
      rw [dif_pos hmem]
      congr 1
      exact e.injective hmem.choose_spec
    rw [← hye]
    exact (affineIndependent_of_wellSeparated hws hy).comp_embedding e
  -- Choice of orientation sign σ ∈ {+1, -1} so that any leftover body K j₀ lies on the negative side
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin m, j ∉ Set.range e → ∀ x ∈ P, ∀ p ∈ K j,
        ⟪σ • cofVec hn x, p - x ⟨0, hn⟩⟫ < 0 := by
    by_cases hex : ∃ j₀ : Fin m, j₀ ∉ Set.range e
    · obtain ⟨j₀, hj₀⟩ := hex
      -- Because m ≤ n + 1 and e : Fin n ↪ Fin m, j₀ is the UNIQUE index outside range e
      have hj₀_uniq : ∀ j : Fin m, j ∉ Set.range e → j = j₀ := by
        intro j hj
        by_contra hne
        have hsub : (Finset.univ.image e) ∪ {j, j₀} ⊆ (Finset.univ : Finset (Fin m)) :=
          Finset.subset_univ _
        have hdisj : Disjoint (Finset.univ.image e) {j, j₀} := by
          rw [Finset.disjoint_left]
          intro a ha ha'
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          rcases ha' with h1 | h2
          · exact hj ⟨i, h1⟩
          · exact hj₀ ⟨i, h2⟩
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ e.injective,
          Finset.card_fin, Finset.card_pair hne, Finset.card_fin] at hcard_le
        omega
      -- On the convex (hence preconnected) set P ×ˢ K j₀, (x, p) ↦ ⟪cofVec x, p - x 0⟫ is never zero
      have hne_zero : ∀ x ∈ P, ∀ p ∈ K j₀, ⟪cofVec hn x, p - x ⟨0, hn⟩⟫ ≠ 0 := by
        intro x hx p hp
        rw [inner_cofVec]
        refine det_colMat_ne_zero_of_affineIndependent hn ?_
        -- Extend (p, x) to Fin m using j₀ and e
        let e' : Fin (n + 1) ↪ Fin m :=
          ⟨Fin.cons (α := fun _ => Fin m) j₀ e, by
            intro a b
            refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
            · intro _; rfl
            · intro hab; exfalso
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              exact hj₀ ⟨b', hab.symm⟩
            · intro hab; exfalso
              simp only [Fin.cons_zero, Fin.cons_succ] at hab
              exact hj₀ ⟨a', hab⟩
            · intro hab
              simp only [Fin.cons_succ] at hab
              exact congrArg Fin.succ (e.injective hab)⟩
        choose base hbase using hKne
        let y : Fin m → Space n := fun j =>
          if h : j ∈ Set.range e' then Fin.cons (α := fun _ => Space n) p x h.choose else base j
        have hy : ∀ j : Fin m, y j ∈ K j := by
          intro j
          dsimp [y]
          split_ifs with h
          · have hspec : e' h.choose = j := h.choose_spec
            have hmemK : Fin.cons (α := fun _ => Space n) p x h.choose ∈ K (e' h.choose) := by
              refine Fin.cases ?_ (fun i => ?_) h.choose
              · change p ∈ K j₀; exact hp
              · change x i ∈ K (e i); exact hx i (Set.mem_univ _)
            rwa [hspec] at hmemK
          · exact hbase j
        have hye' : y ∘ e' = Fin.cons (α := fun _ => Space n) p x := by
          funext k
          dsimp [y]
          have hmem : e' k ∈ Set.range e' := ⟨k, rfl⟩
          rw [dif_pos hmem]
          congr 1
          exact e'.injective hmem.choose_spec
        rw [← hye']
        exact (affineIndependent_of_wellSeparated hws hy).comp_embedding e'
      obtain ⟨x₀, hx₀⟩ := hP_ne
      obtain ⟨p₀, hp₀⟩ := hKne j₀
      let φ : (Fin n → Space n) × Space n → ℝ := fun z => ⟪cofVec hn z.1, z.2 - z.1 ⟨0, hn⟩⟫
      have hφ_cont : Continuous φ :=
        ((continuous_cofVec hn).comp continuous_fst).inner
          (continuous_snd.sub ((continuous_apply (⟨0, hn⟩ : Fin n) :
            Continuous (fun p : Fin n → Space n => p ⟨0, hn⟩)).comp continuous_fst))
      have hconn : IsPreconnected (P ×ˢ K j₀) := (hP_conv.prod (hK j₀).1).isPreconnected
      have hconst_sign : ∀ x ∈ P, ∀ p ∈ K j₀,
          (0 < φ (x₀, p₀) → 0 < φ (x, p)) ∧ (φ (x₀, p₀) < 0 → φ (x, p) < 0) := by
        intro x hx p hp
        have hconn_img : IsPreconnected (φ '' (P ×ˢ K j₀)) :=
          hconn.image φ hφ_cont.continuousOn
        have hnot0 : (0 : ℝ) ∉ φ '' (P ×ˢ K j₀) := by
          rintro ⟨⟨x', p'⟩, ⟨hx', hp'⟩, h0⟩
          exact hne_zero x' hx' p' hp' h0
        have hm0 : φ (x₀, p₀) ∈ φ '' (P ×ˢ K j₀) := ⟨(x₀, p₀), ⟨hx₀, hp₀⟩, rfl⟩
        have hmp : φ (x, p) ∈ φ '' (P ×ˢ K j₀) := ⟨(x, p), ⟨hx, hp⟩, rfl⟩
        constructor
        · intro hpos
          by_contra hle
          push_neg at hle
          exact hnot0 (hconn_img.Icc_subset hmp hm0 ⟨hle, le_of_lt hpos⟩)
        · intro hneg
          by_contra hge
          push_neg at hge
          exact hnot0 (hconn_img.Icc_subset hm0 hmp ⟨le_of_lt hneg, hge⟩)
      by_cases hpos0 : 0 < φ (x₀, p₀)
      · refine ⟨-1, Or.inr rfl, fun j hj x hx p hp => ?_⟩
        rw [hj₀_uniq j hj] at hp
        rw [neg_one_smul, inner_neg_left]
        linarith [(hconst_sign x hx p hp).1 hpos0]
      · have hneg0 : φ (x₀, p₀) < 0 := lt_of_le_of_ne (not_lt.mp hpos0) (hne_zero x₀ hx₀ p₀ hp₀)
        refine ⟨1, Or.inl rfl, fun j hj x hx p hp => ?_⟩
        rw [hj₀_uniq j hj] at hp
        rw [one_smul]
        exact (hconst_sign x hx p hp).2 hneg0
    · push_neg at hex
      exact ⟨1, Or.inl rfl, fun j hj => (hj (hex j)).elim⟩
  obtain ⟨σ, hσ_pm, hσ_neg⟩ := hsign
  have hσ_ne : σ ≠ 0 := by rcases hσ_pm with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
  -- Unit normal vector on P
  let uNormal : (Fin n → Space n) → Space n := fun x =>
    (‖cofVec hn x‖⁻¹ * σ) • cofVec hn x
  have huNormal_norm : ∀ x ∈ P, ‖uNormal x‖ = 1 := by
    intro x hx
    have hne : cofVec hn x ≠ 0 := cofVec_ne_zero hn (hP_aff x hx)
    have hnpos : 0 < ‖cofVec hn x‖ := norm_pos_iff.mpr hne
    dsimp [uNormal]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hnpos, hσ_abs, mul_one,
      inv_mul_cancel₀ (ne_of_gt hnpos)]
  have huNormal_cont : ContinuousOn uNormal P := by
    have h1 : ContinuousOn (fun x => ‖cofVec hn x‖⁻¹) P :=
      (continuous_norm.comp (continuous_cofVec hn)).continuousOn.inv₀ fun x hx =>
        norm_ne_zero_iff.mpr (cofVec_ne_zero hn (hP_aff x hx))
    exact (h1.mul continuousOn_const).smul (continuous_cofVec hn).continuousOn
  -- For each k : ℕ, find fixed point of F_k with ε_k = 1 / (k + 1)
  have happrox : ∀ k : ℕ, ∃ x ∈ P,
      ∀ i : Fin n, ∀ y ∈ K (e i),
        ⟪uNormal x, y⟫ - (1 / ((k : ℝ) + 1)) * ‖y‖ ^ 2 ≤
          ⟪uNormal x, x i⟫ - (1 / ((k : ℝ) + 1)) * ‖x i‖ ^ 2 := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    choose s hs_cont hs_mem hs_max using fun i : Fin n =>
      exists_regMax (hKne (e i)) (hK (e i)).2.1 (hK (e i)).1 hε
    let F : (Fin n → Space n) → (Fin n → Space n) := fun x i => s i (uNormal x)
    have hF_cont : ContinuousOn F P :=
      continuousOn_pi.mpr fun i => (hs_cont i).comp_continuousOn huNormal_cont
    have hF_maps : Set.MapsTo F P P := fun x _ i _ => hs_mem i (uNormal x)
    obtain ⟨xstar, hxstar, hfix⟩ := brouwer_prod_space hP_ne hP_comp hP_conv F hF_cont hF_maps
    refine ⟨xstar, hxstar, fun i y hy => ?_⟩
    have hsi : s i (uNormal xstar) = xstar i := congrFun hfix i
    have := hs_max i (uNormal xstar) y hy
    rwa [hsi] at this
  choose xseq hxseq_mem hxseq_max using happrox
  let useq : ℕ → Space n := fun k => uNormal (xseq k)
  -- Extract convergent subsequence in Metric.sphere 0 1 ×ˢ P
  have hpair_comp : IsCompact (Metric.sphere (0 : Space n) 1 ×ˢ P) :=
    (isCompact_sphere (0 : Space n) 1).prod hP_comp
  have hpair_mem : ∀ k : ℕ, (useq k, xseq k) ∈ Metric.sphere (0 : Space n) 1 ×ˢ P := fun k =>
    ⟨by simp [Metric.mem_sphere, useq, huNormal_norm (xseq k) (hxseq_mem k)], hxseq_mem k⟩
  obtain ⟨⟨u, q⟩, ⟨hu_sph, hq_mem⟩, φ, hφ_mono, hφ_lim⟩ := hpair_comp.tendsto_subseq hpair_mem
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_sph
  have hu_lim : Tendsto (fun k => useq (φ k)) atTop (𝓝 u) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hq_lim : Tendsto (fun k => xseq (φ k)) atTop (𝓝 q) :=
    (continuous_snd.tendsto _).comp hφ_lim
  let L : Space n →L[ℝ] ℝ := innerSL ℝ u
  let c : ℝ := L (q ⟨0, hn⟩)
  have hL_ne : L ≠ 0 := by
    intro h0
    have := congrArg (fun f : Space n →L[ℝ] ℝ => f u) h0
    simp only [L, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      ContinuousLinearMap.zero_apply] at this
    norm_num at this
  have hq_eq : ∀ i : Fin n, L (q i) = c := by
    intro i
    have hzero : ∀ k : ℕ, ⟪useq (φ k), xseq (φ k) i - xseq (φ k) ⟨0, hn⟩⟫ = 0 := by
      intro k
      dsimp [useq, uNormal]
      rw [inner_smul_left, inner_cofVec_vsub, mul_zero]
    have hlim : Tendsto (fun k => ⟪useq (φ k), xseq (φ k) i - xseq (φ k) ⟨0, hn⟩⟫)
        atTop (𝓝 ⟪u, q i - q ⟨0, hn⟩⟫) :=
      hu_lim.inner (((continuous_apply i : Continuous (fun p : Fin n → Space n => p i)).tendsto q).comp hq_lim |>.sub
        (((continuous_apply (⟨0, hn⟩ : Fin n) : Continuous (fun p : Fin n → Space n => p ⟨0, hn⟩)).tendsto q).comp hq_lim))
    have hlim0 : ⟪u, q i - q ⟨0, hn⟩⟫ = 0 :=
      tendsto_nhds_unique hlim (by simp_rw [hzero]; exact tendsto_const_nhds)
    rw [inner_sub_right, sub_eq_zero] at hlim0
    exact hlim0
  have hle_K : ∀ j : Fin m, ∀ y ∈ K j, L y ≤ c := by
    intro j y hy
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have hineq : ∀ k : ℕ, ⟪useq (φ k), y⟫ - (1 / ((φ k : ℝ) + 1)) * ‖y‖ ^ 2 ≤
          ⟪useq (φ k), xseq (φ k) i⟫ := by
        intro k
        have h1 := hxseq_max (φ k) i y hy
        have h2 : 0 ≤ (1 / ((φ k : ℝ) + 1)) * ‖xseq (φ k) i‖ ^ 2 := by positivity
        linarith
      have hε0 : Tendsto (fun k : ℕ => (1 / ((φ k : ℝ) + 1)) * ‖y‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)) atTop atTop :=
          Filter.tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop h1
        simpa using h2.mul_const (‖y‖ ^ 2)
      have hlhs : Tendsto (fun k => ⟪useq (φ k), y⟫ - (1 / ((φ k : ℝ) + 1)) * ‖y‖ ^ 2)
          atTop (𝓝 (L y)) := by
        simpa [L] using (hu_lim.inner tendsto_const_nhds).sub hε0
      have hrhs : Tendsto (fun k => ⟪useq (φ k), xseq (φ k) i⟫) atTop (𝓝 (L (q i))) :=
        hu_lim.inner (((continuous_apply i).tendsto _).comp hq_lim)
      rw [← hq_eq i]
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hineq)
    · have hineq : ∀ k : ℕ, ⟪useq (φ k), y - xseq (φ k) ⟨0, hn⟩⟫ ≤ 0 := by
        intro k
        dsimp [useq, uNormal]
        have hneg := hσ_neg j hj (xseq (φ k)) (hxseq_mem (φ k)) y hy
        have hinv_pos : 0 < ‖cofVec hn (xseq (φ k))‖⁻¹ :=
          inv_pos.mpr (norm_pos_iff.mpr (cofVec_ne_zero hn (hP_aff _ (hxseq_mem (φ k)))))
        rw [mul_smul, inner_smul_left]
        simp only [conj_trivial]
        exact le_of_lt (mul_neg_of_pos_of_neg hinv_pos hneg)
      have hlim : Tendsto (fun k => ⟪useq (φ k), y - xseq (φ k) ⟨0, hn⟩⟫)
          atTop (𝓝 ⟪u, y - q ⟨0, hn⟩⟫) :=
        hu_lim.inner (tendsto_const_nhds.sub
          (((continuous_apply (⟨0, hn⟩ : Fin n) : Continuous (fun p : Fin n → Space n => p ⟨0, hn⟩)).tendsto q).comp hq_lim))
      have hle0 : ⟪u, y - q ⟨0, hn⟩⟫ ≤ 0 :=
        le_of_tendsto hlim (Filter.Eventually.of_forall hineq)
      rw [inner_sub_right] at hle0
      exact sub_nonpos.mp hle0
  have hle_hull : ∀ x ∈ hullOf K Set.univ, L x ≤ c := by
    have hconv_half : Convex ℝ {x : Space n | L x ≤ c} := by
      intro x hx y hy a b ha hb hab
      have hx' : L x ≤ c := hx
      have hy' : L y ≤ c := hy
      change L (a • x + b • y) ≤ c
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc a * L x + b * L y
          ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
            (mul_le_mul_of_nonneg_left hy' hb)
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    have hsub : (⋃ i : (Set.univ : Set (Fin m)), K i.val) ⊆ {x : Space n | L x ≤ c} := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hle_K i.val x hi
    exact convexHull_min hsub hconv_half
  have hq_aff : AffineIndependent ℝ q := hP_aff q hq_mem
  -- Compute dimension of exposed face = n - 1
  have hdim : Module.finrank ℝ
      (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction = n - 1 := by
    have hle_top : Module.finrank ℝ
        (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction ≤ n - 1 := by
      have hsub_ker : (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction ≤
          LinearMap.ker L.toLinearMap := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, rfl⟩
        change L (a - b) = 0
        rw [map_sub, ha, hb, sub_self]
      have hker_dim : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = n - 1 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
        rw [finrank_euclideanSpace_fin] at hrk
        have hrange : LinearMap.range L.toLinearMap = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r
          refine ⟨r • u, ?_⟩
          change L (r • u) = r
          rw [map_smul, smul_eq_mul]
          have : L u = 1 := by simp [L, real_inner_self_eq_norm_sq, hu_norm]
          rw [this, mul_one]
        rw [hrange, finrank_top, Module.finrank_self] at hrk
        omega
      calc Module.finrank ℝ (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction
          ≤ Module.finrank ℝ (LinearMap.ker L.toLinearMap) := Submodule.finrank_mono hsub_ker
        _ = n - 1 := hker_dim
    have hge_bot : n - 1 ≤ Module.finrank ℝ
        (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction := by
      have hrange_sub : Set.range q ⊆ hullOf K Set.univ ∩ {x | L x = c} := by
        rintro _ ⟨i, rfl⟩
        refine ⟨subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨⟨e i, Set.mem_univ _⟩, hq_mem i (Set.mem_univ _)⟩),
          hq_eq i⟩
      have hdir_sub : (affineSpan ℝ (Set.range q)).direction ≤
          (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction :=
        AffineSubspace.direction_le (affineSpan_mono ℝ hrange_sub)
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ q ⟨0, hn⟩).mp hq_aff
      have hspan_sub : Submodule.span ℝ (Set.range (fun j : {j : Fin n // j ≠ ⟨0, hn⟩} =>
          q j.1 -ᵥ q ⟨0, hn⟩)) ≤ (affineSpan ℝ (Set.range q)).direction := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨q j.1, ⟨j.1, rfl⟩, q ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩, rfl⟩
      have hcard_fin : Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun j : {j : Fin n // j ≠ ⟨0, hn⟩} =>
            q j.1 -ᵥ q ⟨0, hn⟩))) = n - 1 := by
        rw [finrank_span_eq_card hli, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
      calc n - 1
          = Module.finrank ℝ (Submodule.span ℝ (Set.range
              (fun j : {j : Fin n // j ≠ ⟨0, hn⟩} => q j.1 -ᵥ q ⟨0, hn⟩))) := hcard_fin.symm
        _ ≤ Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction :=
            Submodule.finrank_mono hspan_sub
        _ ≤ Module.finrank ℝ (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction :=
            Submodule.finrank_mono hdir_sub
    exact le_antisymm hle_top hge_bot
  exact ⟨L, c, q, hL_ne, hle_hull, fun i => ⟨hq_mem i (Set.mem_univ _), hq_eq i⟩, hq_aff, hdim⟩

end MainProof

end OMA_Proof_mo_291812

theorem OMA.solution : type_of% @OMA.S_mo_291812.main :=
  OMA_Proof_mo_291812.main_proof

